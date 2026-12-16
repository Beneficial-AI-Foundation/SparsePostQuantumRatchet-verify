/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module

public import Spqr.Specs.Braid.StateMachine.ShapeInvariant
public import Spqr.Specs.Braid.StateMachine.SeededRun
public import Spqr.Specs.Braid.StateMachine.Refinement
public import Spqr.Specs.V1.Chunked.States.States.Recv
public import Spqr.Specs.IncrementalMlkem768.CIPHERTEXT1_SIZE
public import Spqr.Specs.IncrementalMlkem768.CIPHERTEXT2_SIZE
public import Spqr.Specs.IncrementalMlkem768.ENCAPSULATION_KEY_SIZE
public meta import Spqr.Auxiliary.SpecTags
public import Spqr.Specs.V1.Unchunked.SendEk.EkSentCt1Received.RecvCt2
import Spqr.Auxiliary.Aeneas.SpecImpExists
import Spqr.Auxiliary.Aeneas.SpecRefl
import Spqr.Specs.Kdf.HkdfToVec
import Spqr.Specs.Aeneas.SliceConcat
import Spqr.Specs.Aeneas.VecExtendFromSlice
import Spqr.Specs.Aeneas.VecAsSlice
import Spqr.Specs.Aeneas.SliceListToVec
import Spqr.Specs.IncrementalMlkem768.HEADER_SIZE
import Spqr.Specs.IncrementalMlkem768.EkMatchesHeader
import Spqr.Specs.Authenticator.Authenticator.VerifyHdr
import Spqr.Specs.Authenticator.Authenticator.MacHdr
import Spqr.Specs.Authenticator.Authenticator.MacCt
import Spqr.Specs.V1.Chunked.SendEk.KeysUnsampled.SendHdrChunk
import Spqr.Specs.V1.Chunked.SendEk.KeysSampled.SendHdrChunk
import Spqr.Specs.V1.Chunked.SendEk.HeaderSent.SendEkChunk
import Spqr.Specs.V1.Chunked.SendEk.Ct1Received.SendEkChunk
import Spqr.Specs.V1.Chunked.SendCt.HeaderReceived.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.Ct1Sampled.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.EkReceivedCt1Sampled.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.Ct2Sampled.SendCt2Chunk
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.Length

/-! # One step of the chunked `States` machine against the Braid machine

On a state `s` with `ShapeInv s` that refines a machine state `σ`, `send` and `recv` follow the
machine's `Send()` and `Receive()` for primitives `P` that agree with the code. `send_ok`: with
`SeededAgrees P` and a buffer of the length that `send` draws (`sendLen s`), `send` with the
constant generator returns `Ok` and takes the machine's step. `recv_ok`: with `CodeAgrees P`, if
the machine's `Receive()` succeeds and the epoch plus one fits in a `u64`, `recv` returns `Ok`
and takes the machine's step. `recv_err`: with `CodeAgrees P`, if the machine's `Receive()`
rejects, `recv` returns a Rust error and does not panic, at any epoch.

On a state `s` with `ShapeInv s`: `send_ok_of_fill` shows that `send` returns `Ok` when `fill_bytes`
succeeds on every generator state and input. `recv_ok_of_shapeInv` shows that `recv` returns a
value, if a `Ct2` chunk in `EkSentCt1Received` comes at an epoch below `U64.max`.
`receive_none_of_err` shows, with `CodeAgrees P` and `Refines s σ`, that when the epoch plus one
fits in a `u64`, the machine rejects wherever `recv` returns an error: if the model's check passes
(`ekSentCt1Received_checkPasses`, `noHeaderReceived_checkPasses`, `ek_matches_of_model`), so does
the code's. At `U64.max`, the only call that can panic is the epoch increment of `recv_ct2`, which
comes after the MAC check (`recv_ct2_err_of_mac_ne`, `recv_ct2_chunk_err_of_none`).

**Source**: ML-KEM Braid Rev. 1, §2.5; spqr/src/v1/chunked/states.rs:115-533,
spqr/src/v1/unchunked/send_ek.rs:139-172 -/

@[expose] public section

open Aeneas Aeneas.Std Result spqr

namespace spqr.v1.chunked.states

open BraidModel

/-- If `m` satisfies `Q` and every value that `m` returns satisfies `R`, then `m` satisfies
`Q` and `R`. -/
private theorem spec_and_of_ok {α : Type} {m : Result α} {Q R : α → Prop} (h : m ⦃ Q ⦄)
    (hr : ∀ x, m = ok x → R x) : m ⦃ fun x => Q x ∧ R x ⦄ :=
  WP.spec_mono (WP.spec_refl h) fun x hx => ⟨hx.1, hr x hx.2⟩

/-- Assume `CodeAgrees P`, that `a'` has a 32-byte root key, and that its root key followed by its
MAC key is the 64-byte HKDF, with a salt of 32 zero bytes, of the root key of `a` followed by `k`,
with info the update label followed by the big-endian bytes of `ep`. Then
`absAuth a'` is the model's `Authenticator.Update` of `absAuth a` on `ep` and `k`. -/
private theorem absAuth_of_hkdf (P : CodePrims) (hP : CodeAgrees P)
    (a a' : authenticator.Authenticator) (ep : Std.U64) (k : List Std.U8)
    (hr : a'.root_key.length = 32)
    (h : a'.root_key.val ++ a'.mac_key.val = crypto.hkdf (List.replicate 32 0#u8)
      (a.root_key.val ++ k)
      (authenticator.Authenticator.updateLabel ++ (core.num.U64.to_be_bytes ep).val) 64) :
    absAuth a' = Auth.update P (absAuth a) ep.val k := by
  simp only [absAuth, Auth.update, hP.kdfAuth, ← h]
  have hr' : (a'.root_key.val).length = 32 := hr
  simp only [List.take_left' hr', List.drop_left' hr']

/-- Assume `CodeAgrees P`, and that `uc` has a 2400-byte `dk` and a 960-byte `ct1`, `ct2` has 128
bytes, `mac` has 32, and the root key of `uc` plus 32 bytes fits in a `usize`. If `mac` is not the
model's `MacCt` of `uc.ct1 ‖ ct2` under the updated authenticator, so that the check of transition
(5) fails, then `recv_ct2 uc ct2 mac` returns a Rust error, at any epoch of `uc`. -/
theorem recv_ct2_err_of_mac_ne (P : CodePrims) (hP : CodeAgrees P)
    (uc : unchunked.send_ek.EkSentCt1Received) (ct2 mac : alloc.vec.Vec Std.U8)
    (hdk : uc.dk.length = 2400) (hct1 : uc.ct1.length = 960) (hct2 : ct2.length = 128)
    (hmac : mac.length = 32) (hroot : uc.auth.root_key.length + 32 ≤ Usize.max)
    (hc : mac.val ≠ Auth.macCt P (Auth.update P (absAuth uc.auth) uc.epoch.val
      (P.kdfOk (P.decaps uc.dk.val uc.ct1.val ct2.val) uc.epoch.val)) uc.epoch.val
      (uc.ct1.val ++ ct2.val)) :
    unchunked.send_ek.EkSentCt1Received.recv_ct2 uc ct2 mac ⦃
      (r : core.result.Result (unchunked.send_ct.NoHeaderReceived × EpochSecret) Error) =>
      ∃ e, r = .Err e ⦄ := by
  unfold unchunked.send_ek.EkSentCt1Received.recv_ct2
  step with spec_and_of_ok (incremental_mlkem768.decaps_spec uc.dk uc.ct1 ct2 hdk hct1 hct2)
    (fun x hx => hP.decaps _ _ _ _ hx) as ⟨ss, dk', ct1', ct2', _, _, _, _, _, hPd⟩
  step*
  case hlen =>
    simp only [Array.val_to_slice, Array.make_val, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, Array.property,
      UScalar.ofNatCore_val_eq]
    scalar_tac
  case h_data =>
    simp only [Slice.length, alloc.vec.Vec.deref_val, ct1_post, List.length_append]
    simp only [alloc.vec.Vec.length] at hct1 hct2
    rw [hct1, hct2]; scalar_tac
  case h_mac =>
    simp only [Slice.length, alloc.vec.Vec.deref_val, authenticator.Authenticator.MACSIZE_spec]
    exact hmac
  all_goals
    exfalso
    cases r with
    | Err e => simp only at cf_post; subst cf_post; contradiction
    | Ok u =>
      have hm := mac_ct_ok P hP _ _ _ _ (r_post.mp rfl)
      have hk : ss1.val = P.kdfOk (P.decaps uc.dk.val uc.ct1.val ct2.val) uc.epoch.val := by
        rw [hP.kdfOk, hPd, ss1_post, alloc.vec.Vec.deref_val, alloc.vec.Vec.deref_val, info_post]
        simp only [Array.val_to_slice, Array.repeat_val, UScalar.ofNatCore_val_eq,
          List.reduceReplicate, Array.make_val, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          Spqr.V1.Unchunked.SendCt.sckaKeyLabel]
      have ha := absAuth_of_hkdf P hP uc.auth auth uc.epoch _ auth_post
        (by rw [auth_post2, alloc.vec.Vec.deref_val, hk])
      apply hc
      rw [← ha, show uc.ct1.val ++ ct2.val = ct1.deref.val by
        rw [alloc.vec.Vec.deref_val, ct1_post, alloc.vec.Vec.deref_val]]
      rw [show ({ slice := mac.deref } : alloc.vec.Vec Std.U8) = mac from
        alloc.vec.Vec.ext _ _ (alloc.vec.Vec.deref_val mac)] at hm
      simpa only [alloc.vec.Vec.deref_val] using hm

/-- Assume `CodeAgrees P` and `ShapeInv` of `EkSentCt1Received st`. If the model's `receiveEq`
on the related machine state and the `ct2` chunk `c` rejects, then
`EkSentCt1Received::recv_ct2_chunk` on `st` at its epoch and `c` returns a Rust error, at any
epoch of `st`. -/
theorem recv_ct2_chunk_err_of_none (P : CodePrims) (hP : CodeAgrees P)
    (st : send_ek.EkSentCt1Received) (c : encoding.Chunk)
    (hs : ShapeInv (.EkSentCt1Received st))
    (hn : BraidModel.receiveEq P (.ekSentCt1Received st.uc.epoch.val (absAuth st.uc.auth)
      st.uc.dk.val st.uc.ct1.val st.receiving_ct2) (.ct2 c) = none) :
    send_ek.EkSentCt1Received.recv_ct2_chunk st st.uc.epoch c ⦃
      (r : core.result.Result send_ek.EkSentCt1ReceivedRecvChunk Error) => ∃ e, r = .Err e ⦄ := by
  obtain ⟨ha, hdk, hct1, hd⟩ := hs
  obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
  unfold send_ek.EkSentCt1Received.recv_ct2_chunk
  step with massert_spec True trivial
  step with spec_and_of_ok (R := fun x => P.addChunk st.receiving_ct2 c = x ∧
      x.pts_needed = st.receiving_ct2.pts_needed)
    (encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk_spec_valid
      st.receiving_ct2 c (by scalar_tac) hcap hd.2.2)
    (fun x hx => ⟨hP.addChunk _ _ _ hx,
      encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk_pts_needed hx⟩)
    as ⟨d', hv', hPa, hpn'⟩
  have hpn : d'.pts_needed.val = 80 := by rw [hpn']; exact hd.1
  step with spec_and_of_ok (R := fun o => P.message d' = o.map (·.val) ∧
      ∀ m, o = some m → m.val.length = 2 * d'.pts_needed.val)
    (encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.decoded_message_spec d' hv'
      (by rw [hpn]; scalar_tac))
    (fun x hx => ⟨hP.message _ _ hx, fun m hm =>
      encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.decoded_message_length
        (hm ▸ hx)⟩)
    as ⟨o, _, hPm, hlen⟩
  cases o with
  | none =>
    exfalso
    simp only [BraidModel.receiveEq, hPa, hPm, Option.map_none, reduceCtorEq] at hn
  | some m =>
    have hml : m.val.length = 160 := by rw [hlen m rfl, hpn]
    have hcs : P.ct2Size = 128 := by
      rw [hP.ct2Size 128#usize incremental_mlkem768.CIPHERTEXT2_SIZE_eq]; rfl
    simp only [BraidModel.receiveEq, hPa, hPm, Option.map_some, hcs, ite_eq_right_iff,
      reduceCtorEq, imp_false] at hn
    step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global m as ⟨sl, h_s⟩
    have h_s_len : sl.length = 160 := by simp only [Slice.length, h_s, hml]
    step with incremental_mlkem768.CIPHERTEXT2_SIZE_spec as ⟨i, h_i⟩
    have h_i' : i = 128#usize := by scalar_tac
    subst h_i'
    step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      { start := 128#usize } sl (by rw [h_s_len]; scalar_tac) as ⟨s1, h_s1, _⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s1 (by intros _ _; rfl)
      as ⟨mac, h_mac⟩
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := 128#usize } sl (by rw [h_s_len]; scalar_tac) as ⟨s2, h_s2, _⟩
    step with alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s2 (by intros _ _; rfl)
      as ⟨ct21, h_ct21⟩
    have h_ct2_val : ct21.val = m.val.take 128 := by
      have : ct21.val = s2.val := by rw [h_ct21]; rfl
      rw [this, h_s2, h_s, List.slice_zero_j]
    have h_mac_val : mac.val = m.val.drop 128 := by
      have : mac.val = s1.val := by rw [h_mac]; rfl
      rw [this, h_s1, h_s]
    have h_ct2_len : ct21.length = 128 := by
      change ct21.val.length = 128
      rw [h_ct2_val, List.length_take, hml]; rfl
    have h_mac_len : mac.length = 32 := by
      change mac.val.length = _
      rw [h_mac_val, List.length_drop, hml]
    step with recv_ct2_err_of_mac_ne P hP st.uc ct21 mac hdk hct1 h_ct2_len h_mac_len
      (by rw [ha.1]; scalar_tac) (by rw [h_mac_val, h_ct2_val]; exact hn)
    rw [r_post]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
    exact ⟨_, rfl⟩

/-- Assume `CodeAgrees P`, and that `uc` has a 2400-byte `dk` and a 960-byte `ct1`, `ct2` has 128
bytes, `mac` has 32, the root key of `uc` plus 32 bytes fits in a `usize`, and the epoch of `uc`
is below `U64.max`. If `mac` is the model's `MacCt` of
`uc.ct1 ‖ ct2` under the updated authenticator, so that the check of transition (5) passes, then
`recv_ct2 uc ct2 mac` returns `Ok`. -/
theorem recv_ct2_ok_of_mac_eq (P : CodePrims) (hP : CodeAgrees P)
    (uc : unchunked.send_ek.EkSentCt1Received) (ct2 mac : alloc.vec.Vec Std.U8)
    (hdk : uc.dk.length = 2400) (hct1 : uc.ct1.length = 960) (hct2 : ct2.length = 128)
    (hmac : mac.length = 32) (hroot : uc.auth.root_key.length + 32 ≤ Usize.max)
    (hep : uc.epoch < U64.max)
    (hc : mac.val = Auth.macCt P (Auth.update P (absAuth uc.auth) uc.epoch.val
      (P.kdfOk (P.decaps uc.dk.val uc.ct1.val ct2.val) uc.epoch.val)) uc.epoch.val
      (uc.ct1.val ++ ct2.val)) :
    unchunked.send_ek.EkSentCt1Received.recv_ct2 uc ct2 mac ⦃
      (r : core.result.Result (unchunked.send_ct.NoHeaderReceived × EpochSecret) Error) =>
      ∃ v, r = .Ok v ⦄ := by
  have hm : mac.length = authenticator.Authenticator.MACSIZE.val := by
    rw [authenticator.Authenticator.MACSIZE_spec]; exact hmac
  obtain ⟨r, hr, d, x, y, a, hd, hx, hy, har, ham, hu, ho⟩ :=
    WP.spec_imp_exists (unchunked.send_ek.EkSentCt1Received.recv_ct2_spec uc ct2 mac
      hdk hct1 hct2 hm hep hroot)
  obtain ⟨ss, hss, ⟨d', x', y', hd', hx', hy', hs⟩, -⟩ :=
    WP.spec_imp_exists (incremental_mlkem768.decaps_spec uc.dk uc.ct1 ct2 hdk hct1 hct2)
  have he : P.decaps uc.dk.val uc.ct1.val ct2.val = Fips203.Refinement.ssList d x y := by
    rw [hP.decaps _ _ _ _ hss, hs, show d' = d from Aeneas.Std.Array.ext _ _ (hd'.trans hd.symm),
      show x' = x from Aeneas.Std.Array.ext _ _ (hx'.trans hx.symm),
      show y' = y from Aeneas.Std.Array.ext _ _ (hy'.trans hy.symm)]
  have ha : absAuth a = Auth.update P (absAuth uc.auth) uc.epoch.val
      (P.kdfOk (P.decaps uc.dk.val uc.ct1.val ct2.val) uc.epoch.val) := by
    have hk : P.kdfOk (P.decaps uc.dk.val uc.ct1.val ct2.val) uc.epoch.val =
        Spqr.V1.Unchunked.SendEk.EkSentCt1Received.epochSecretOf uc.epoch
          (Fips203.Refinement.ssList d x y) := by
      rw [hP.kdfOk, he]; rfl
    exact absAuth_of_hkdf P hP uc.auth a uc.epoch _ har (by rw [hu, hk])
  rw [hr, WP.spec_ok]
  cases r with
  | Ok v => exact ⟨_, rfl⟩
  | Err err =>
    exfalso
    apply ho.1
    have hc1 : uc.ct1.val.length = 960 := hct1
    have hc2 : ct2.val.length = 128 := hct2
    let s : Slice Std.U8 := Slice.from (uc.ct1.val ++ ct2.val)
      (by rw [List.length_append, hc1, hc2]; scalar_tac)
    have hsl : s.val = uc.ct1.val ++ ct2.val := Slice.from_val _ _
    obtain ⟨t, ht, -⟩ := WP.spec_imp_exists
      (authenticator.Authenticator.mac_ct_spec a uc.epoch s
        (by rw [ham]; scalar_tac)
        (by simp only [Slice.length, hsl, List.length_append, hc1, hc2]; scalar_tac))
    have heq : t = mac := by
      apply alloc.vec.Vec.ext
      rw [mac_ct_ok P hP _ _ _ _ ht, ha, hc, hsl]
    exact ⟨s, hsl, heq ▸ ht⟩

/-- Assume `CodeAgrees P` and `ShapeInv` of `EkSentCt1Received st`, with the epoch of `st` below
`U64.max`. If `m` has 160 bytes and its last 32 bytes are the model's `MacCt` of
`st.uc.ct1 ‖ m[..128]` under the updated authenticator, then the code's check of `m` passes. -/
theorem ekSentCt1Received_checkPasses (P : CodePrims) (hP : CodeAgrees P)
    (st : send_ek.EkSentCt1Received) (m : alloc.vec.Vec Std.U8)
    (hs : ShapeInv (.EkSentCt1Received st)) (hep : st.uc.epoch < U64.max)
    (hml : m.val.length = 160)
    (hc : m.val.drop 128 = Auth.macCt P (Auth.update P (absAuth st.uc.auth) st.uc.epoch.val
      (P.kdfOk (P.decaps st.uc.dk.val st.uc.ct1.val (m.val.take 128)) st.uc.epoch.val))
      st.uc.epoch.val (st.uc.ct1.val ++ m.val.take 128)) :
    (States.EkSentCt1Received st).CheckPasses m := by
  obtain ⟨ha, hdk, hct1, -⟩ := hs
  have hb := m.property
  let ct2 := alloc.vec.Vec.from (m.val.take 128) (by simp only [List.length_take]; omega)
  let mac := alloc.vec.Vec.from (m.val.drop 128) (by simp only [List.length_drop]; omega)
  obtain ⟨r, hr, v, rfl⟩ := WP.spec_imp_exists (recv_ct2_ok_of_mac_eq P hP st.uc ct2 mac hdk hct1
    (by simp only [ct2, alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_take, hml]; rfl)
    (by simp only [mac, alloc.vec.Vec.length, alloc.vec.Vec.from_val, List.length_drop, hml])
    (by rw [ha.1]; scalar_tac) hep
    (by simp only [ct2, mac, alloc.vec.Vec.from_val]; exact hc))
  exact ⟨128#usize, ct2, mac, v, incremental_mlkem768.CIPHERTEXT2_SIZE_eq,
    alloc.vec.Vec.from_val _ _, alloc.vec.Vec.from_val _ _, hr⟩

/-- Assume `CodeAgrees P` and that `st` has a 32-byte MAC key. If `m` has 96 bytes and its last
32 bytes are the model's `MacHdr` of `m[..64]` at the epoch of `st`, then the code's check of `m`
passes. -/
theorem noHeaderReceived_checkPasses (P : CodePrims) (hP : CodeAgrees P)
    (st : send_ct.NoHeaderReceived) (m : alloc.vec.Vec Std.U8)
    (hk : st.uc.auth.mac_key.length = 32) (hml : m.val.length = 96)
    (hc : m.val.drop 64 = Auth.macHdr P (absAuth st.uc.auth) st.uc.epoch.val (m.val.take 64)) :
    (States.NoHeaderReceived st).CheckPasses m := by
  have hb := m.property
  let hdr := alloc.vec.Vec.from (m.val.take 64) (by simp only [List.length_take]; omega)
  let mac := alloc.vec.Vec.from (m.val.drop 64) (by simp only [List.length_drop]; omega)
  refine ⟨64#usize, hdr, mac, incremental_mlkem768.HEADER_SIZE_eq,
    alloc.vec.Vec.from_val _ _, alloc.vec.Vec.from_val _ _, ?_⟩
  have hkb : st.uc.auth.mac_key.length ≤ U32.max := by rw [hk]; scalar_tac
  have hhl : (alloc.vec.Vec.deref hdr).length + 41 ≤ U32.max := by
    simp only [Slice.length, alloc.vec.Vec.deref_val, hdr, alloc.vec.Vec.from_val,
      List.length_take, hml]; scalar_tac
  obtain ⟨r, hr, hiff⟩ := WP.spec_imp_exists (authenticator.Authenticator.verify_hdr_spec
    st.uc.auth st.uc.epoch (alloc.vec.Vec.deref hdr) (alloc.vec.Vec.deref mac) hkb hhl
    (by simp only [Slice.length, alloc.vec.Vec.deref_val, mac, alloc.vec.Vec.from_val,
          List.length_drop, hml, authenticator.Authenticator.MACSIZE_spec]))
  obtain ⟨t, ht, -⟩ := WP.spec_imp_exists (authenticator.Authenticator.mac_hdr_spec
    st.uc.auth st.uc.epoch (alloc.vec.Vec.deref hdr) hkb hhl)
  have htv := mac_hdr_ok P hP _ _ _ _ ht
  rw [show ({ slice := alloc.vec.Vec.deref mac } : alloc.vec.Vec Std.U8) = mac from
    alloc.vec.Vec.ext _ _ (alloc.vec.Vec.deref_val mac)] at hiff
  have hteq : t = mac := by
    apply alloc.vec.Vec.ext
    rw [htv, alloc.vec.Vec.deref_val]
    simp only [hdr, mac, alloc.vec.Vec.from_val]
    exact hc.symm
  rw [hr, hiff.mpr (hteq ▸ ht)]

/-- Assume `CodeAgrees P`. If the model's `ek` check of `ek` against `hdr` passes, then the code's
`ek_matches_header ek hdr` returns `true`. -/
theorem ek_matches_of_model (P : CodePrims) (hP : CodeAgrees P) (ek hdr : alloc.vec.Vec Std.U8)
    (hc : P.ekMatches hdr.val ek.val = true) :
    incremental_mlkem768.ek_matches_header ek hdr = ok true := by
  obtain ⟨b, hb, -⟩ := WP.spec_imp_exists (incremental_mlkem768.ek_matches_header_spec ek hdr)
  rw [hb, ← hP.ekMatches _ _ _ hb, hc]

/-- Assume `CodeAgrees P`. If chunk `c` completes decoder `d` with message `m` in the code, then
the model's decoder, after `c`, has message `m`, and `m` has twice as many bytes as `d` needs
points. -/
theorem model_of_decodes (P : CodePrims) (hP : CodeAgrees P) {d : encoding.polynomial.PolyDecoder}
    {c : encoding.Chunk} {m : alloc.vec.Vec Std.U8} (h : decodes d c m) :
    P.message (P.addChunk d c) = some m.val ∧ m.val.length = 2 * d.pts_needed.val := by
  obtain ⟨d', hadd, hm⟩ := h
  refine ⟨by rw [hP.addChunk _ _ _ hadd, hP.message _ _ hm]; rfl, ?_⟩
  rw [encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.decoded_message_length hm,
    encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk_pts_needed hadd]

/-- Assume `CodeAgrees P`, `ShapeInv s`, `Refines s σ`, and that `σ.epoch + 1` fits in a `u64`.
If `States.recv s msg` returns a Rust error, then the machine's `Receive()` on `σ` and
`absMsg msg` rejects. -/
theorem receive_none_of_err (P : CodePrims) (hP : CodeAgrees P) (s : States) (σ : State _ _)
    (msg : Message) (err : Error) (hs : ShapeInv s) (h : Refines s σ)
    (hep : σ.epoch + 1 < U64.size) (hr : States.recv s msg = ok (.Err err)) :
    BraidModel.receive P σ (absMsg msg) = none := by
  have hσe := h.epoch
  rcases Nat.lt_trichotomy msg.epoch.val s.epochOf.val with hlt | heq | hgt
  · rw [recv_of_lt s msg hlt] at hr
    simp only [ok.injEq, reduceCtorEq] at hr
  · have heq' : msg.epoch = s.epochOf := UScalar.eq_of_val_eq heq
    have hme : (absMsg msg).epoch = σ.epoch := by rw [hσe]; exact heq
    rw [receive_of_eq P hme]
    have hspec := recv_of_eq_refines s msg heq' _ hr
    obtain ⟨e, p⟩ := msg
    simp only at hspec heq'
    cases s <;> cases σ <;> simp only [Refines] at h <;>
      rcases p with _ | c | c | c | (_ | _) | c | c <;>
      simp only [specRecvEq, reduceCtorEq] at hspec <;>
      simp only [absMsg]
    all_goals split_ifs at hspec with hA hR
    next =>
      obtain ⟨_, -, hnc⟩ := hR
      exact absurd trivial hnc
    next st _ _ _ _ _ =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, hpn⟩ := h
      obtain ⟨m, hD, hnc⟩ := hR
      obtain ⟨hmsg, hml⟩ := model_of_decodes P hP hD
      rw [hpn] at hml
      have hcs : P.ct2Size = 128 := by
        rw [hP.ct2Size 128#usize incremental_mlkem768.CIPHERTEXT2_SIZE_eq]; rfl
      have hmax : st.uc.epoch < U64.max := by simp only [State.epoch] at hep; scalar_tac
      simp only [receiveEq, hmsg, hcs]
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      exact fun hc => hnc (ekSentCt1Received_checkPasses P hP st m hs hmax hml hc)
    next st _ _ _ =>
      obtain ⟨rfl, rfl, rfl, hk, hpn⟩ := h
      obtain ⟨m, hD, hnc⟩ := hR
      obtain ⟨hmsg, hml⟩ := model_of_decodes P hP hD
      rw [hpn] at hml
      have hhs : P.headerSize = 64 := by
        rw [hP.headerSize 64#usize incremental_mlkem768.HEADER_SIZE_eq]; rfl
      simp only [receiveEq, hmsg, hhs]
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      exact fun hc => hnc (noHeaderReceived_checkPasses P hP st m hk hml hc)
    all_goals
      obtain ⟨m, hD, hnc⟩ := hR
      casesm* _ ∧ _
      subst_vars
      obtain ⟨hmsg, -⟩ := model_of_decodes P hP hD
      simp only [receiveEq, hmsg]
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      exact fun hc => hnc (ek_matches_of_model P hP m _ hc)
  · by_cases hc2 : ∃ st, s = .Ct2Sampled st ∧ msg.epoch.val = st.uc.epoch.val + 1
    · obtain ⟨st, rfl, he⟩ := hc2
      rw [recv_Ct2Sampled_next_epoch st msg he] at hr
      simp only [ok.injEq, reduceCtorEq] at hr
    have hme : σ.epoch < (absMsg msg).epoch := by rw [hσe]; exact hgt
    cases s
    case Ct2Sampled st =>
      cases σ <;> simp only [Refines] at h
      obtain ⟨rfl, -, -⟩ := h
      have hne : ¬ (absMsg msg).epoch = st.uc.epoch.val + 1 := fun h' => hc2 ⟨st, rfl, h'⟩
      simp only [State.epoch] at hme
      simp only [BraidModel.receive, hne, ↓reduceIte, gt_iff_lt, hme]
    all_goals
      cases σ <;> simp only [Refines] at h
      simp only [BraidModel.receive, gt_iff_lt, hme, ↓reduceIte]

/-- Assume `ShapeInv s`, and that if `s` is `EkSentCt1Received` and `msg` carries a `Ct2` chunk,
the epoch of `s` is below `U64.max`. Then the preconditions of every handler that `recv s msg`
can call hold. -/
theorem recvHandlerPre_of_shapeInv (s : States) (msg : Message) (hs : ShapeInv s)
    (hep : ∀ st c, s = .EkSentCt1Received st → msg.payload = .Ct2 c → st.uc.epoch < U64.max) :
    States.recvHandlerPre s msg := by
  constructor
  · rintro st c rfl -
    obtain ⟨-, -, hek, -⟩ := hs
    exact ⟨incremental_mlkem768.CIPHERTEXT1_SIZE_spec, hek⟩
  · rintro st c rfl -
    obtain ⟨-, -, -, hd⟩ := hs
    obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
    exact ⟨hcap, hd.2.2, hd.1⟩
  · rintro st c rfl -
    exact ⟨by scalar_tac, incremental_mlkem768.CIPHERTEXT2_SIZE_spec⟩
  · rintro st c rfl hp
    obtain ⟨ha, hdk, hct1, hd⟩ := hs
    obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
    exact ⟨by scalar_tac, hcap, hd.2.2, hd.1, incremental_mlkem768.CIPHERTEXT2_SIZE_spec, hdk,
      hct1, hep st c rfl hp, by rw [ha.1]; scalar_tac⟩
  · rintro st c rfl -
    obtain ⟨ha, hd⟩ := hs
    obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
    exact ⟨by scalar_tac, hcap, hd.2.2, hd.1,
      incremental_mlkem768.ENCAPSULATION_KEY_SIZE_spec, by rw [ha.2]; scalar_tac⟩
  · rintro st c rfl -
    obtain ⟨ha, -, hes, hct1, -, hd⟩ := hs
    obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
    exact ⟨by scalar_tac, hcap, hd.2.2, hd.1, hes, by rw [ha.2]; scalar_tac,
      by rw [hct1]; scalar_tac⟩
  · rintro st rfl -
    obtain ⟨ha, hes, hek, hct1, -⟩ := hs
    exact ⟨hek, hes, by rw [ha.2]; scalar_tac, by rw [hct1]; scalar_tac⟩
  · rintro st c rfl -
    obtain ⟨ha, -, hes, hct1, hd⟩ := hs
    obtain ⟨-, hcap, -, -, -⟩ := DecoderInv.ready (by norm_num) hd
    exact ⟨by scalar_tac, hcap, hd.2.2, hd.1, hes, by rw [ha.2]; scalar_tac,
      by rw [hct1]; scalar_tac⟩

/-- Assume `ShapeInv s`, and that if `s` is `EkSentCt1Received` and `msg` carries a `Ct2` chunk,
the epoch of `s` is below `U64.max`. Then `recv s msg` returns a value: it does not panic. -/
theorem recv_ok_of_shapeInv (s : States) (msg : Message) (hs : ShapeInv s)
    (hep : ∀ st c, s = .EkSentCt1Received st → msg.payload = .Ct2 c → st.uc.epoch < U64.max) :
    ∃ r, States.recv s msg = ok r := by
  obtain ⟨r, hr, -⟩ := WP.spec_imp_exists
    (States.recv_spec s msg fun _ => recvHandlerPre_of_shapeInv s msg hs hep)
  exact ⟨r, hr⟩

/-- Assume `ShapeInv s`, and let `fill_bytes` of the generator succeed on every input. Then
`send` on `s` returns `Ok`. -/
theorem send_ok_of_fill {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core_1.CryptoRng R)
    (s : States) (hs : ShapeInv s) (rng : R)
    (hfill : ∀ (r : R) (b : Slice Std.U8),
      i₁.rand_core_1RngCoreInst.fill_bytes r b ⦃ fun _ => True ⦄) :
    States.send i₁ i₂ s rng ⦃ (p : core.result.Result Send Error × R) =>
      ∃ out, p.1 = .Ok out ⦄ := by
  cases s <;> simp only [ShapeInv] at hs <;> unfold States.send
  case KeysUnsampled st =>
    simp only [send_ek.KeysUnsampled.epoch, bind_ok]
    step with send_ek.KeysUnsampled.send_hdr_chunk_spec i₁ i₂ st rng hfill
      (by rw [hs.2]; scalar_tac)
    exact ⟨_, rfl⟩
  case HeaderReceived st =>
    obtain ⟨ha, hhdr, -⟩ := hs
    simp only [send_ct.HeaderReceived.epoch, bind_ok]
    step with send_ct.HeaderReceived.send_ct1_chunk_spec i₁ i₂ st rng hhdr hfill
      (by rw [ha.1]; scalar_tac)
    exact ⟨_, rfl⟩
  case KeysSampled st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2.2.2
    simp only [send_ek.KeysSampled.epoch, bind_ok]
    step with send_ek.KeysSampled.send_hdr_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  case HeaderSent st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2.2.1
    simp only [send_ek.HeaderSent.epoch, bind_ok]
    step with send_ek.HeaderSent.send_ek_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  case Ct1Received st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2.2.2
    simp only [send_ek.Ct1Received.epoch, bind_ok]
    step with send_ek.Ct1Received.send_ek_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  case Ct1Sampled st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2.2.2.2.1
    simp only [send_ct.Ct1Sampled.epoch, bind_ok]
    step with send_ct.Ct1Sampled.send_ct1_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  case EkReceivedCt1Sampled st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2.2.2.2
    simp only [send_ct.EkReceivedCt1Sampled.epoch, bind_ok]
    step with send_ct.EkReceivedCt1Sampled.send_ct1_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  case Ct2Sampled st =>
    obtain ⟨hr, -⟩ := EncoderInv.ready (by norm_num) hs.2
    simp only [send_ct.Ct2Sampled.epoch, bind_ok]
    step with send_ct.Ct2Sampled.send_ct2_chunk_spec st hr.1 hr.2
    exact ⟨_, rfl⟩
  all_goals
    simp only [send_ek.EkSentCt1Received.epoch, send_ct.NoHeaderReceived.epoch,
      send_ct.Ct1Acknowledged.epoch, bind_ok, WP.spec_ok]
    exact ⟨_, rfl⟩

/-- Assume `SeededAgrees P`, `ShapeInv s`, `Refines s σ`, and that `buf` has the length that
`send` on `s` draws. Then `send` on `s` with the constant generator for `buf` returns `Ok`, and
its state, message and key match the machine's `Send()` on `σ` with randomness `buf` and
`Deviation.ct1AckAccepted` applied. -/
@[correctness_spec, braid_spec "§2.5", braid_deviation Deviation.ct1AckAccepted]
theorem send_ok (P : CodePrims) (hP : SeededAgrees P) (s : States) (σ : State _ _)
    (hs : ShapeInv s) (h : Refines s σ) (buf : Slice Std.U8) (hbuf : buf.length = sendLen s) :
    ∃ out, States.send (constRng buf) (constCrypto buf) s () = ok (.Ok out, ()) ∧
      Refines out.state (BraidModel.send P σ buf.val).1 ∧
      absMsg out.msg = (BraidModel.send P σ buf.val).2.1 ∧
      out.key.map absKey = (BraidModel.send P σ buf.val).2.2 := by
  obtain ⟨⟨r, u⟩, hp, out, hout⟩ := WP.spec_imp_exists
    (send_ok_of_fill (constRng buf) (constCrypto buf) s hs ()
      (fun _ _ => by simp only [constRng, constCore, WP.spec_ok]))
  subst hout
  exact ⟨out, hp, send_refines_seeded P hP s σ h buf hbuf out hp⟩

/-- Assume `CodeAgrees P`, `ShapeInv s`, `Refines s σ`, and that `σ.epoch + 1` fits in a
`u64`. If the machine's `Receive()` on `σ` and `absMsg msg` returns `σ'` and `k`, then
`States.recv s msg` returns `Ok`, its state refines `σ'`, and its key maps to `k`. -/
@[correctness_spec, braid_spec "§2.5",
  braid_deviation Deviation.futureEpochError Deviation.ct1AckAccepted Deviation.lateEkChunk]
theorem recv_ok (P : CodePrims) (hP : CodeAgrees P) (s : States) (σ : State _ _)
    (msg : Message) (σ' : State _ _) (k : Option BraidModel.Key) (hs : ShapeInv s)
    (h : Refines s σ) (hep : σ.epoch + 1 < U64.size)
    (hm : BraidModel.receive P σ (absMsg msg) = some (σ', k)) :
    ∃ out, States.recv s msg = ok (.Ok out) ∧ Refines out.state σ' ∧
      out.key.map absKey = k := by
  have hmax : ∀ st c, s = .EkSentCt1Received st → msg.payload = .Ct2 c →
      st.uc.epoch < U64.max := by
    rintro st c rfl -
    rw [h.epoch] at hep
    simp only [States.epochOf] at hep
    scalar_tac
  obtain ⟨r, hr⟩ := recv_ok_of_shapeInv s msg hs hmax
  cases r with
  | Err err =>
    rw [receive_none_of_err P hP s σ msg err hs h hep hr] at hm
    cases hm
  | Ok out =>
    obtain ⟨σ'', h1, h2⟩ := recv_refines P hP s σ h msg out hr
    rw [hm, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨out, hr, h2, rfl⟩

/-- Assume `CodeAgrees P`, `ShapeInv s` and `Refines s σ`. If the machine's `Receive()` on `σ`
and `absMsg msg` rejects, then `States.recv s msg` returns a Rust error: it does not panic. -/
@[correctness_spec, braid_spec "§2.5",
  braid_deviation Deviation.futureEpochError Deviation.ct1AckAccepted Deviation.lateEkChunk]
theorem recv_err (P : CodePrims) (hP : CodeAgrees P) (s : States) (σ : State _ _)
    (msg : Message) (hs : ShapeInv s) (h : Refines s σ)
    (hm : BraidModel.receive P σ (absMsg msg) = none) :
    ∃ err, States.recv s msg = ok (.Err err) := by
  have hfin : ∀ r, States.recv s msg = ok r → ∃ err, States.recv s msg = ok (.Err err) := by
    rintro (out | err) hr
    · obtain ⟨σ', h1, -⟩ := recv_refines P hP s σ h msg out hr
      rw [hm] at h1; cases h1
    · exact ⟨err, hr⟩
  by_cases hmax : ∀ st c, s = .EkSentCt1Received st → msg.payload = .Ct2 c →
      st.uc.epoch < U64.max
  · obtain ⟨r, hr⟩ := recv_ok_of_shapeInv s msg hs hmax
    exact hfin r hr
  push Not at hmax
  obtain ⟨st, c, rfl, hp, -⟩ := hmax
  rcases Nat.lt_trichotomy msg.epoch.val st.uc.epoch.val with hlt | heq | hgt
  · exact hfin _ (recv_of_lt _ msg hlt)
  · have heq' : msg.epoch = st.uc.epoch := UScalar.eq_of_val_eq heq
    cases σ <;> simp only [Refines] at h
    case ekSentCt1Received e a dk ct1 d =>
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -⟩ := h
      rw [receive_of_eq P (by simp only [absMsg, State.epoch, heq])] at hm
      obtain ⟨ep, p⟩ := msg
      simp only at hp heq'
      subst hp heq'
      obtain ⟨r, hr, e, rfl⟩ :=
        WP.spec_imp_exists (recv_ct2_chunk_err_of_none P hP st c hs hm)
      refine ⟨e, ?_⟩
      simp only [States.recv, send_ek.EkSentCt1Received.epoch, lift, core.cmp.impls.OrdU64.cmp,
        bind_ok, Nat.compare_eq_eq.2 rfl, hr, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
  · exact hfin _ (recv_of_gt _ msg hgt (fun _ h' => by cases h'))

end spqr.v1.chunked.states
