/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Unchunked.SendEk.Serialize.EkSentCt1Received.FromPb
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.FromPb
import Spqr.Specs.IncrementalMlkem768.CIPHERTEXT2_SIZE
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.EkSentCt1Received.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::send_ek::serialize::EkSentCt1Received::from_pb`

Converts a chunked `EkSentCt1Received` state from the protobuf form
(`spqr::proto::pq_ratchet::v1_state::chunked::EkSentCt1Received`), as read back from disk, into the
in-memory Rust form (`spqr::v1::chunked::send_ek::EkSentCt1Received`). It first checks the fact that
a present decoder `receiving_ct2` needs `80` points, the value of `(CIPHERTEXT2_SIZE + MACSIZE) / 2`
(`Error::MsgDecode` otherwise). The chunked state has two fields, `uc` and `receiving_ct2`, and the
corresponding protobuf fields are both optional, so each must be present (`Error::StateDecode`
otherwise). The unchunked part `uc` is converted with the unchunked `EkSentCt1Received::from_pb`,
whose error is propagated, and the decoder `receiving_ct2` with `PolyDecoder::from_pb`, whose
`PolynomialError` is mapped to `Error::StateDecode`. The result is pinned to the pure functional
model `FunctionalModels.fromPb`, which in turn calls the functional models of the component
conversions. The reverse direction is `into_pb`.

**Source**: spqr/src/v1/chunked/send_ek/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.encoding.polynomial
namespace spqr.v1.chunked.send_ek.serialize.EkSentCt1Received

/-- **Spec theorem for `spqr::v1::chunked::send_ek::serialize::EkSentCt1Received::from_pb`**
• The call always succeeds (no panic).
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.fromPb` (see def).
-/
@[step]
theorem from_pb_spec (pb : proto.pq_ratchet.v1_state.chunked.EkSentCt1Received) :
    from_pb pb ⦃ (result : core.result.Result v1.chunked.send_ek.EkSentCt1Received Error) =>
      result = FunctionalModels.fromPb pb ⦄ := by
  have h_err (u : proto.pq_ratchet.v1_state.unchunked.EkSentCt1Received) (e : Error)
      (h : unchunked.send_ek.serialize.EkSentCt1Received.FunctionalModels.fromPb u = .Err e) :
      e = Error.StateDecode := by
    unfold unchunked.send_ek.serialize.EkSentCt1Received.FunctionalModels.fromPb at h
    split at h <;> cases h
    rfl
  have h_ok {α β : Type} {x : α} {f : α → Result β} {P : WP.Post β} (h : f x ⦃ P ⦄) :
      Std.bind (ok x) f ⦃ P ⦄ := (bind_ok x f).symm ▸ h
  rcases pb with ⟨uc?, ct2?⟩
  rewrite [FunctionalModels.fromPb]
  refine WP.spec_bind (Pₘ := fun ob =>
    (ob = (ct2?, true) ∧ ∃ d ∈ ct2?, d.pts_needed.val ≠ 80) ∨
      ob = (ct2?, false) ∧ ¬∃ d ∈ ct2?, d.pts_needed.val ≠ 80) ?_ ?_
  · rcases ct2? with _ | d
    · exact (WP.spec_ok _).mpr (.inr ⟨rfl, fun h => h.elim fun _ h => Option.not_mem_none _ h.1⟩)
    have hcast := U32.cast_Usize_val_eq d.pts_needed
    refine h_ok ?_
    rewrite [incremental_mlkem768.CIPHERTEXT2_SIZE_eq, bind_ok, authenticator.Authenticator.MACSIZE]
    refine WP.spec_bind (Usize.add_spec (le_trans (by decide) Usize.cMax_bound_concrete.1)) ?_
    intro i2 hi2v
    refine WP.spec_bind (Usize.div_spec i2 (by decide)) ?_
    intro i3 hi3v
    replace hi3v : i3.val = 80 := hi3v.trans (congrArg (· / 2) hi2v)
    rcases hb : UScalar.cast .Usize d.pts_needed != i3 with _ | _
    · have hn : d.pts_needed.val = 80 :=
        hcast.symm.trans ((congrArg UScalar.val (bne_eq_false_iff_eq.mp hb)).trans hi3v)
      exact h_ok ((WP.spec_ok _).mpr
        (.inr ⟨rfl, fun h => h.elim fun _ h => h.2 (Option.some.inj h.1 ▸ hn)⟩))
    · exact h_ok ((WP.spec_ok _).mpr (.inl ⟨rfl, d, rfl, fun hn =>
        bne_iff_ne.mp hb (UScalar.eq_of_val_eq (hcast.trans (hn.trans hi3v.symm)))⟩))
  rintro _ (⟨rfl, hg⟩ | ⟨rfl, hg⟩)
  · rewrite [ite_eq_left hg]
    exact (WP.spec_ok _).mpr rfl
  rewrite [ite_eq_right hg]
  rcases uc? with _ | u
  · refine h_ok (h_ok ?_)
    exact core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      _ _ _ _ rfl
  refine h_ok (h_ok ?_)
  rewrite [Option.map_some]
  refine WP.spec_bind (unchunked.send_ek.serialize.EkSentCt1Received.from_pb_spec u) ?_
  rintro _ rfl
  rcases hu : unchunked.send_ek.serialize.EkSentCt1Received.FunctionalModels.fromPb u with uc | e
  swap
  · obtain rfl := h_err u e hu
    refine h_ok ?_
    exact core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      _ _ _ _ rfl
  refine h_ok ?_
  rcases ct2? with _ | d
  · refine h_ok (h_ok ?_)
    exact core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      _ _ _ _ rfl
  refine h_ok (h_ok ?_)
  rewrite [Option.map_some]
  refine WP.spec_bind (PolyDecoder.from_pb_spec d) ?_
  rintro _ rfl
  rcases PolyDecoder.FunctionalModels.fromPb d with s | e
  · exact h_ok (h_ok ((WP.spec_ok _).mpr rfl))
  rewrite [core.result.Result.map_err_Err]
  dsimp only [from_pb.closure.Insts.CoreOpsFunctionFnOnceTuplePolynomialErrorError.call_once]
  rewrite [bind_ok, bind_ok, core.result.Result.Insts.CoreOpsTry.branch.eq_2, bind_ok]
  exact core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    _ _ _ _ rfl

end spqr.v1.chunked.send_ek.serialize.EkSentCt1Received
