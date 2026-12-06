/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Unchunked.SendCt.Serialize.NoHeaderReceived.FromPb
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.FromPb
import Spqr.Specs.IncrementalMlkem768.HEADER_SIZE
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.NoHeaderReceived.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::send_ct::serialize::NoHeaderReceived::from_pb`

Converts a chunked `NoHeaderReceived` state from the protobuf form
(`spqr::proto::pq_ratchet::v1_state::chunked::NoHeaderReceived`), as read back from disk, into the
in-memory Rust form (`spqr::v1::chunked::send_ct::NoHeaderReceived`). It first checks the fact that
a present decoder `receiving_hdr` needs `48` points, the value of `(HEADER_SIZE + MACSIZE) / 2`
(`Error::MsgDecode` otherwise). The chunked state has two fields, `uc` and `receiving_hdr`, and the
corresponding protobuf fields are both optional, so each must be present (`Error::StateDecode`
otherwise). The unchunked part `uc` is converted with the unchunked `NoHeaderReceived::from_pb`,
whose error is propagated, and the decoder `receiving_hdr` with `PolyDecoder::from_pb`, whose
`PolynomialError` is mapped to `Error::StateDecode`. The result is pinned to the pure functional
model `FunctionalModels.fromPb`, which in turn calls the functional models of the component
conversions. The reverse direction is `into_pb`.

**Source**: spqr/src/v1/chunked/send_ct/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.encoding.polynomial
namespace spqr.v1.chunked.send_ct.serialize.NoHeaderReceived

/-- **Spec theorem for `spqr::v1::chunked::send_ct::serialize::NoHeaderReceived::from_pb`**
• The call always succeeds (no panic).
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.fromPb` (see def).
-/
@[step]
theorem from_pb_spec (pb : proto.pq_ratchet.v1_state.chunked.NoHeaderReceived) :
    from_pb pb ⦃ (result : core.result.Result v1.chunked.send_ct.NoHeaderReceived Error) =>
      result = FunctionalModels.fromPb pb ⦄ := by
  have h_ok {α β : Type} {x : α} {f : α → Result β} {P : WP.Post β} (h : f x ⦃ P ⦄) :
      Std.bind (ok x) f ⦃ P ⦄ := (bind_ok x f).symm ▸ h
  have h_exit := core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
    v1.chunked.send_ct.NoHeaderReceived (core.convert.FromSame Error) Error.StateDecode _ rfl
  rcases pb with ⟨uc?, hdr?⟩
  rewrite [FunctionalModels.fromPb]
  refine WP.spec_bind (Pₘ := fun ob =>
    (ob = (hdr?, true) ∧ ∃ d ∈ hdr?, d.pts_needed.val ≠ 48) ∨
      ob = (hdr?, false) ∧ ¬∃ d ∈ hdr?, d.pts_needed.val ≠ 48) ?_ ?_
  · rcases hdr? with _ | d
    · exact (WP.spec_ok _).mpr (.inr ⟨rfl, fun h => h.elim fun _ h => Option.not_mem_none _ h.1⟩)
    rewrite [incremental_mlkem768.HEADER_SIZE_eq, authenticator.Authenticator.MACSIZE]
    refine h_ok (WP.spec_bind (Usize.add_spec (le_trans (by decide) Usize.cMax_bound_concrete.1))
      fun i1 hi1v => WP.spec_bind (Usize.div_spec i1 (by decide)) fun i2 hi2v => ?_)
    replace hi2v : i2.val = 48 := hi2v.trans (congrArg (· / 2) hi1v)
    have hcast : (UScalar.cast .U32 i2).val = 48 :=
      (UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (hi2v.trans_lt (by decide))).trans hi2v
    refine h_ok ?_
    rcases hb : d.pts_needed != UScalar.cast .U32 i2 with _ | _
    · have hn : d.pts_needed.val = 48 :=
        (congrArg UScalar.val (bne_eq_false_iff_eq.mp hb)).trans hcast
      exact h_ok ((WP.spec_ok _).mpr
        (.inr ⟨rfl, fun h => h.elim fun _ h => h.2 (Option.some.inj h.1 ▸ hn)⟩))
    · exact h_ok ((WP.spec_ok _).mpr (.inl ⟨rfl, d, rfl, fun hn =>
        bne_iff_ne.mp hb (UScalar.eq_of_val_eq (hn.trans hcast.symm))⟩))
  rintro _ (⟨rfl, hg⟩ | ⟨rfl, hg⟩)
  · exact (WP.spec_ok _).mpr (ite_eq_left hg).symm
  rewrite [ite_eq_right hg]
  rcases uc? with _ | u
  · exact h_ok (h_ok h_exit)
  rewrite [Option.map_some]
  refine h_ok (h_ok (WP.spec_bind (unchunked.send_ct.serialize.NoHeaderReceived.from_pb_spec u) ?_))
  rintro _ rfl
  rcases u with ⟨epoch, _ | auth⟩
  · exact h_ok h_exit
  refine h_ok ?_
  rcases hdr? with _ | d
  · exact h_ok (h_ok h_exit)
  rewrite [Option.map_some]
  refine h_ok (h_ok (WP.spec_bind (PolyDecoder.from_pb_spec d) ?_))
  rintro _ rfl
  rcases PolyDecoder.FunctionalModels.fromPb d with s | e
  · exact h_ok (h_ok ((WP.spec_ok _).mpr rfl))
  rewrite [core.result.Result.map_err_Err, Std.bind_assoc]
  exact h_ok (h_ok (h_ok h_exit))

end spqr.v1.chunked.send_ct.serialize.NoHeaderReceived
