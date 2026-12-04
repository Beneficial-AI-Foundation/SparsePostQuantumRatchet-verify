/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysUnsampled.FromPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysSampled.FromPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.HeaderSent.FromPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.Ct1Received.FromPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.EkSentCt1Received.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.NoHeaderReceived.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.HeaderReceived.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Sampled.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.EkReceivedCt1Sampled.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Acknowledged.FromPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct2Sampled.FromPb
public import Spqr.Specs.V1.Chunked.States.Serialize.States.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::states::serialize::States::from_pb`

Converts a chunked `States` value from the protobuf form (`spqr::proto::pq_ratchet::V1State`), as
read back from disk, into the in-memory Rust form (`spqr::v1::chunked::states::States`). An absent
`inner_state` is `Error::StateDecode`; otherwise the wrapped state is converted with the `from_pb`
of its variant, whose error is propagated, and the variant is kept. The result is pinned to the pure
functional model `FunctionalModels.fromPb`, which in turn calls the functional models of the
component conversions. The reverse direction is `into_pb`.

**Source**: spqr/src/v1/chunked/states/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.v1.chunked.send_ek.serialize spqr.v1.chunked.send_ct.serialize
namespace spqr.v1.chunked.states.serialize.States

/-- **Spec theorem for `spqr::v1::chunked::states::serialize::States::from_pb`**
• The call always succeeds (no panic).
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.fromPb` (see def).
-/
@[step]
theorem from_pb_spec (pb : proto.pq_ratchet.V1State) :
    from_pb pb ⦃ (result : core.result.Result v1.chunked.states.States Error) =>
      result = FunctionalModels.fromPb pb ⦄ := by
  have h_ok {α β : Type} {x : α} {f : α → Result β} {P : WP.Post β} (h : f x ⦃ P ⦄) :
      Std.bind (ok x) f ⦃ P ⦄ := (bind_ok x f).symm ▸ h
  have h_exit (e : Error) :=
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      v1.chunked.states.States (core.convert.FromSame Error) e _ rfl
  rcases pb with ⟨_ | (p | p | p | p | p | p | p | p | p | p | p)⟩ <;>
    dsimp only [FunctionalModels.fromPb]
  · exact (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (KeysUnsampled.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (KeysSampled.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (HeaderSent.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (Ct1Received.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (EkSentCt1Received.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (NoHeaderReceived.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (HeaderReceived.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (Ct1Sampled.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (EkReceivedCt1Sampled.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (Ct1Acknowledged.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)
  · exact WP.spec_bind (Ct2Sampled.from_pb_spec p) fun r h => h ▸ r.casesOn
      (fun _ => h_ok ((WP.spec_ok _).mpr rfl)) fun e => h_ok (h_exit e)

end spqr.v1.chunked.states.serialize.States
