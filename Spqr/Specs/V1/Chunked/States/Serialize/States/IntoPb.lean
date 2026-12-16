/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysUnsampled.IntoPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysSampled.IntoPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.HeaderSent.IntoPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.Ct1Received.IntoPb
import Spqr.Specs.V1.Chunked.SendEk.Serialize.EkSentCt1Received.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.NoHeaderReceived.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.HeaderReceived.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Sampled.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.EkReceivedCt1Sampled.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Acknowledged.IntoPb
import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct2Sampled.IntoPb
public import Spqr.Specs.Encoding.Polynomial.PolyEncoder.Defs
public import Spqr.Specs.V1.Chunked.States.Serialize.States.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::states::serialize::States::into_pb`

Converts a chunked `States` value from its in-memory Rust form (`spqr::v1::chunked::states::States`)
into the protobuf form (`spqr::proto::pq_ratchet::V1State`) used for saving it to disk. The wrapped
state is converted with the `into_pb` of its variant, whose overflow hypotheses this spec inherits;
the variant is kept and the converted state is wrapped in `Some`. The result is pinned to the pure
functional model `FunctionalModels.intoPb`, which in turn calls the functional models of the
component conversions. The reverse direction is `from_pb`.

**Source**: spqr/src/v1/chunked/states/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.v1.chunked.send_ek.serialize spqr.v1.chunked.send_ct.serialize
namespace spqr.v1.chunked.states.serialize.States

/-- **Encoder of the wrapped chunked state of `spqr::v1::chunked::states::States`**
• The `PolyEncoder` held by the wrapped state (its field `sending_hdr`, `sending_ek`, `sending_ct1`
  or `sending_ct2`, depending on the variant); `none` for the five variants without an encoder.
• Lets `into_pb_spec` state the overflow hypotheses inherited from `PolyEncoder::into_pb` once for
  all variants.
-/
def encoder? (self : v1.chunked.states.States) : Option encoding.polynomial.PolyEncoder :=
  match self with
  | .KeysSampled state => some state.sending_hdr
  | .HeaderSent state => some state.sending_ek
  | .Ct1Received state => some state.sending_ek
  | .Ct1Sampled state => some state.sending_ct1
  | .EkReceivedCt1Sampled state => some state.sending_ct1
  | .Ct2Sampled state => some state.sending_ct2
  | _ => none

/-- **Decoder of the wrapped chunked state of `spqr::v1::chunked::states::States`**
• The `PolyDecoder` held by the wrapped state (its field `receiving_ct1`, `receiving_ct2`,
  `receiving_hdr` or `receiving_ek`, depending on the variant); `none` for the five variants without
  a decoder.
• Lets `into_pb_spec` state the overflow hypotheses inherited from `PolyDecoder::into_pb` once for
  all variants.
-/
def decoder? (self : v1.chunked.states.States) : Option encoding.polynomial.PolyDecoder :=
  match self with
  | .HeaderSent state => some state.receiving_ct1
  | .EkSentCt1Received state => some state.receiving_ct2
  | .NoHeaderReceived state => some state.receiving_hdr
  | .HeaderReceived state => some state.receiving_ek
  | .Ct1Sampled state => some state.receiving_ek
  | .Ct1Acknowledged state => some state.receiving_ek
  | _ => none

/-- **Spec theorem for `spqr::v1::chunked::states::serialize::States::into_pb`**
• The call always succeeds (no panic) under the overflow hypotheses inherited from
  `PolyEncoder::into_pb` for the encoder of the wrapped state (`encoder?`), if it has one:
  `2 * len ≤ Usize.max` on the coefficient count `len` of every stored point and polynomial, and
  from `PolyDecoder::into_pb` for its decoder (`decoder?`), if it has one: `4 * len ≤ Usize.max` on
  the number `len` of points in every slot.
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.intoPb` (see def).
-/
@[step]
theorem into_pb_spec (self : v1.chunked.states.States)
    (h_overflow_points : ∀ enc, encoder? self = some enc → ∀ points, enc.s = .Points points →
      ∀ j < points.length, 2 * points[j]!.value.length ≤ Usize.max)
    (h_overflow_polys : ∀ enc, encoder? self = some enc → ∀ polys, enc.s = .Polys polys →
      ∀ j < polys.length, 2 * polys[j]!.degree ≤ Usize.max)
    (h_overflow : ∀ dec, decoder? self = some dec → ∀ s ∈ dec.pts.val, 4 * s.length ≤ Usize.max) :
    into_pb self ⦃ (result : proto.pq_ratchet.V1State) =>
      result = FunctionalModels.intoPb self ⦄ := by
  rcases self with s | s | s | s | s | s | s | s | s | s | s
  · exact WP.spec_bind (KeysUnsampled.into_pb_spec s) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (KeysSampled.into_pb_spec s (h_overflow_points _ rfl)
      (h_overflow_polys _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (HeaderSent.into_pb_spec s (h_overflow_points _ rfl) (h_overflow_polys _ rfl)
      (h_overflow _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (Ct1Received.into_pb_spec s (h_overflow_points _ rfl)
      (h_overflow_polys _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (EkSentCt1Received.into_pb_spec s (h_overflow _ rfl))
      fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (NoHeaderReceived.into_pb_spec s (h_overflow _ rfl))
      fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (HeaderReceived.into_pb_spec s (h_overflow _ rfl))
      fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (Ct1Sampled.into_pb_spec s (h_overflow_points _ rfl) (h_overflow_polys _ rfl)
      (h_overflow _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (EkReceivedCt1Sampled.into_pb_spec s (h_overflow_points _ rfl)
      (h_overflow_polys _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (Ct1Acknowledged.into_pb_spec s (h_overflow _ rfl))
      fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl
  · exact WP.spec_bind (Ct2Sampled.into_pb_spec s (h_overflow_points _ rfl)
      (h_overflow_polys _ rfl)) fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl

end spqr.v1.chunked.states.serialize.States
