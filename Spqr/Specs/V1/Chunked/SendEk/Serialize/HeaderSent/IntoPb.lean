/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Unchunked.SendEk.Serialize.EkSent.IntoPb
import Spqr.Specs.Encoding.Polynomial.PolyEncoder.IntoPb
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.IntoPb
public import Spqr.Specs.Encoding.Polynomial.PolyEncoder.Defs
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.HeaderSent.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::send_ek::serialize::HeaderSent::into_pb`

Converts a chunked `HeaderSent` state from its in-memory Rust form
(`spqr::v1::chunked::send_ek::HeaderSent`) into the protobuf form
(`spqr::proto::pq_ratchet::v1_state::chunked::HeaderSent`) used for saving it to disk. The chunked
state has three fields, each converted separately and wrapped in `Some` since the corresponding
protobuf fields are optional: the unchunked part `uc` with the unchunked `EkSent::into_pb`, the
encoder `sending_ek` with `PolyEncoder::into_pb` and the decoder `receiving_ct1` with
`PolyDecoder::into_pb`, whose overflow hypotheses this spec inherits. The result is pinned to the
pure functional model `FunctionalModels.intoPb`, which in turn calls the functional models of the
component conversions. The reverse direction is `from_pb`.

**Source**: spqr/src/v1/chunked/send_ek/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result
namespace spqr.v1.chunked.send_ek.serialize.HeaderSent

/-- **Spec theorem for `spqr::v1::chunked::send_ek::serialize::HeaderSent::into_pb`**
• The call always succeeds (no panic) under the overflow hypotheses inherited from
  `PolyEncoder::into_pb` for `self.sending_ek`: `2 * len ≤ Usize.max` on the coefficient count `len`
  of every stored point and polynomial, and from `PolyDecoder::into_pb` for `self.receiving_ct1`:
  `4 * len ≤ Usize.max` on the number `len` of points in every slot.
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.intoPb` (see def).
-/
@[step]
theorem into_pb_spec (self : v1.chunked.send_ek.HeaderSent)
    (h_overflow_points : ∀ points, self.sending_ek.s = .Points points →
      ∀ j < points.length, 2 * points[j]!.value.length ≤ Usize.max)
    (h_overflow_polys : ∀ polys, self.sending_ek.s = .Polys polys →
      ∀ j < polys.length, 2 * polys[j]!.degree ≤ Usize.max)
    (h_overflow : ∀ s ∈ self.receiving_ct1.pts.val, 4 * s.length ≤ Usize.max) :
    into_pb self ⦃ (result : proto.pq_ratchet.v1_state.chunked.HeaderSent) =>
      result = FunctionalModels.intoPb self ⦄ := by
  exact WP.spec_bind (unchunked.send_ek.serialize.EkSent.into_pb_spec self.uc)
    fun _ h => h.symm ▸ WP.spec_bind
      (encoding.polynomial.PolyEncoder.into_pb_spec self.sending_ek h_overflow_points
        h_overflow_polys)
      fun _ h => h.symm ▸ WP.spec_bind
        (encoding.polynomial.PolyDecoder.into_pb_spec self.receiving_ct1 h_overflow)
        fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl

end spqr.v1.chunked.send_ek.serialize.HeaderSent
