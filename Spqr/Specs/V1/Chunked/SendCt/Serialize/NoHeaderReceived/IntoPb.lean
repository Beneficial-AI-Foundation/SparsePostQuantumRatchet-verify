/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
import Spqr.Specs.V1.Unchunked.SendCt.Serialize.NoHeaderReceived.IntoPb
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.IntoPb
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.NoHeaderReceived.FunctionalModels

/-!
# Spec theorem for `spqr::v1::chunked::send_ct::serialize::NoHeaderReceived::into_pb`

Converts a chunked `NoHeaderReceived` state from its in-memory Rust form
(`spqr::v1::chunked::send_ct::NoHeaderReceived`) into the protobuf form
(`spqr::proto::pq_ratchet::v1_state::chunked::NoHeaderReceived`) used for saving it to disk. The
chunked state has two fields, each converted separately and wrapped in `Some` since the
corresponding protobuf fields are optional: the unchunked part `uc` with the unchunked
`NoHeaderReceived::into_pb` and the decoder `receiving_hdr` with `PolyDecoder::into_pb`, whose
overflow hypothesis this spec inherits. The result is pinned to the pure functional model
`FunctionalModels.intoPb`, which in turn calls the functional models of the component conversions.
The reverse direction is `from_pb`.

**Source**: spqr/src/v1/chunked/send_ct/serialize.rs
-/

@[expose] public section

open Aeneas Aeneas.Std Result
namespace spqr.v1.chunked.send_ct.serialize.NoHeaderReceived

/-- **Spec theorem for `spqr::v1::chunked::send_ct::serialize::NoHeaderReceived::into_pb`**
• The call always succeeds (no panic) under the overflow hypothesis inherited from
  `PolyDecoder::into_pb` for `self.receiving_hdr`: `4 * len ≤ Usize.max` on the number `len` of
  points in every slot.
• The extracted function agrees with its associated high-level functional model
  `FunctionalModels.intoPb` (see def).
-/
@[step]
theorem into_pb_spec (self : v1.chunked.send_ct.NoHeaderReceived)
    (h_overflow : ∀ s ∈ self.receiving_hdr.pts.val, 4 * s.length ≤ Usize.max) :
    into_pb self ⦃ (result : proto.pq_ratchet.v1_state.chunked.NoHeaderReceived) =>
      result = FunctionalModels.intoPb self ⦄ := by
  exact WP.spec_bind (unchunked.send_ct.serialize.NoHeaderReceived.into_pb_spec self.uc)
    fun _ h => h.symm ▸ WP.spec_bind
      (encoding.polynomial.PolyDecoder.into_pb_spec self.receiving_hdr h_overflow)
      fun _ h => h.symm ▸ (WP.spec_ok _).mpr rfl

end spqr.v1.chunked.send_ct.serialize.NoHeaderReceived
