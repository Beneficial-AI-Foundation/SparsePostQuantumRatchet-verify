/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Zhang-Liao
-/
module

public import Spqr.Specs.Lib.EmptyState
public import Spqr.Specs.Lib.InitialState
public import Spqr.Specs.Lib.CurrentVersion
public import Spqr.Specs.Lib.Send
public import Spqr.Specs.Lib.Recv

/-!
# Public API correctness claims

These statements cover the top-level ratchet operations in `src/lib.rs`, as modeled by
Aeneas. The hypotheses below are part of each claim. Comparator checks the statements
against the proofs exposed by `PublicApiProofs.lean`.
-/

public section

open Aeneas Aeneas.Std Result

namespace Spqr.PublicApi

open spqr

/-- The disabled ratchet has an empty serialized state. -/
theorem empty_state_spec :
    empty_state ⦃ (result : alloc.vec.Vec U8) =>
      result.val = [] ⦄ := by
  sorry

/-- Initializing in V0 returns the empty state. -/
theorem initial_state_spec_v0 (params : Params)
    (h_version : params.version = proto.pq_ratchet.Version.V0) :
    initial_state params ⦃ (result : core.result.Result (alloc.vec.Vec U8) spqr.Error) =>
      ∃ v : alloc.vec.Vec U8, result = .Ok v ∧ v.val = [] ⦄ := by
  sorry

/--
Initializing in V1 produces a well-formed serialized state under the stated encoding premise.
-/
theorem initial_state_spec_v1 (params : Params)
    (h_version : params.version = proto.pq_ratchet.Version.V1)
    (h_len : params.auth_key.length + 32 ≤ Usize.max)
    (h_encode : ∀ vn inner, VersionNegotiationMatchesParams vn params →
      init_inner .V1 params.direction params.auth_key = ok inner →
      EncodeReturns { version_negotiation := some vn, chain := none, inner := inner }) :
    initial_state params ⦃ (result : core.result.Result (alloc.vec.Vec U8) spqr.Error) =>
      ∃ v : alloc.vec.Vec U8, result = .Ok v ∧
        ∃ st : proto.pq_ratchet.PqRatchetState, decodesTo v st ∧
          IsWellFormedV1InitialState st params ⦄ := by
  sorry

/-- Read the negotiated version or report a state decoding error. -/
theorem current_version_spec (state : alloc.vec.Vec U8) :
    current_version state ⦃ (result : core.result.Result CurrentVersion spqr.Error) =>
      (state.val = [] →
        result = core.result.Result.Ok
          (CurrentVersion.NegotiationComplete proto.pq_ratchet.Version.V0)) ∧
      (state.val ≠ [] →
        (result = core.result.Result.Err spqr.Error.StateDecode) ∨
        (∃ st : proto.pq_ratchet.PqRatchetState,
          decodesTo state st ∧ negotiationOutcome st result)) ⦄ := by
  sorry

/-- Send a message and update the state, subject to the RNG and state preconditions. -/
theorem send_spec {R : Type} (rngInst : rand_1.rng.Rng R)
    (cryptoInst : rand_core_1.CryptoRng R) (state : alloc.vec.Vec U8) (rng : R)
    (h_fill : ∀ (r : R) (s : Slice U8),
      rngInst.rand_core_1RngCoreInst.fill_bytes r s ⦃ fun _ => True ⦄)
    (h_assumptions : SendAssumptions rngInst cryptoInst state rng) :
    send rngInst cryptoInst state rng ⦃
      (result : core.result.Result spqr.Send spqr.Error × R) =>
        SendPost rngInst cryptoInst state rng result ⦄ := by
  sorry

/-- Receive a message, subject to the decoding and branch preconditions in `recvInputsOk`. -/
theorem recv_spec (state msg : alloc.vec.Vec U8) (hin : recvInputsOk state msg) :
    recv state msg ⦃ (result : core.result.Result spqr.Recv spqr.Error) =>
      recvPost state msg result ⦄ := by
  sorry

end Spqr.PublicApi
