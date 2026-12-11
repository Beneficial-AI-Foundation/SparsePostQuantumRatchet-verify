/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs
public import Spqr.Specs.Encoding.Polynomial.PolyEncoder.Defs
import Spqr.Specs.V1.Chunked.SendEk.KeysUnsampled.SendHdrChunk
import Spqr.Specs.V1.Chunked.SendEk.KeysSampled.SendHdrChunk
import Spqr.Specs.V1.Chunked.SendEk.HeaderSent.SendEkChunk
import Spqr.Specs.V1.Chunked.SendEk.Ct1Received.SendEkChunk
import Spqr.Specs.V1.Chunked.SendCt.HeaderReceived.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.Ct1Sampled.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.EkReceivedCt1Sampled.SendCt1Chunk
import Spqr.Specs.V1.Chunked.SendCt.Ct2Sampled.SendCt2Chunk
import Spqr.Auxiliary.Aeneas.Result
import Spqr.Auxiliary.Aeneas.SpecRefl

/-!
# Spec theorem for `spqr::v1::chunked::states::States::send`

Produces the next outgoing message of the chunked V1 ratchet. `send` dispatches on the current
state: two arms sample and send a first chunk (`KeysUnsampled` generates the ML-KEM key pair,
`HeaderReceived` runs the first encapsulation step and returns the epoch secret), six send the next
chunk of their encoder, and three have no chunk to send. Every arm returns `Ok` with a `Send` value
(message with the epoch of the state, optional epoch secret, next state). The spec inherits the
hypotheses of the spec theorems of the called chunk-sending functions (`SendReady`, `h_fill`) and
pins the result to their return values (`SendPost`). `send_eq_ok_iff` shows that `SendPost`
describes the results of `send` exactly. The receiving direction is `recv`.

**Source**: spqr/src/v1/chunked/states.rs (lines 115:4-273:5)
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.v1.chunked.send_ek spqr.v1.chunked.send_ct
namespace spqr.v1.chunked.states.States

/-- **Readiness predicate for `spqr::v1::chunked::states::States::send`**
• Sufficient, together with `h_fill` of `send_spec`, for `send` not to panic.
• A row holds the other hypotheses of the spec theorem of the called chunk-sending function, if any.
-/
def SendReady : States → Prop
  | .KeysUnsampled st => st.uc.auth.mac_key.length ≤ U32.max
  | .KeysSampled st => st.sending_hdr.NextChunkReady
  | .HeaderSent st | .Ct1Received st => st.sending_ek.NextChunkReady
  | .HeaderReceived st => st.uc.hdr.length = 64 ∧ st.uc.auth.root_key.length + 32 ≤ Usize.max
  | .Ct1Sampled st | .EkReceivedCt1Sampled st => st.sending_ct1.NextChunkReady
  | .Ct2Sampled st => st.sending_ct2.NextChunkReady
  | _ => True

/-- **Postcondition of `spqr::v1::chunked::states::States::send`**
• Relates `self` and `rng` to the `Send` value `out` and the generator `rng'` that `send` returns.
• A row pins `out` to what the called chunk-sending function, if any, returns and states nothing
  else about it; for more, apply the spec theorem of that function, under its hypotheses, to the
  equation of the row (`WP.post_of_ok`).
-/
def SendPost {R : Type} (rngInst : rand_1.rng.Rng R) (cryptoInst : rand_core_1.CryptoRng R)
    (self : States) (rng : R) (out : Send) (rng' : R) : Prop :=
  match self with
  | .KeysUnsampled st => ∃ st' chunk,
      st.send_hdr_chunk rngInst cryptoInst rng = ok ((st', chunk), rng') ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Hdr chunk },
              key := none, state := .KeysSampled st' }
  | .KeysSampled st => ∃ st' chunk, st.send_hdr_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Hdr chunk },
              key := none, state := .KeysSampled st' }
  | .HeaderSent st => ∃ st' chunk, st.send_ek_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ek chunk },
              key := none, state := .HeaderSent st' }
  | .Ct1Received st => ∃ st' chunk, st.send_ek_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .EkCt1Ack chunk },
              key := none, state := .Ct1Received st' }
  | .EkSentCt1Received st => rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ct1Ack true }, key := none, state := self }
  | .NoHeaderReceived st | .Ct1Acknowledged st => rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .None }, key := none, state := self }
  | .HeaderReceived st => ∃ st' chunk epoch_secret,
      st.send_ct1_chunk rngInst cryptoInst rng = ok ((st', chunk, epoch_secret), rng') ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ct1 chunk },
              key := some epoch_secret, state := .Ct1Sampled st' }
  | .Ct1Sampled st => ∃ st' chunk, st.send_ct1_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ct1 chunk },
              key := none, state := .Ct1Sampled st' }
  | .EkReceivedCt1Sampled st => ∃ st' chunk, st.send_ct1_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ct1 chunk },
              key := none, state := .EkReceivedCt1Sampled st' }
  | .Ct2Sampled st => ∃ st' chunk, st.send_ct2_chunk = ok (st', chunk) ∧ rng' = rng ∧
      out = { msg := { epoch := st.uc.epoch, payload := .Ct2 chunk },
              key := none, state := .Ct2Sampled st' }

/-- **Results of `spqr::v1::chunked::states::States::send`**
• `send` returns `result` exactly if `result` is `(Ok out, rng')` with `out` and `rng'` as in
  `SendPost` (see def); in particular `send` never returns `Err`.
• From right to left, the lemma turns the postcondition of `send_spec` back into the equation that
  theorems about successful calls take as hypothesis, `send .. = ok (Ok out, rng')`.
-/
theorem send_eq_ok_iff {R : Type} {rngInst : rand_1.rng.Rng R}
    {cryptoInst : rand_core_1.CryptoRng R} {self : States} {rng : R}
    {result : core.result.Result Send Error × R} :
    send rngInst cryptoInst self rng = ok result ↔
      ∃ out rng', result = (.Ok out, rng') ∧ SendPost rngInst cryptoInst self rng out rng' := by
  cases self <;>
    simp only [SendPost, send, KeysUnsampled.epoch, KeysSampled.epoch, HeaderSent.epoch,
      Ct1Received.epoch, EkSentCt1Received.epoch, NoHeaderReceived.epoch, HeaderReceived.epoch,
      Ct1Sampled.epoch, EkReceivedCt1Sampled.epoch, Ct1Acknowledged.epoch, Ct2Sampled.epoch,
      bind_ok, bind_eq_ok, Prod.exists, uncurry_apply_pair, ok.injEq]
  -- the three arms without a chunk to send
  case EkSentCt1Received | NoHeaderReceived | Ct1Acknowledged =>
    constructor
    · rintro rfl
      exact ⟨_, _, rfl, rfl, rfl⟩
    · rintro ⟨_, _, rfl, rfl, rfl⟩
      rfl
  -- the two arms that sample
  case KeysUnsampled =>
    constructor
    · rintro ⟨st', chunk, rng', h_chunk, rfl⟩
      exact ⟨_, _, rfl, st', chunk, h_chunk, rfl⟩
    · rintro ⟨_, rng', rfl, st', chunk, h_chunk, rfl⟩
      exact ⟨st', chunk, rng', h_chunk, rfl⟩
  case HeaderReceived =>
    constructor
    · rintro ⟨st', chunk, epoch_secret, rng', h_chunk, rfl⟩
      exact ⟨_, _, rfl, st', chunk, epoch_secret, h_chunk, rfl⟩
    · rintro ⟨_, rng', rfl, st', chunk, epoch_secret, h_chunk, rfl⟩
      exact ⟨st', chunk, epoch_secret, rng', h_chunk, rfl⟩
  -- the six arms that send the next chunk
  all_goals
    constructor
    · rintro ⟨st', chunk, h_chunk, rfl⟩
      exact ⟨_, _, rfl, st', chunk, h_chunk, rfl, rfl⟩
    · rintro ⟨_, _, rfl, st', chunk, h_chunk, rfl, rfl⟩
      exact ⟨st', chunk, h_chunk, rfl⟩

/-- **Spec theorem for `spqr::v1::chunked::states::States::send`**
• The call always succeeds (no panic) if `fill_bytes` of the generator never panics (`h_fill`, used
  only by the two arms that sample) and the state is ready to send (`SendReady`, see def).
• The result is `(Ok out, rng')` with `out` and `rng'` as in `SendPost` (see def).
-/
@[step]
theorem send_spec {R : Type} (rngInst : rand_1.rng.Rng R) (cryptoInst : rand_core_1.CryptoRng R)
    (self : States) (rng : R)
    (h_fill : ∀ (r : R) (s : Slice U8),
      rngInst.rand_core_1RngCoreInst.fill_bytes r s ⦃ fun _ => True ⦄)
    (h_ready : SendReady self) :
    send rngInst cryptoInst self rng ⦃ (result : core.result.Result Send Error × R) =>
      ∃ out rng', result = (.Ok out, rng') ∧ SendPost rngInst cryptoInst self rng out rng' ⦄ := by
  -- `send` returns by the spec theorem of the called function; `send_eq_ok_iff` gives the result
  have h_ok {α : Type} (x : α) : ok x ⦃ _ => True ⦄ := (WP.spec_ok x).mpr trivial
  have h_returns : send rngInst cryptoInst self rng ⦃ _ => True ⦄ := by
    cases self with
    | KeysUnsampled st => exact WP.spec_bind_ok (WP.spec_bind (KeysUnsampled.send_hdr_chunk_spec
        rngInst cryptoInst st rng h_fill h_ready) fun _ _ => h_ok _)
    | KeysSampled st => exact WP.spec_bind_ok (WP.spec_bind
        (KeysSampled.send_hdr_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | HeaderSent st => exact WP.spec_bind_ok (WP.spec_bind
        (HeaderSent.send_ek_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | Ct1Received st => exact WP.spec_bind_ok (WP.spec_bind
        (Ct1Received.send_ek_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | HeaderReceived st => exact WP.spec_bind_ok (WP.spec_bind (HeaderReceived.send_ct1_chunk_spec
        rngInst cryptoInst st rng h_ready.1 h_fill h_ready.2) fun _ _ => h_ok _)
    | Ct1Sampled st => exact WP.spec_bind_ok (WP.spec_bind
        (Ct1Sampled.send_ct1_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | EkReceivedCt1Sampled st => exact WP.spec_bind_ok (WP.spec_bind
        (EkReceivedCt1Sampled.send_ct1_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | Ct2Sampled st => exact WP.spec_bind_ok (WP.spec_bind
        (Ct2Sampled.send_ct2_chunk_spec st h_ready.1 h_ready.2) fun _ _ => h_ok _)
    | _ => exact WP.spec_bind_ok (h_ok _)
  exact WP.spec_mono (WP.spec_refl h_returns) fun _ h => send_eq_ok_iff.1 h.2

end spqr.v1.chunked.states.States
