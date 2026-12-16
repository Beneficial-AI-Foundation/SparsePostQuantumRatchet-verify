/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module

public import Spqr.Specs.Braid.StateMachine.ShapeInvariant
public import Spqr.Specs.V1.Chunked.States.Serialize.States.IntoPb
public import Spqr.Specs.V1.Chunked.States.Serialize.States.FromPb

/-! # Reachable chunked states survive the protobuf round trip

To save a chunked state, the public API converts it to a `V1State` message with
`States::into_pb`. To restore it, the API converts the message back with `States::from_pb`.
The round trip `States.FunctionalModels.roundtrip_fromPb_intoPb` holds for states that satisfy
`WellFormed`, and `into_pb_spec` has three overflow premises on the encoder and the decoder of
the state. This file shows that the shape invariant `ShapeInv` gives all of
them, so every reachable state survives the round trip.

`ShapeInv.wellFormed` gives `WellFormed`. `ShapeInv.into_pb_from_pb` states that `into_pb`
succeeds and that `from_pb` returns the state. `run_from_init_into_pb_from_pb` states the same
for every state at the end of a run from `init_a k` or `init_b k`, if `k.length + 32 ≤ Usize.max`.

The prost encoding of the whole `PqRatchetState` and its reload by `decode_state` are not
covered. The reload needs the saved bytes to be non-empty, and the prost axioms do not give
that.

**Source**: spqr/src/v1/chunked/states/serialize.rs:10-90, spqr/src/v1/chunked/states.rs:58-533 -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace spqr.v1.chunked.states

/-- Assume that `s` satisfies `ShapeInv`. Then the encoder of `s`, if `s` has one, satisfies
`EncoderInv n` for `n` one of 3, 5, 30 and 36. -/
theorem ShapeInv.encoder {s : States} (h : ShapeInv s) {e : encoding.polynomial.PolyEncoder}
    (he : serialize.States.encoder? s = some e) :
    ∃ n, (n = 3 ∨ n = 5 ∨ n = 30 ∨ n = 36) ∧ EncoderInv n e := by
  cases s <;> simp only [serialize.States.encoder?, reduceCtorEq, Option.some.injEq] at he <;>
    subst he <;> simp only [ShapeInv] at h
  · exact ⟨3, by decide, h.2.2.2⟩
  · exact ⟨36, by decide, h.2.2.1⟩
  · exact ⟨36, by decide, h.2.2.2⟩
  · exact ⟨30, by decide, h.2.2.2.2.1⟩
  · exact ⟨30, by decide, h.2.2.2.2⟩
  · exact ⟨5, by decide, h.2⟩

/-- Assume that `s` satisfies `ShapeInv`. Then the decoder of `s`, if `s` has one, satisfies
`DecoderInv m` for some `m ≤ 576`. -/
theorem ShapeInv.decoder {s : States} (h : ShapeInv s) {d : encoding.polynomial.PolyDecoder}
    (hd : serialize.States.decoder? s = some d) : ∃ m ≤ 576, DecoderInv m d := by
  cases s <;> simp only [serialize.States.decoder?, reduceCtorEq, Option.some.injEq] at hd <;>
    subst hd <;> simp only [ShapeInv] at h
  · exact ⟨480, by decide, h.2.2.2⟩
  · exact ⟨80, by decide, h.2.2.2⟩
  · exact ⟨48, by decide, h.2⟩
  · exact ⟨576, le_refl _, h.2.2⟩
  · exact ⟨576, le_refl _, h.2.2.2.2.2⟩
  · exact ⟨576, le_refl _, h.2.2.2.2⟩

/-- Assume that `s` satisfies `ShapeInv`. Then `s` satisfies `WellFormed`, the premise of the
round trip `States.FunctionalModels.roundtrip_fromPb_intoPb`. -/
theorem ShapeInv.wellFormed {s : States} (h : ShapeInv s) :
    serialize.States.FunctionalModels.WellFormed s := by
  have enc := fun n hn e (he : EncoderInv n e) => (EncoderInv.ready hn he).2.2
  have dec := fun m (hm : m ≤ 576) d (hd : DecoderInv m d) => (DecoderInv.ready hm hd).2.2.2.2
  cases s <;> simp only [ShapeInv] at h <;>
    dsimp only [serialize.States.FunctionalModels.WellFormed]
  · obtain ⟨-, hdk, hek, he⟩ := h; exact ⟨⟨hek, hdk⟩, enc 3 (by decide) _ he⟩
  · obtain ⟨-, hdk, he, hd⟩ := h
    exact ⟨hdk, enc 36 (by decide) _ he, dec 480 (by decide) _ hd, hd.1⟩
  · obtain ⟨-, hdk, hct, he⟩ := h; exact ⟨⟨hdk, hct⟩, enc 36 (by decide) _ he⟩
  · obtain ⟨-, hdk, hct, hd⟩ := h; exact ⟨⟨hdk, hct⟩, dec 80 (by decide) _ hd, hd.1⟩
  · obtain ⟨-, hd⟩ := h; exact ⟨dec 48 (by decide) _ hd, hd.1⟩
  · obtain ⟨-, hhdr, hd⟩ := h; exact ⟨hhdr, dec 576 le_rfl _ hd, hd.1⟩
  · obtain ⟨-, hhdr, hes, hct, he, hd⟩ := h
    exact ⟨⟨hhdr, hes, hct⟩, enc 30 (by decide) _ he, dec 576 le_rfl _ hd, hd.1⟩
  · obtain ⟨-, hes, hek, hct, he⟩ := h; exact ⟨⟨hes, hek, hct⟩, enc 30 (by decide) _ he⟩
  · obtain ⟨-, hhdr, hes, hct, hd⟩ := h; exact ⟨⟨hhdr, hes, hct⟩, dec 576 le_rfl _ hd, hd.1⟩
  · exact enc 5 (by decide) _ h.2

/-- Assume that `s` satisfies `ShapeInv`. Then `States::into_pb` succeeds on `s`, and
`States::from_pb` on its output returns `Ok s`. -/
theorem ShapeInv.into_pb_from_pb {s : States} (h : ShapeInv s) :
    ∃ pb, serialize.States.into_pb s = ok pb ∧ serialize.States.from_pb pb = ok (.Ok s) := by
  have hwf : ∀ enc, serialize.States.encoder? s = some enc →
      encoding.polynomial.PolyEncoder.FunctionalModels.WellFormed enc := fun _ he =>
    have ⟨_, hn, hinv⟩ := h.encoder he; (EncoderInv.ready hn hinv).2.2
  have hpoints : ∀ enc, serialize.States.encoder? s = some enc →
      ∀ points, enc.s = .Points points →
      ∀ j < points.length, 2 * points[j]!.value.length ≤ Usize.max := by
    intro enc he points hp j hj
    have := hwf enc he
    simp only [encoding.polynomial.PolyEncoder.FunctionalModels.WellFormed, hp] at this
    exact this _ (by rw [Array.getElem!_Nat_eq, getElem!_pos _ j hj]; exact List.getElem_mem hj)
  have hpolys : ∀ enc, serialize.States.encoder? s = some enc → ∀ polys, enc.s = .Polys polys →
      ∀ j < polys.length, 2 * polys[j]!.degree ≤ Usize.max := by
    intro enc he polys hp j hj
    have := hwf enc he
    simp only [encoding.polynomial.PolyEncoder.FunctionalModels.WellFormed, hp] at this
    exact (this _ (by rw [Array.getElem!_Nat_eq, getElem!_pos _ j hj]; exact List.getElem_mem hj)).2
  have hdec : ∀ dec, serialize.States.decoder? s = some dec →
      ∀ sl ∈ dec.pts.val, 4 * sl.length ≤ Usize.max := by
    intro dec hd
    obtain ⟨m, hm, hinv⟩ := h.decoder hd
    exact (DecoderInv.ready hm hinv).2.2.2.1
  obtain ⟨pb, hpb, rfl⟩ :=
    WP.spec_imp_exists (serialize.States.into_pb_spec s hpoints hpolys hdec)
  obtain ⟨r, hr, rfl⟩ := WP.spec_imp_exists (serialize.States.from_pb_spec _)
  rw [serialize.States.FunctionalModels.roundtrip_fromPb_intoPb s h.wellFormed] at hr
  exact ⟨_, hpb, hr⟩

/-- Assume `k.length + 32 ≤ Usize.max`, `States::init_a k` or `States::init_b k` returns `s₀`,
and a run of successful `send` and `recv` calls, with any RNG and any message, leads from `s₀`
to `s`. Then `States::into_pb` succeeds on `s`, and `States::from_pb` on its output returns
`Ok s`. -/
@[correctness_spec, braid_spec "§2.5"]
theorem run_from_init_into_pb_from_pb (k : Slice Std.U8) (hk : k.length + 32 ≤ Usize.max)
    {s₀ s : States} {ks : List EpochSecret}
    (h_init : States.init_a k = ok s₀ ∨ States.init_b k = ok s₀) (h_run : Run s₀ s ks) :
    ∃ pb, serialize.States.into_pb s = ok pb ∧ serialize.States.from_pb pb = ok (.Ok s) := by
  obtain ⟨⟨sa, ha, hra⟩, ⟨sb, hb, hrb⟩⟩ := reachable_shapeInv k hk
  rcases h_init with hi | hi
  · rw [ha, ok.injEq] at hi; subst hi; exact (hra s ks h_run).into_pb_from_pb
  · rw [hb, ok.injEq] at hi; subst hi; exact (hrb s ks h_run).into_pb_from_pb

end spqr.v1.chunked.states
