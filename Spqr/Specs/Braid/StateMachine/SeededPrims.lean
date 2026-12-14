/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module

public import Spqr.Specs.Braid.StateMachine.Refinement
public import Spqr.Specs.Braid.StateMachine.ConstRng
public import Spqr.Specs.IncrementalMlkem768.Generate
public import Spqr.Specs.IncrementalMlkem768.Encaps1
import all SrcTranslated.Funs
import all SrcTranslated.FunsExternal

/-! # A primitive instance with `KeyGen` and `Encaps1` on the bytes that `fill_bytes` returned

`CodeAgrees P` says that every output of the code's `generate` and `encaps1` is an output of
`KeyGen` and `Encaps1` for some randomness. `SeededAgrees P` fixes the randomness: for a
successful `generate` or `encaps1` whose one `fill_bytes` call returned 64 or 32 bytes, it is
that buffer. On a buffer of another length, `Array.from_slice` falls back to the zero array,
and the code reads a seed or message of zeros. `seededPrims` is an instance whose `KeyGen r` is
libcrux `from_seed` on `bytesOf 64 r` and whose `Encaps1 hdr r` is libcrux `encapsulate1` on
`hdr` and `bytesOf 32 r`, through the FIPS 203 models; `bytesOf n r` is `r` cut or zero-padded
to `n` bytes. `seededAgrees` proves `SeededAgrees seededPrims`.

`encapsulate1` rejects a header of fewer than 64 bytes, and `encaps1` panics on the rejection.
`fipsEncaps1` gives three empty strings there; `encaps1_ok_hdr` shows that a successful
`encaps1` never reaches that case.

**Source**: ML-KEM Braid Rev. 1, §1.2; spqr/src/incremental_mlkem768.rs:32-66 -/

@[expose] public section

open Aeneas Aeneas.Std Result spqr

namespace spqr.v1.chunked.states

open BraidModel

/-- The `n` bytes read from `r`: byte `i` is `r[i]`, or 0 past the end of `r`. -/
def bytesOf (n : ℕ) (r : Bytes) : Fin n → UInt8 := fun i => (r.getD i.val 0#u8).toUInt8

/-- `KeyGen(randomness)` of §1.2 as libcrux `from_seed` on the seed `bytesOf 64 r`, through the
FIPS 203 model: `(dk, ek_header, ek_vector)` = (`sk`, `pk1`, `pk2`). -/
noncomputable def fipsKeyGen (r : Bytes) : Bytes × Bytes × Bytes :=
  (Fips203.Refinement.keyPairList (bytesOf 64 r),
    Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes (bytesOf 64 r)),
    Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes (bytesOf 64 r)))

/-- `Encaps1(ek_header, randomness)` of §1.2 as libcrux `encapsulate1` on the message
`bytesOf 32 r`, through the FIPS 203 model: `(encaps_secret, ct1, shared_secret)`. A header of
fewer than 64 bytes gives three empty strings. -/
noncomputable def fipsEncaps1 (hdr r : Bytes) : Bytes × Bytes × Bytes :=
  if h : 64 ≤ hdr.length then
    (Fips203.Refinement.toU8List (Fips203.Refinement.stateOut hdr h (bytesOf 32 r)),
      Fips203.Refinement.ct1List hdr h (bytesOf 32 r),
      Fips203.Refinement.toU8List (Fips203.Refinement.ssOut hdr h (bytesOf 32 r)))
  else ([], [], [])

/-- `CodeAgrees P`, and for a generator of any type: if `generate` can return some keys and
its `fill_bytes` call on 64 zero bytes returns a 64-byte buffer, then `KeyGen` of `P` on that
buffer gives the keys of `generate`; if `encaps1` can return some output on `hdr` and its
`fill_bytes` call on 32 zero bytes returns a 32-byte buffer, then `Encaps1` of `P` on `hdr` and
that buffer gives the output of `encaps1`.

A generator may make choices, so `generate` and `encaps1` may have several possible outcomes
(`Choice.Outcome`). The hypothesis on `fill_bytes` is an equation: this call makes no choice
and returns that buffer. -/
structure SeededAgrees (P : CodePrims) : Prop extends CodeAgrees P where
  keyGen_seed : ∀ {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R)
    (rng rng₁ rng' : R) (buf : Slice Std.U8) (k : incremental_mlkem768.Keys),
    i₁.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 64#usize 0#u8).to_slice =
      pure (rng₁, buf) →
    buf.length = 64 →
    incremental_mlkem768.generate i₁ i₂ rng ⇓ (k, rng') →
    P.keyGen buf.val = (k.dk.val, k.hdr.val, k.ek.val)
  encaps1_seed : ∀ {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R)
    (rng rng₁ rng' : R) (buf : Slice Std.U8) (hdr ct1 es ss : alloc.vec.Vec Std.U8),
    i₁.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 32#usize 0#u8).to_slice =
      pure (rng₁, buf) →
    buf.length = 32 →
    incremental_mlkem768.encaps1 i₁ i₂ hdr rng ⇓ ((ct1, es, ss), rng') →
    P.encaps1 hdr.val buf.val = (es.val, ct1.val, ss.val)

/-- The seeded instance: `KeyGen` is `fipsKeyGen`, `Encaps1` is `fipsEncaps1`, and every other
primitive is that of a fixed instance that agrees with the code (`codeAgrees_exists`). -/
noncomputable def seededPrims : CodePrims :=
  { Classical.choose codeAgrees_exists with keyGen := fipsKeyGen, encaps1 := fipsEncaps1 }

/-! ## Reading the seed and the message back -/

/-- Reading an `n`-byte array through its list gives its bytes. -/
theorem bytesOf_val {n : Std.Usize} (a : Array Std.U8 n) :
    bytesOf n.val a.val =
      fun i => (a.val[i.val]'(by rw [Array.length_eq]; exact i.isLt)).toUInt8 := by
  funext i
  have hi : i.val < a.val.length := by rw [Array.length_eq]; exact i.isLt
  simp only [bytesOf, List.getD_eq_getElem _ _ hi]

/-- Reading a 64-byte array through its list is `seedOfArray`. -/
theorem bytesOf_seedOfArray (a : Array Std.U8 64#usize) :
    bytesOf 64 a.val = Fips203.Refinement.seedOfArray a :=
  bytesOf_val a

/-- Reading a 32-byte array through its list is `msgOfArray`. -/
theorem bytesOf_msgOfArray (a : Array Std.U8 32#usize) :
    bytesOf 32 a.val = Fips203.Refinement.msgOfArray a :=
  bytesOf_val a

/-! ## Successful calls -/

/-- If `generate` can return `(k, rng')`, then its `fill_bytes` call on the 64 zero bytes can
return `rng'` and a buffer `b`, and `k` is the FIPS 203 key pair of the seed `Array.from_slice`
read from `b` (zeros if it does not have 64 bytes). -/
theorem generate_ok_fill {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R)
    (rng rng' : R) (k : incremental_mlkem768.Keys)
    (h : incremental_mlkem768.generate i₁ i₂ rng ⇓ (k, rng')) :
    ∃ b : Slice Std.U8,
      
        i₁.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 64#usize 0#u8).to_slice ⇓
        (rng', b) ∧
      fipsKeyGen (Array.from_slice (Array.repeat 64#usize 0#u8) b).val =
        (k.dk.val, k.hdr.val, k.ek.val) := by
  simp only [incremental_mlkem768.generate, lift, Array.to_slice_mut, Result.toChoice_ok,
    Choice.pure_bind, Choice.outcome_bind, Choice.uncurry_eq] at h
  obtain ⟨⟨r1, b⟩, hf, hrest⟩ := h
  -- The rest of `generate` is `generate` with the generator which returns `(r1, b)`
  have h' : incremental_mlkem768.generate (retRng r1 b) i₂ rng ⇓ (k, rng') := by
    simp only [incremental_mlkem768.generate, lift, Array.to_slice_mut, Result.toChoice_ok,
      Choice.pure_bind, retRng, retCore, Choice.outcome_bind, Choice.uncurry_eq]
    exact hrest
  obtain ⟨hr, hdk, hek, hhdr, -⟩ :=
    Choice.spec_outcome (incremental_mlkem768.generate_fill_spec (retRng r1 b) i₂ rng r1 b rfl) h'
  simp only at hr
  subst hr
  refine ⟨b, hf, ?_⟩
  simp only [fipsKeyGen, bytesOf_seedOfArray, hdk, hhdr, hek]

/-- If `encaps1` can return on `hdr`, then `hdr` has at least 64 bytes. -/
theorem encaps1_ok_hdr {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R)
    (hdr : alloc.vec.Vec Std.U8) (rng rng' : R) (ct1 es ss : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.encaps1 i₁ i₂ hdr rng ⇓ ((ct1, es, ss), rng')) :
    64 ≤ hdr.val.length := by
  simp only [incremental_mlkem768.encaps1, lift, Array.to_slice_mut, Result.toChoice_ok,
    Choice.pure_bind, alloc.vec.Vec.deref_mut, Choice.outcome_bind, Choice.uncurry_eq,
      Choice.outcome_toChoice] at h
  obtain ⟨⟨r1, s1⟩, -, _, -, _, -, _, -, _, -, s2, hs2, ⟨c1, s5, s6⟩, he, c, hc, -⟩ := h
  simp only [alloc.vec.Vec.as_slice, Result.ok.injEq] at hs2
  subst hs2
  by_contra hlt
  rw [Fips203.Refinement.encapsulate1_short_header _ _ _ _ (by
    simp only [Slice.length, Slice.from_val]; omega)] at he
  simp only [Result.ok.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  simp only [core.result.Result.expect] at hc
  exact fail_not_ok hc

/-- If `encaps1` can return `((ct1, es, ss), rng')` on `hdr`, then its `fill_bytes` call on the
32 zero bytes can return `rng'` and a buffer `b`, and the output is the FIPS 203 round 1 values
of the message `Array.from_slice` read from `b` (zeros if it does not have 32 bytes). -/
theorem encaps1_ok_fill {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R)
    (hdr : alloc.vec.Vec Std.U8) (rng rng' : R) (ct1 es ss : alloc.vec.Vec Std.U8)
    (h : incremental_mlkem768.encaps1 i₁ i₂ hdr rng ⇓ ((ct1, es, ss), rng')) :
    ∃ b : Slice Std.U8,
      
        i₁.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 32#usize 0#u8).to_slice ⇓
        (rng', b) ∧
      fipsEncaps1 hdr.val (Array.from_slice (Array.repeat 32#usize 0#u8) b).val =
        (es.val, ct1.val, ss.val) := by
  have h64 := encaps1_ok_hdr i₁ i₂ hdr rng rng' ct1 es ss h
  simp only [incremental_mlkem768.encaps1, lift, Array.to_slice_mut, Result.toChoice_ok,
    Choice.pure_bind, Choice.outcome_bind, Choice.uncurry_eq] at h
  obtain ⟨⟨r1, b⟩, hf, hrest⟩ := h
  -- The rest of `encaps1` is `encaps1` with the generator which returns `(r1, b)`
  have h' : incremental_mlkem768.encaps1 (retRng r1 b) i₂ hdr rng ⇓
      ((ct1, es, ss), rng') := by
    simp only [incremental_mlkem768.encaps1, lift, Array.to_slice_mut, Result.toChoice_ok,
      Choice.pure_bind, retRng, retCore, Choice.outcome_bind, Choice.uncurry_eq]
    exact hrest
  obtain ⟨hr, hct1, hes, hss, -⟩ := Choice.spec_outcome
    (incremental_mlkem768.encaps1_fill_spec (retRng r1 b) i₂ hdr rng r1 b rfl h64) h'
  simp only at hr
  subst hr
  refine ⟨b, hf, ?_⟩
  simp only at hct1 hes hss
  rw [fipsEncaps1, dite_eq_left h64, bytesOf_msgOfArray, hct1, hes, hss]

/-! ## The seeded instance agrees with the code -/

/-- Replacing `KeyGen` and `Encaps1` of an instance that agrees with the code by functions that
reach every output of `generate` and `encaps1` gives an instance that agrees with the code. -/
theorem codeAgrees_with (P : CodePrims) (hP : CodeAgrees P) (kg : Bytes → Bytes × Bytes × Bytes)
    (e1 : Bytes → Bytes → Bytes × Bytes × Bytes)
    (hkg : ∀ {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R) (rng rng' : R)
      (k : incremental_mlkem768.Keys),
      incremental_mlkem768.generate i₁ i₂ rng ⇓ (k, rng') →
      ∃ r, kg r = (k.dk.val, k.hdr.val, k.ek.val))
    (he1 : ∀ {R : Type} (i₁ : rand_1.rng.Rng R) (i₂ : rand_core.CryptoRng R) (rng rng' : R)
      (hdr ct1 es ss : alloc.vec.Vec Std.U8),
      incremental_mlkem768.encaps1 i₁ i₂ hdr rng ⇓ ((ct1, es, ss), rng') →
      ∃ r, e1 hdr.val r = (es.val, ct1.val, ss.val)) :
    CodeAgrees { P with keyGen := kg, encaps1 := e1 } :=
  { hP with keyGen := hkg, encaps1 := he1 }

/-- The seeded instance agrees with the code, with `KeyGen` and `Encaps1` on the bytes that
`fill_bytes` returned when that buffer has 64 or 32 bytes. -/
theorem seededAgrees : SeededAgrees seededPrims := by
  refine ⟨codeAgrees_with _ (Classical.choose_spec codeAgrees_exists) _ _ ?_ ?_, ?_, ?_⟩
  · intro R i₁ i₂ rng rng' k h
    obtain ⟨b, -, hk⟩ := generate_ok_fill i₁ i₂ rng rng' k h
    exact ⟨_, hk⟩
  · intro R i₁ i₂ rng rng' hdr ct1 es ss h
    obtain ⟨b, -, he⟩ := encaps1_ok_fill i₁ i₂ hdr rng rng' ct1 es ss h
    exact ⟨_, he⟩
  · intro R i₁ i₂ rng rng₁ rng' buf k hf hlen h
    obtain ⟨b, hf', hk⟩ := generate_ok_fill i₁ i₂ rng rng' k h
    rw [hf, Choice.outcome_pure, Prod.mk.injEq] at hf'
    obtain ⟨-, rfl⟩ := hf'
    rw [Array.from_slice_val _ _ hlen] at hk
    exact hk
  · intro R i₁ i₂ rng rng₁ rng' buf hdr ct1 es ss hf hlen h
    obtain ⟨b, hf', he⟩ := encaps1_ok_fill i₁ i₂ hdr rng rng' ct1 es ss h
    rw [hf, Choice.outcome_pure, Prod.mk.injEq] at hf'
    obtain ⟨-, rfl⟩ := hf'
    rw [Array.from_slice_val _ _ hlen] at he
    exact he

end spqr.v1.chunked.states
