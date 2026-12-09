/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Liao Zhang, Hoang Le Truong
-/
module
public import SrcTranslated.Funs
public import SrcTranslated.FunsExternal
public import Spqr.Crypto.Fips203.Refinement.LibcruxKeygen
public import Spqr.Auxiliary.Aeneas.SpecImpExists
import all SrcTranslated.Funs
import all SrcTranslated.FunsExternal

/-! # Spec theorem for `incremental_mlkem768::generate`

`generate` is ML-KEM-768 key generation packaged for the SPQR ratchet: it samples a fresh
64-byte seed from a cryptographically secure RNG, derives a compressed ML-KEM-768 key pair via
libcrux, and returns the three serialized buffers `(hdr, ek, dk)` that the protocol transmits
and stores.

The extracted body in `SrcTranslated/Funs.lean` proceeds in four steps:
* allocate a 64-byte zero buffer and overwrite it via `RngCore::fill_bytes` — the fresh seed;
* `KeyPairCompressedBytes::from_seed seed` — libcrux's ML-KEM-768 keygen, returning one
  compressed key pair `k`;
* read the three projections `k.pk1 ()`, `k.pk2 ()`, `k.sk ()` — the 64-byte header, the
  1152-byte encapsulation key (the serialized `t̂` vector), and the 2400-byte decapsulation key;
* copy each into an owned `Vec` (`to_slice` then `to_vec`) and assemble `Keys { hdr, ek, dk }`.

Cryptographically the three buffers are *not* independent: ML-KEM's decapsulation key embeds the
public key.  In the serialized layout `dk` is the whole key pair, `ek` is the sub-range
`dk[enc .. 2·enc]`, and `hdr` is the sub-range `dk[2·enc .. 2·enc + 64]`, where
`enc = encapsulationKeyBytes = 1152`.  These containments — not just the lengths — are exactly
what the spec theorem proves.

**Source**: `src/incremental_mlkem768.rs`, lines 34:0-43:1 -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace spqr.incremental_mlkem768

open libcrux_ml_kem.mlkem768.incremental
open Spqr.Mlkem

/-- `generate` calls `fill_bytes` once, on 64 zero bytes, and may make choices only through this
call. If `p` holds of what `fill_bytes` returns, then there is a pair `(rng₁, b)` for which `p`
holds such that `generate` returns the generator state `rng₁` and the FIPS 203 key pair of
`seed = seedOfArray (Array.from_slice _ b)` (the bytes of `b` if it has 64 bytes, else zeros).
The two theorems below are instances: `p` is "the result is `(rng₁, b)`" in
`generate_fill_spec`, and `True` in `generate_spec`. -/
theorem generate_spec_of_fill {R : Type} (rngInst : rand_1.rng.Rng R)
    (cryptoInst : rand_core.CryptoRng R) (rng : R) (p : R × Slice Std.U8 → Prop)
    (hf :
      rngInst.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 64#usize 0#u8).to_slice ⦃ p ⦄) :
    generate rngInst cryptoInst rng ⦃ (result : Keys × R) =>
      ∃ (rng₁ : R) (b : Slice Std.U8), p (rng₁, b) ∧
        let seed := Fips203.Refinement.seedOfArray (Array.from_slice (Array.repeat 64#usize 0#u8) b)
        result.2 = rng₁ ∧
        result.1.dk.val  = Fips203.Refinement.keyPairList seed ∧
        result.1.ek.val  = Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes seed) ∧
        result.1.hdr.val = Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes seed) ∧
        result.1.ek.val  = result.1.dk.val.slice mlkem768Params.encapsulationKeyBytes
        (2 * mlkem768Params.encapsulationKeyBytes) ∧
        result.1.hdr.val = result.1.dk.val.slice (2 * mlkem768Params.encapsulationKeyBytes)
        (2 * mlkem768Params.encapsulationKeyBytes + headerBytes) ∧
        result.1.hdr.length = headerBytes ∧
        result.1.ek.length = mlkem768Params.encapsulationKeyBytes ∧
        result.1.dk.length = mlkem768Params.decapsulationKeyBytes ⦄ := by
  unfold generate
  simp only [lift, Array.to_slice_mut, Result.toChoice_ok, Choice.pure_bind]
  refine Choice.spec_bind hf fun ⟨rng₁, b⟩ hp => ?_
  simp only [Std.uncurry_apply_pair]
  step as ⟨k, k_post, k_post1⟩
  step as ⟨a, ha_len, a_post⟩
  step as ⟨v, v_post⟩
  step as ⟨a1, a1_post, a1_post1⟩
  step as ⟨v1, v1_post⟩
  step as ⟨a2, a2_post, a2_post1⟩
  step as ⟨v2, v2_post⟩
  refine ⟨rng₁, b, hp, rfl, ?_⟩
  have hv : v.val = a.val := by rw [alloc.vec.Vec.val, ← v_post, Array.val_to_slice]
  have hv1 : v1.val = a1.val := by rw [alloc.vec.Vec.val, ← v1_post, Array.val_to_slice]
  have hv2 : v2.val = a2.val := by rw [alloc.vec.Vec.val, ← v2_post, Array.val_to_slice]
  have henc : mlkem768Params.encapsulationKeyBytes = 1152 := by decide
  have hhdr : headerBytes = 64 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv2, a2_post1, k_post1]
  · rw [hv1, a1_post1, k_post1]
    simp only [henc, Nat.reduceMul]
    exact Fips203.Refinement.keyPairList_slice_pk2 _
  · rw [hv, a_post, k_post1]
    simp only [henc, hhdr, Nat.reduceMul, Nat.reduceAdd]
    exact Fips203.Refinement.keyPairList_slice_pk1 _
  · rw [hv1, hv2, a1_post1, a2_post1]
  · rw [hv, hv2, a_post, a2_post1]
  · rw [alloc.vec.Vec.length, hv]; exact ‹a.length = headerBytes›
  · rw [alloc.vec.Vec.length, hv1]; exact a1_post
  · rw [alloc.vec.Vec.length, hv2]; exact a2_post

/-- If `fill_bytes` on the 64 zero bytes returns `(rng₁, b)`, then `generate` returns the
generator state `rng₁` and the FIPS 203 key pair of `seed = seedOfArray (Array.from_slice _ b)`
(the bytes of `b` if it has 64 bytes, else zeros): `dk.val`, `ek.val` and `hdr.val` are
`keyPairList seed`, `toU8List (pk2Bytes seed)` and `toU8List (pk1Bytes seed)`; `ek` and `hdr`
are the sub-ranges `[enc, 2·enc)` and `[2·enc, 2·enc + 64)` of `dk`; and `dk`, `ek` and `hdr`
have `decapsulationKeyBytes`, `encapsulationKeyBytes` and `headerBytes` bytes.

The hypothesis asks that `fill_bytes` is the tree `pure (rng₁, b)`: it makes no choice. For a
generator which makes choices, use `generate_spec_of_fill`. -/
theorem generate_fill_spec {R : Type} (rngInst : rand_1.rng.Rng R)
    (cryptoInst : rand_core.CryptoRng R) (rng rng₁ : R) (b : Slice Std.U8)
    (hf : rngInst.rand_core_1RngCoreInst.fill_bytes rng (Array.repeat 64#usize 0#u8).to_slice =
      pure (rng₁, b)) :
    generate rngInst cryptoInst rng ⦃ (result : Keys × R) =>
        let seed := Fips203.Refinement.seedOfArray (Array.from_slice (Array.repeat 64#usize 0#u8) b)
        result.2 = rng₁ ∧
        result.1.dk.val  = Fips203.Refinement.keyPairList seed ∧
        result.1.ek.val  = Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes seed) ∧
        result.1.hdr.val = Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes seed) ∧
        result.1.ek.val  = result.1.dk.val.slice mlkem768Params.encapsulationKeyBytes
        (2 * mlkem768Params.encapsulationKeyBytes) ∧
        result.1.hdr.val = result.1.dk.val.slice (2 * mlkem768Params.encapsulationKeyBytes)
        (2 * mlkem768Params.encapsulationKeyBytes + headerBytes) ∧
        result.1.hdr.length = headerBytes ∧
        result.1.ek.length = mlkem768Params.encapsulationKeyBytes ∧
        result.1.dk.length = mlkem768Params.decapsulationKeyBytes ⦄ := by
  refine Choice.spec_mono (generate_spec_of_fill rngInst cryptoInst rng (· = (rng₁, b))
    (by rw [hf]; exact (Choice.spec_pure _).mpr rfl)) ?_
  rintro r ⟨rng₁', b', hp, h⟩
  cases hp
  exact h

/-- **Spec theorem for `incremental_mlkem768.generate`**:

Assuming `fill_bytes` is total (it terminates without panic whatever it chooses),
`generate` returns a `Keys` that is the
serialization of a single compressed ML-KEM key pair `kp` — not three independent buffers of
the right size.  All
three outputs come, byte-for-byte, from `kp`'s one serialized buffer `kp.value`
(`enc = encapsulationKeyBytes = 1152`):
* `dk`  = the whole buffer `kp.value`                 (length `2400`);
* `ek`  = the sub-range `kp.value[enc .. 2·enc]`    (length `1152`);
* `hdr` = the header sub-range `kp.value[2·enc .. 2·enc + 64]` (length `64`).

**FIPS 203 value semantics** (Phase 7.1 of `doc/plan.md`): beyond the layout facts, there is a
64-byte seed such that the three buffers are exactly the FIPS 203 (Algorithm 16) values of
`ML-KEM.KeyGen_internal(seed[0:32], seed[32:64])` (`generate_fill_spec` names the seed: the buffer
that `fill_bytes` returned, or zeros if it does not have 64 bytes):
* `dk.val`  = `keyPairList seed`, the serialised decapsulation key
  `ByteEncode₁₂(ŝ) ‖ ByteEncode₁₂(t̂) ‖ ρ ‖ H(ek) ‖ z`;
* `ek.val`  = `toU8List (pk2Bytes seed)`, `ByteEncode₁₂(t̂)`, the serialised NTT public vector;
* `hdr.val` = `toU8List (pk1Bytes seed)`, `ρ ‖ H(ek)`, the matrix seed and key hash.

The names are in `Fips203.Refinement`.

Remaining future work (not expressible at this layer): distributional faithfulness of the seed
(uniformity of `fill_bytes`) and game-based IND-CCA2 security. -/
theorem generate_spec {R : Type} (rngInst : rand_1.rng.Rng R)
    (cryptoInst : rand_core.CryptoRng R) (rng : R)
    (h_fill : ∀ (r : R) (s : Slice Std.U8),
      rngInst.rand_core_1RngCoreInst.fill_bytes r s ⦃ _ => True ⦄) :
    generate rngInst cryptoInst rng ⦃ (result : Keys × R) =>
        (∃ seed : Fin 64 → UInt8,
          result.1.dk.val  = Fips203.Refinement.keyPairList seed ∧
          result.1.ek.val  = Fips203.Refinement.toU8List (Fips203.Refinement.pk2Bytes seed) ∧
          result.1.hdr.val = Fips203.Refinement.toU8List (Fips203.Refinement.pk1Bytes seed)) ∧
        result.1.ek.val  = result.1.dk.val.slice mlkem768Params.encapsulationKeyBytes
        (2 * mlkem768Params.encapsulationKeyBytes) ∧
        result.1.hdr.val = result.1.dk.val.slice (2 * mlkem768Params.encapsulationKeyBytes)
        (2 * mlkem768Params.encapsulationKeyBytes + headerBytes) ∧
        result.1.hdr.length = headerBytes ∧
        result.1.ek.length = mlkem768Params.encapsulationKeyBytes ∧
        result.1.dk.length = mlkem768Params.decapsulationKeyBytes ⦄ := by
  refine Choice.spec_mono
    (generate_spec_of_fill rngInst cryptoInst rng (fun _ => True) (h_fill _ _)) ?_
  rintro r ⟨_, _, -, -, hdk, hek, hhdr, h1, h2, h3, h4, h5⟩
  exact ⟨⟨_, hdk, hek, hhdr⟩, h1, h2, h3, h4, h5⟩

end spqr.incremental_mlkem768
