/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module
public import Spqr.Specs.IncrementalMlkem768.Generate
public import Spqr.Specs.IncrementalMlkem768.Encaps1
public import Spqr.Specs.IncrementalMlkem768.Encaps2
public import Spqr.Specs.IncrementalMlkem768.Decaps
public meta import Spqr.Auxiliary.SpecTags
/-! # KEM round trip through `incremental_mlkem768`

`src/incremental_mlkem768.rs` (lines 34-171) implements the incremental KEM of ML-KEM Braid §1.2
with `generate`, `encaps1`, `encaps2` and `decaps`. The property: let `encaps1`
run on the header of one `generate` call, and `encaps2` on its encapsulation key and the state
of `encaps1`. If the K-PKE noise bound holds at the seed and the message, then `decaps` on the
decapsulation key and the two ciphertext halves returns the secret of `encaps1`.

It relates both parties: one runs `generate` and `decaps`, the other `encaps1` and `encaps2`, each
with its own generator. It assumes that `fill_bytes`, `generate`, `encaps1` and `encaps2` succeed,
and shows that `decaps` does. The libcrux ML-KEM functions are the FIPS 203 models of
`SrcTranslated/FunsExternal.lean`, so the result is about those models, not about libcrux. The
probability of the noise bound is not bounded here. The proof composes the spec
theorems of the four functions with `Fips203.Refinement.ssBytes_roundTrip`. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace spqr.incremental_mlkem768

open Fips203 Fips203.Refinement

/-- Assume:

* `fill_bytes` returns `bA` to `generate` and `bB` to `encaps1`;
* `generate` returns `keys`, `encaps1` on `keys.hdr` returns `(ct1, es, ss)`, and `encaps2` on
  `keys.ek` and `es` returns `ct2`;
* the K-PKE noise bound holds at `seed` and `m`, which are `bA` and `bB` read as 64-byte and
  32-byte arrays (zeros if the length differs).

Then `decaps keys.dk ct1 ct2` returns `ss`. -/
@[correctness_spec, braid_spec "§1.2"]
theorem decaps_encaps_roundTrip {R R' : Type}
    (rngInstA : rand_1.rng.Rng R) (cryptoInstA : rand_core_1.CryptoRng R)
    (rngInstB : rand_1.rng.Rng R') (cryptoInstB : rand_core_1.CryptoRng R')
    (rngA rngA₁ rngA₂ : R) (bA : Slice Std.U8) (rngB rngB₁ rngB₂ : R') (bB : Slice Std.U8)
    (hfA : rngInstA.rand_core_1RngCoreInst.fill_bytes rngA
      (Array.repeat 64#usize 0#u8).to_slice = ok (rngA₁, bA))
    (hfB : rngInstB.rand_core_1RngCoreInst.fill_bytes rngB
      (Array.repeat 32#usize 0#u8).to_slice = ok (rngB₁, bB))
    (keys : Keys) (h_gen : generate rngInstA cryptoInstA rngA = ok (keys, rngA₂))
    (ct1 es ss : alloc.vec.Vec Std.U8)
    (h_enc1 : encaps1 rngInstB cryptoInstB keys.hdr rngB = ok ((ct1, es, ss), rngB₂))
    (ct2 : alloc.vec.Vec Std.U8) (h_enc2 : encaps2 keys.ek es = ok ct2)
    (h_noise :
      let seed := seedOfArray (Array.from_slice (Array.repeat 64#usize 0#u8) bA)
      let m := msgOfArray (Array.from_slice (Array.repeat 32#usize 0#u8) bB)
      ∀ idx : Fin n,
        absZq (honestW stdPrimitives (seedD seed) m
          (honestR stdPrimitives (seedD seed) m mlkem768) mlkem768 idx - decompressMsg m idx)
          < q / 4) :
    decaps keys.dk ct1 ct2 = ok ss := by
  -- The seed and the message that the FIPS 203 models receive.
  let seed := seedOfArray (Array.from_slice (Array.repeat 64#usize 0#u8) bA)
  let m := msgOfArray (Array.from_slice (Array.repeat 32#usize 0#u8) bB)
  -- `generate`: the three buffers are the FIPS 203 key pair of `seed`.
  obtain ⟨-, h_dk, h_ek, h_hdr, -, -, h_hdr_len, h_ek_len, h_dk_len⟩ :=
    WP.post_of_ok (generate_fill_spec rngInstA cryptoInstA rngA rngA₁ bA hfA) h_gen
  have h_hdr64 : 64 ≤ keys.hdr.val.length := Nat.le_of_eq h_hdr_len.symm
  -- `encaps1`: `ct1`, `es` and `ss` are round 1 of Algorithm 17 on that header and `m`.
  obtain ⟨-, h_ct1, h_es, h_ss, h_ct1_len, h_es_len, -⟩ :=
    WP.post_of_ok (encaps1_fill_spec rngInstB cryptoInstB keys.hdr rngB rngB₁ bB hfB h_hdr64) h_enc1
  have h_pk1 : 64 ≤ (toU8List (pk1Bytes seed)).length :=
    Nat.le_of_eq (toU8List_length (pk1Bytes seed)).symm
  -- `encaps2`: the workaround leaves `es` unchanged, so `ct2` is round 2 on `es` and `ek`.
  obtain ⟨⟨stBytes, h_eff, st, pk, h_st, h_pk, h_ct2⟩, h_ct2_len⟩ :=
    WP.post_of_ok
      (encaps2_spec keys.ek es h_ek_len h_es_len) h_enc2
  rw [Spqr.IncrementalMlkem768.encaps2EffectiveState_stateOut _ h_hdr64 m es h_es,
    ok.injEq] at h_eff
  have h_st' : st = stateArray (stateOut (toU8List (pk1Bytes seed)) h_pk1 m) := by
    apply Aeneas.Std.Array.ext
    rw [h_st, ← h_eff, h_es, stateArray, Array.make_val, stateOut_congr h_hdr h_hdr64 h_pk1]
  have h_pk' : pk = pk2Array (pk2Bytes seed) := by
    apply Aeneas.Std.Array.ext; rw [h_pk, h_ek, pk2Array, Array.make_val]
  -- `decaps`: the result is Algorithm 18 on the three buffers.
  obtain ⟨res, h_res, ⟨dk', ct1', ct2', h_dk', h_ct1', h_ct2', h_val⟩, -⟩ :=
    WP.spec_imp_exists (decaps_spec keys.dk ct1 ct2 h_dk_len h_ct1_len h_ct2_len)
  rw [h_res, ok.injEq]
  have e_dk : dk' = keyPairArray seed := by
    apply Aeneas.Std.Array.ext; rw [h_dk', h_dk, keyPairArray_val]
  have e_ct1 : ct1' = ct1Array (toU8List (pk1Bytes seed)) h_pk1 m := by
    apply Aeneas.Std.Array.ext
    rw [h_ct1', h_ct1, ct1Array, Array.make_val, ct1List_congr h_hdr h_hdr64 h_pk1]
  have e_ct2 : ct2' = ct2Array st pk := by
    apply Aeneas.Std.Array.ext; rw [h_ct2', h_ct2, ct2Array, Array.make_val]
  apply alloc.vec.Vec.ext
  rw [h_val, h_ss, ssList, e_dk, e_ct1, e_ct2, h_st', h_pk',
    ssBytes_roundTrip seed h_pk1 m h_noise, ssOut_congr h_hdr h_hdr64 h_pk1,
    ssOut_pk1Bytes]

end spqr.incremental_mlkem768
