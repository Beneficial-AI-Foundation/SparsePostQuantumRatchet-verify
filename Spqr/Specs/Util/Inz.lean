/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Funs

/-!
# Spec theorem for `spqr::util::inz`

Branchless "is non-zero" indicator on a single byte: returns 1 if the input
byte is non-zero, and 0 if it is zero. Implemented via the standard
"sign-bit of `x | -x`" constant-time idiom, lifted from `u8` to `u16` so the
high bit lives at position 8 and can be isolated by `>> 8 & 1`.

**Source:** "spqr/src/util.rs"
-/

@[expose] public section

open Aeneas Aeneas.Std
namespace spqr.util

/-- The 16-bit `x | -x` idiom, shifted right by 8 and masked to one bit, is 0 at 0 and 1 at every
other byte value. The kernel checks all 256 cases, so the proof adds no axiom. -/
theorem inz_table : ∀ n < 256,
    ((((BitVec.ofNat 16 n) ||| (~~~(BitVec.ofNat 16 n) + 1#16)) >>> 8) &&& 1#16).toNat =
      if n = 0 then 0 else 1 := by
  decide +kernel

/-- **Spec theorem for `spqr::util::inz`**
• The function never panics (total function, no preconditions).
• The result equals `1` when `value.val ≠ 0` and `0` when `value.val = 0`.
-/
@[step]
theorem inz_spec (value : U8) :
    inz value ⦃ (result : U8) =>
      result.val = if value.val = 0 then 0 else 1 ⦄ := by
  unfold inz
  step*
  have hv : value1.bv = BitVec.ofNat 16 value.val := by
    apply BitVec.eq_of_toNat_eq
    rw [UScalar.bv_toNat, value1_post, UScalar.cast_val_eq, BitVec.toNat_ofNat]
    simp only [UScalarTy.numBits]
  have hr : result.bv =
      (((BitVec.ofNat 16 value.val) ||| (~~~(BitVec.ofNat 16 value.val) + 1#16)) >>> 8) &&&
        1#16 := by
    refine result_post1.trans ?_
    simp only [i3_post1, i2_post1, i1_post, core.num.U16.wrapping_add_bv_eq, i_post,
      UScalar.bv_not, hv]
    rfl
  have ht := inz_table value.val value.hBounds
  rw [← hr, UScalar.bv_toNat] at ht
  rw [UScalar.cast_val_eq, ht]
  split <;> rfl

end spqr.util
