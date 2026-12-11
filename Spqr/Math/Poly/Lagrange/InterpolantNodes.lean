/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lara Stefanescu
-/
module

public import Spqr.Math.Poly.Lagrange.InterpolantSum
public import Spqr.Math.Gf16.Equiv
import Spqr.Math.Poly.LinearFactors.Degree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# The Lagrange interpolant sum at its nodes

Let `l` be nonempty with distinct abscissae. Then `lagrangeInterpolantSum l l.length` takes the
value `p.y` at `p.x` for every point `p` of `l` and has degree below `l.length`. So it is the
unique polynomial of degree below `l.length` through those points.

## Main statements

* `eval_lagrangeInterpolantSum_node` — the interpolant takes the stored value at each node.
* `lagrangeInterpolantSum_eq_of_on` — a polynomial of degree below `l.length` through every
  point of `l` is the interpolant.
-/

@[expose] public section

open Polynomial spqr.encoding.gf spqr.math.gf

namespace spqr.encoding.polynomial

private lemma GF16.toGF216_injective_value {a b : GF16} (h : a.toGF216 = b.toGF216) :
    a.value = b.value := by
  apply Aeneas.Std.UScalar.eq_of_val_eq
  unfold GF16.toGF216 at h
  exact Nat.toGF216_injOn a.value.hBounds b.value.hBounds h

/-- Assume the points of `l` have distinct abscissae and `a, b < l.length`. If `l[a]` and `l[b]`
have the same abscissa, then `a = b`. -/
private theorem index_eq_of_value_eq (l : List Pt)
    (hnd : l.Pairwise (fun p q => p.x.value ≠ q.x.value)) {a b : Nat} (ha : a < l.length)
    (hb : b < l.length) (h : (l[a]!).x.value = (l[b]!).x.value) : a = b := by
  by_contra hne
  rw [← List.Inhabited_getElem_eq_getElem! l a ha,
    ← List.Inhabited_getElem_eq_getElem! l b hb] at h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp hnd a b ha hb hlt) h
  · exact (List.pairwise_iff_getElem.mp hnd b a hb ha hlt) h.symm

/-- If `b ≤ l.length`, then `prodLinearFactors l a b` evaluates to the product of `x - l[j].x`
over `a ≤ j < b`. -/
private theorem eval_prodLinearFactors (l : List Pt) (a b : Nat) (hb : b ≤ l.length)
    (x : GF216) :
    (prodLinearFactors l a b).eval x =
      ∏ j ∈ Finset.Ico a b, (x - (l[j]!).x.toGF216) := by
  induction h : b - a generalizing a with
  | zero =>
    rw [prodLinearFactors_eq_one_of_not_lt l a b (by omega), Finset.Ico_eq_empty (by omega),
      Finset.prod_empty, eval_one]
  | succ n ih =>
    have hab : a < b := by omega
    have hal : a < l.length := by omega
    have hget : l.get ⟨a, hal⟩ = l[a]! := by
      rw [List.get_eq_getElem, List.Inhabited_getElem_eq_getElem! l a hal]
    rw [prodLinearFactors_step l a b hab hal, eval_mul, ih (a + 1) (by omega), hget,
      eval_sub, eval_X, eval_C]
    conv_rhs => rw [Finset.prod_eq_prod_Ico_succ_bot hab]

/-- Assume the points of `l` have distinct abscissae, `i < l.length` and `s ≤ l.length`. Then the
denominator product at the node of point `i` is the product of `x_i - x_j` over
`j ∈ [s, l.length)`, `j ≠ i`. -/
private theorem lagrangeDenomProd_eq_prod (l : List Pt)
    (hnd : l.Pairwise (fun p q => p.x.value ≠ q.x.value)) (i s : Nat) (hi : i < l.length)
    (hs : s ≤ l.length) :
    lagrangeDenomProd (l[i]!).x l s =
      ∏ j ∈ (Finset.Ico s l.length).erase i, ((l[i]!).x.toGF216 - (l[j]!).x.toGF216) := by
  induction h : l.length - s generalizing s with
  | zero =>
    rw [lagrangeDenomProd_eq_one_of_le _ l s (by omega), Finset.Ico_eq_empty (by omega)]
    rw [Finset.erase_empty, Finset.prod_empty]
  | succ n ih =>
    have hsl : s < l.length := by omega
    have hget : l.get ⟨s, hsl⟩ = l[s]! := by
      rw [List.get_eq_getElem, List.Inhabited_getElem_eq_getElem! l s hsl]
    have hsplit : Finset.Ico s l.length = insert s (Finset.Ico (s + 1) l.length) := by
      rw [Finset.insert_Ico_add_one_left_eq_Ico hsl]
    by_cases heq : (l[i]!).x.value = (l.get ⟨s, hsl⟩).x.value
    · rw [lagrangeDenomProd_skip _ l s hsl heq, ih (s + 1) (by omega) (by omega)]
      have hsi : s = i := (index_eq_of_value_eq l hnd hi hsl (by rw [← hget]; exact heq)).symm
      subst hsi
      rw [hsplit, Finset.erase_insert (by simp only [Finset.mem_Ico]; omega)]
      congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_Ico]
      omega
    · rw [lagrangeDenomProd_accum _ l s hsl heq, ih (s + 1) (by omega) (by omega), hget]
      have hsi : s ≠ i := by
        rintro rfl
        exact heq (by rw [hget])
      rw [hsplit, Finset.erase_insert_of_ne hsi, Finset.prod_insert
        (by simp only [Finset.mem_erase, Finset.mem_Ico]; omega)]

/-- The basis polynomial of point `i` evaluates, at the node of point `i`, to the product of
`x_i - x_j` over every other index `j`. -/
private theorem eval_lagrangeBasisPoly_self (l : List Pt) (i : Nat) (hi : i < l.length) :
    (lagrangeBasisPoly l i).eval (l[i]!).x.toGF216 =
      ∏ j ∈ (Finset.Ico 0 l.length).erase i, ((l[i]!).x.toGF216 - (l[j]!).x.toGF216) := by
  unfold lagrangeBasisPoly
  rw [ite_eq_left hi, eval_mul, eval_prodLinearFactors l 0 i (by omega),
    eval_prodLinearFactors l (i + 1) l.length le_rfl]
  have hsplit : (Finset.Ico 0 l.length).erase i =
      Finset.Ico 0 i ∪ Finset.Ico (i + 1) l.length := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]
    omega
  rw [hsplit, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [Finset.mem_Ico] at h1 h2
  omega

/-- The basis polynomial of point `k` vanishes at the node of every other point `i`. -/
private theorem eval_lagrangeBasisPoly_other (l : List Pt) (k i : Nat) (hk : k < l.length)
    (hi : i < l.length) (hki : k ≠ i) :
    (lagrangeBasisPoly l k).eval (l[i]!).x.toGF216 = 0 := by
  unfold lagrangeBasisPoly
  rw [ite_eq_left hk, eval_mul]
  rcases Nat.lt_or_gt_of_ne hki with h | h
  · rw [prodLinearFactors_eval_root l (k + 1) l.length i (by omega) hi hi, mul_zero]
  · rw [prodLinearFactors_eval_root l 0 k i (by omega) h hi, zero_mul]

/-- Assume the points of `l` have distinct abscissae and `i < l.length`. Then the Lagrange
interpolant sum over all points of `l` takes the value `l[i].y` at `l[i].x`. -/
theorem eval_lagrangeInterpolantSum_node (l : List Pt)
    (hnd : l.Pairwise (fun p q => p.x.value ≠ q.x.value)) (i : Nat) (hi : i < l.length) :
    (lagrangeInterpolantSum l l.length).eval (l[i]!).x.toGF216 = (l[i]!).y.toGF216 := by
  classical
  rw [lagrangeInterpolantSum_eq_finset_sum l l.length le_rfl, eval_finsetSum,
    Finset.sum_eq_single i]
  · rw [dite_eq_left hi, eval_mul, eval_C, eval_lagrangeBasisPoly_self l i hi]
    have hget : l.get ⟨i, hi⟩ = l[i]! := by
      rw [List.get_eq_getElem, List.Inhabited_getElem_eq_getElem! l i hi]
    rw [hget, lagrangeScaleGF216, ← lagrangeDenomProd_eq_prod l hnd i 0 hi (by omega)]
    have hd : lagrangeDenomProd (l[i]!).x l 0 ≠ 0 := by
      rw [lagrangeDenomProd_eq_prod l hnd i 0 hi (by omega), Finset.prod_ne_zero_iff]
      intro j hj h0
      rw [Finset.mem_erase, Finset.mem_Ico] at hj
      exact hj.1 (index_eq_of_value_eq l hnd hi hj.2.2
        (GF16.toGF216_injective_value (sub_eq_zero.mp h0))).symm
    set d := lagrangeDenomProd (l[i]!).x l 0
    have hpow : d ^ (2 ^ 16 - 2) * d = 1 := by
      rw [← pow_succ]
      simpa only [GF216.card_eq, Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] using
        FiniteField.pow_card_sub_one_eq_one d hd
    rw [mul_assoc, hpow, mul_one]
  · intro k hk hki
    have hk' : k < l.length := Finset.mem_range.mp hk
    rw [dite_eq_left hk', eval_mul, eval_lagrangeBasisPoly_other l k i hk' hi hki, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

/-- If `l` is nonempty, then the Lagrange interpolant sum over `l` has degree below
`l.length`. -/
theorem natDegree_lagrangeInterpolantSum_lt (l : List Pt) (hl : 0 < l.length) :
    (lagrangeInterpolantSum l l.length).natDegree < l.length := by
  have h : (lagrangeInterpolantSum l l.length).natDegree ≤ l.length - 1 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
      lagrangeInterpolantSum_coeff_high l l.length j le_rfl (by omega)
  omega

/-- Assume the points of `l` have distinct abscissae and lie on `F`, and `F` has degree below
`l.length`. Then the Lagrange interpolant sum over `l` is `F`. -/
theorem lagrangeInterpolantSum_eq_of_on (l : List Pt)
    (hnd : l.Pairwise (fun p q => p.x.value ≠ q.x.value)) (F : GF216[X])
    (hF : F.natDegree < l.length) (hon : ∀ p ∈ l, F.eval p.x.toGF216 = p.y.toGF216) :
    lagrangeInterpolantSum l l.length = F := by
  classical
  have hl : 0 < l.length := by omega
  let s : Finset GF216 := (Finset.range l.length).image (fun i => (l[i]!).x.toGF216)
  have hcard : s.card = l.length := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    have ha' : a < l.length := Finset.mem_range.mp ha
    have hb' : b < l.length := Finset.mem_range.mp hb
    exact index_eq_of_value_eq l hnd ha' hb' (GF16.toGF216_injective_value hab)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ s
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i < l.length := Finset.mem_range.mp hi
    rw [eval_lagrangeInterpolantSum_node l hnd i hi',
      hon _ (by rw [← List.Inhabited_getElem_eq_getElem! l i hi']; exact List.getElem_mem hi')]
  · rw [hcard]
    exact max_lt (natDegree_lagrangeInterpolantSum_lt l hl) hF

end spqr.encoding.polynomial
