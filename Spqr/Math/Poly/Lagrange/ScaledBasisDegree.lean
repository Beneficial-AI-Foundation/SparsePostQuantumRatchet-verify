/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Alessandro D'Angelo, Lara Stefanescu
-/
module

public import Spqr.Math.Poly.Lagrange.CompletePoints
public import Spqr.Math.Poly.Basic.Defs
import Spqr.Math.Poly.Lagrange.CountNonSkip

/-!
# Degree of the scaled Lagrange basis

For `j < N`, `scaledLagrangeBasis N j` has degree below `N`. So for `0 < N` the sum
`∑ k < N, C (y k) * scaledLagrangeBasis N k` has degree below `N`. The statement and proof plan
come from draft PR #503 (`Spqr/Math/Poly/Lagrange/EvalAtNode.lean` on `ada/ec-bridge`). The
degree of the factor product is bounded by `countNonSkip`.

## Main statements

* `scaledLagrangeBasis_degree_lt` — for `j < N`, the degree of the `j`-th basis polynomial is
  below `N`.
* `natDegree_sum_scaledLagrangeBasis_lt` — the sum of scaled basis polynomials has degree
  below `N`.
-/

@[expose] public section

open Aeneas Aeneas.Std Polynomial
open spqr.encoding.gf
open spqr.encoding.polynomial.PolyConst.lagrange_interpolate_pt_loop

namespace spqr.encoding.polynomial

/-- `condProdLinearFactors pi pts start` has degree at most `countNonSkip pi pts start`. -/
private theorem natDegree_condProdLinearFactors_le_countNonSkip
    (pi : GF16) (pts : List Pt) (start : Nat) :
    (condProdLinearFactors pi pts start).natDegree ≤ countNonSkip pi pts start := by
  by_cases hstart : start < pts.length
  · have ih := natDegree_condProdLinearFactors_le_countNonSkip pi pts (start + 1)
    by_cases heq : pi.value = (pts[start]).x.value
    · rw [condProdLinearFactors_skip pi pts start hstart heq,
        countNonSkip_skip pi pts start hstart heq]
      exact ih
    · rw [condProdLinearFactors_accum pi pts start hstart heq,
        countNonSkip_accum pi pts start hstart heq]
      refine Polynomial.natDegree_mul_le.trans ?_
      have := (Polynomial.natDegree_X_sub_C ((pts[start]).x.toGF216)).le
      omega
  · rw [condProdLinearFactors_ge pi pts start (by omega)]
    simp only [natDegree_one, Nat.zero_le]
termination_by pts.length - start
decreasing_by omega

/-- If `j < N`, then the `j`-th scaled Lagrange basis polynomial for `N` complete points has degree
below `N`. -/
theorem scaledLagrangeBasis_degree_lt {N : Std.Usize} {j : ℕ} (hj : j < N.val) :
    (scaledLagrangeBasis N j).degree < (N.val : WithBot ℕ) := by
  unfold scaledLagrangeBasis
  simp only [Array.getElem!_Nat_eq,
    List.take_of_length_le (completePoints N).property.le]
  have hj_pts : j < (completePoints N).val.length := by
    simpa only [(completePoints N).property] using hj
  have hget := List.Inhabited_getElem_eq_getElem! (completePoints N).val j hj_pts
  have heqj : ((completePoints N).val[j]!).x.value =
      ((completePoints N).val[j]).x.value := congrArg (fun p => p.x.value) hget.symm
  have hbasis : (condProdLinearFactors ((completePoints N).val[j]!).x
      (completePoints N).val 0).natDegree < (completePoints N).val.length - 0 :=
    (natDegree_condProdLinearFactors_le_countNonSkip _ _ 0).trans_lt
      (countNonSkip_add_one_le_of_skip _ _ 0 j (Nat.zero_le _) hj_pts heqj)
  have hdeg :
      (C (((completePoints N).val[j]!).y.toGF216 *
          lagrangeDenomProd ((completePoints N).val[j]!).x
            (completePoints N).val 0 ^ (2 ^ 16 - 2)) *
        condProdLinearFactors ((completePoints N).val[j]!).x
          (completePoints N).val 0).natDegree < N.val :=
    (Polynomial.natDegree_C_mul_le _ _).trans_lt (by
      simpa only [(completePoints N).property, Nat.sub_zero] using hbasis)
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)

/-- If `0 < N`, then `∑ k < N, C (y k) * scaledLagrangeBasis N k` has degree below `N`. -/
theorem natDegree_sum_scaledLagrangeBasis_lt {N : Std.Usize} (hN : 0 < N.val) (y : ℕ → GF216) :
    (∑ k ∈ Finset.range N.val, C (y k) * scaledLagrangeBasis N k).natDegree < N.val := by
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := N.val - 1) ?_)
    (by omega)
  intro k hk
  have hk' : k < N.val := Finset.mem_range.mp hk
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rcases eq_or_ne (scaledLagrangeBasis N k) 0 with h0 | h0
  · rw [h0, natDegree_zero]; exact Nat.zero_le _
  · have := scaledLagrangeBasis_degree_lt hk'
    rw [Polynomial.degree_eq_natDegree h0] at this
    have h' : (scaledLagrangeBasis N k).natDegree < N.val := by exact_mod_cast this
    omega

end spqr.encoding.polynomial
