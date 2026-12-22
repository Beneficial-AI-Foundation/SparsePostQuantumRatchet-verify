/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module

public import SrcTranslated.Funs

/-! # `core::array::from_fn` with a constant closure

Aeneas models `core::array::from_fn` and gives specs for closures in general. The closures in
`src/encoding/polynomial.rs` return the same value at every index and do not change their state,
so `from_fn` returns `N` copies of that value. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Aeneas.Std

/-- Assume every call of the closure returns `v` and leaves the closure state unchanged. Then
`from_fn N` returns the array of `N` copies of `v`. -/
@[step]
theorem core.array.from_fn_const_spec {T F : Type} (N : Usize)
    (inst : core.ops.function.FnMut F Usize T) (f : F) (v : T)
    (h_const : ∀ (g : F) (i : Usize), inst.call_mut g i = ok (v, g)) :
    core.array.from_fn N inst f ⦃ (arr : Array T N) => arr.val = List.replicate N.val v ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec N inst f (fun _ g => g = f) (fun _ x => x = v) rfl
    (by rintro i g - rfl; simp [h_const]))
  intro arr harr
  rw [List.eq_replicate_iff]
  exact ⟨by simp, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact harr j hj⟩

end Aeneas.Std
