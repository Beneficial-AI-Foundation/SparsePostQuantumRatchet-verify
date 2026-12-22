/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lacramioara Astefanoaei
-/
module

public import SrcTranslated.Funs

/-! # `alloc::vec::Vec::is_empty`

Aeneas models `is_empty` as `decide (v.length = 0)`. This file restates it with `List.isEmpty`
on the elements of the vector. -/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace Aeneas.Std.alloc.vec.Vec

/-- `is_empty` returns `isEmpty` of the elements of the vector. -/
theorem is_empty_eq_isEmpty {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by
  simp only [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, ok.injEq]
  rw [Bool.eq_iff_iff]
  simp [List.isEmpty_iff]

end Aeneas.Std.alloc.vec.Vec
