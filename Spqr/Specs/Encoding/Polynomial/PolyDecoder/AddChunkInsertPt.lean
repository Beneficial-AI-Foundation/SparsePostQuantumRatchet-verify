/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lara Stefanescu
-/
module

public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.AddChunk
public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.FromPb
public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.Defs
import Spqr.Specs.Aeneas.GF16New
import Spqr.Specs.Aeneas.RangeIteratorNext
import Spqr.Specs.Encoding.Polynomial.PolyDecoder.NecessaryPoints
import Spqr.Auxiliary.Aeneas.StdNextStepUsize
import Spqr.Auxiliary.Aeneas.Loop
import Spqr.Math.List

/-!
# `add_chunk` as `insertPt` on each slot

On a decoder whose slots are sorted, `add_chunk` replaces slot `j` by `insertPt` of the point
`(chunk.index, word j)` when `chunk.index < necessary_points(j)` or the slot holds fewer than
`necessary_points(j)` points, and leaves it unchanged otherwise. `add_chunk_spec` states the
push only as an insertion or a replacement at some position. This file pins it down with
`push_spec_insertPt`.

## Main statements

* `add_chunk_spec_insertPt` — the slot-wise model of `add_chunk`.

**Source**: spqr/src/encoding/polynomial.rs, lines 891:4-916:5
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.encoding.polynomial spqr.encoding.gf
open spqr.encoding.polynomial.PolyDecoder.FunctionalModels

namespace spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder

/-- The model of slot `j` after `add_chunk self chunk`, where `p` is the point that `chunk` carries
for slot `j`. `add_chunk_spec_insertPt` shows that `add_chunk` computes it when the slots of `self`
are sorted and `j < 16`. -/
def addChunkSlot (self : PolyDecoder) (chunk : encoding.Chunk) (j : Nat) (p : Pt) : List Pt :=
  if chunk.index.val < necessaryPoints self.pts_needed j ∨
      (self.pts.val[j]!).val.length < necessaryPoints self.pts_needed j
  then insertPt (self.pts.val[j]!).val p
  else (self.pts.val[j]!).val

/-- The point that `chunk` carries for slot `j`: abscissa the chunk index, ordinate the
big-endian word `j` of the data. -/
def ChunkPt (chunk : encoding.Chunk) (j : Nat) (p : Pt) : Prop :=
  p.x.value.val = chunk.index.val ∧
    p.y.value.val = (chunk.data.val[j * 2]!).val * 256 + (chunk.data.val[j * 2 + 1]!).val

end spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder

namespace spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk_loop

private theorem push_update_insertPt (pts : Std.Array (sorted_vec.SortedSet Pt) 16#usize)
    (poly : Usize) (ss1 : sorted_vec.SortedSet Pt) (p : Pt) (h_plt : poly.val < pts.val.length)
    (h_r : ss1.val = insertPt (pts.val[poly.val]!).val p) :
    (∀ k, k ≠ poly.val → (pts.set poly ss1).val[k]! = pts.val[k]!) ∧
    ((pts.set poly ss1).val[poly.val]!).val = insertPt (pts.val[poly.val]!).val p := by
  rw [Array.set_val_eq]
  refine ⟨fun k hk => ?_, by rw [list_getElem_bang_set_self _ _ _ h_plt]; exact h_r⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
    List.getElem?_set_ne (Ne.symm hk)]

/-- Assume `iter.end ≤ 16` and slot `iter.start` of `self` is sorted when `iter.start < 16`. If
the range is empty, then one iteration of the `add_chunk` loop stops with `self`. Otherwise it
advances `iter.start` by one, keeps `pts_needed`, `is_complete` and every other slot, and sets
slot `iter.start` to `addChunkSlot self chunk iter.start p` for the point `p` that `chunk` carries
for that slot. -/
theorem body_spec_insertPt
    (chunk : encoding.Chunk)
    (iter : core.ops.range.Range Usize)
    (self : PolyDecoder)
    (h_end_le_16 : iter.end.val ≤ 16)
    (h_sorted : iter.start.val < 16 → SlotSorted (self.pts.val[iter.start.val]!).val) :
    body chunk iter self ⦃ cf =>
      match cf with
      | ControlFlow.done self' =>
          self' = self ∧ ¬(iter.start < iter.end)
      | ControlFlow.cont (iter1, self1) =>
          iter.start < iter.end ∧
          iter1.start.val = iter.start.val + 1 ∧
          iter1.end = iter.end ∧
          self1.pts_needed = self.pts_needed ∧
          self1.is_complete = self.is_complete ∧
          (∀ (k : Nat), k ≠ iter.start.val → self1.pts.val[k]! = self.pts.val[k]!) ∧
          ∃ (p : Pt), ChunkPt chunk iter.start.val p ∧
            (self1.pts.val[iter.start.val]!).val = addChunkSlot self chunk iter.start.val p ⦄ := by
  unfold body
  step with core.iter.range.IteratorRange.next_Usize_spec' iter as
    ⟨opt, iter1', h_none, h_some⟩
  by_cases h_lt : iter.start.val < iter.end.val
  · obtain ⟨h_opt_eq, h_start1, h_end1⟩ := h_some h_lt
    rw [h_opt_eq]
    step as ⟨i1, h_i1⟩
    step as ⟨i2, h_i2⟩
    step as ⟨total_idx, h_total⟩
    step as ⟨poly, h_poly⟩
    step as ⟨poly_idx, h_pidx⟩
    step as ⟨i3, h_i3⟩
    step as ⟨x, h_x⟩
    step as ⟨i4, h_i4⟩
    step as ⟨i5, h_i5⟩
    step as ⟨y1, h_y1⟩
    step as ⟨i6, h_i6⟩
    step as ⟨i7, h_i7⟩
    step as ⟨y2, h_y2⟩
    step as ⟨i8, h_i8, _⟩
    step as ⟨i9, h_i9⟩
    step as ⟨y, h_y⟩
    step as ⟨i10, h_i10⟩
    have h_i_lt_16 : iter.start.val < 16 := by omega
    have h_i1v : i1.val = chunk.index.val := by rw [h_i1]; exact U16.cast_Usize_val_eq chunk.index
    have h_poly' : poly.val = iter.start.val := by rw [h_poly, h_total, h_i2]; omega
    have h_pidx' : poly_idx.val = chunk.index.val := by rw [h_pidx, h_total, h_i2]; omega
    have h_px : x.value.val = chunk.index.val := by
      rw [h_x, h_i3]
      simp only [UScalar.cast_val_eq, h_pidx', UScalarTy.U16_numBits_eq, Nat.reducePow,
        U16.val_mod_size_eq']
    have h_py : y.value.val =
        (chunk.data.val[iter.start.val * 2]!).val * 256 +
        (chunk.data.val[iter.start.val * 2 + 1]!).val := by
      have h_dlen : chunk.data.val.length = 32 := chunk.data.property
      have h5 : chunk.data.val[iter.start.val * 2]! = i5 := by
        rw [h_i5, getElem!_pos chunk.data.val _ (by omega)]
        simp only [h_i4]
      have h7 : chunk.data.val[iter.start.val * 2 + 1]! = i7 := by
        rw [h_i7, getElem!_pos chunk.data.val _ (by omega)]
        simp only [h_i6, h_i4]
      rw [h_y, h_i9, h_i8, h_y1, h_y2, U8.cast_U16_val_eq, U8.cast_U16_val_eq,
        u8_shl8_mod_u16_size, h5, h7]
    have h_cp : ChunkPt chunk iter.start.val { x := x, y := y } := ⟨h_px, h_py⟩
    have h_plt : poly.val < self.pts.val.length := by
      simp only [Array.property, UScalar.ofNatCore_val_eq]; omega
    have h_ss_eq : (self.pts.val)[poly.val]'(by omega) = (self.pts.val)[poly.val]! := by
      rw [getElem!_pos (h := by omega)]
    have h_sorted' : SlotSorted ((self.pts.val)[poly.val]!).val := by
      rw [h_poly']; exact h_sorted h_i_lt_16
    have h_np : i10.val = necessaryPoints self.pts_needed iter.start.val := by
      rw [h_i10, ← h_poly']; rfl
    split
    next h_c =>
      have h_c' : chunk.index.val < necessaryPoints self.pts_needed iter.start.val := by
        rw [← h_pidx', ← h_np]; exact h_c
      step as ⟨ss, back, h_ss, h_back⟩
      step with push_spec_insertPt ss _ (by rw [h_ss, h_ss_eq]; exact h_sorted') as
        ⟨_, ss1, h_r⟩
      subst h_back
      rw [h_ss, h_ss_eq] at h_r
      obtain ⟨h_frame, h_slot⟩ := push_update_insertPt _ _ _ _ h_plt h_r
      refine ⟨h_lt, h_start1, h_end1, ?_, { x := x, y := y }, h_cp, ?_⟩
      · intro k hk; exact h_frame k (by rw [h_poly']; exact hk)
      · rw [← h_poly', h_slot, addChunkSlot, ite_eq_left (Or.inl (by rw [h_poly']; exact h_c'))]
    next h_c =>
      have h_c' : ¬ chunk.index.val < necessaryPoints self.pts_needed iter.start.val := by
        rw [← h_pidx', ← h_np]; exact h_c
      step as ⟨ss0, h_ss0⟩
      step as ⟨sv, h_sv⟩
      step as ⟨v, h_v⟩
      step as ⟨i12, h_i12⟩
      have h_vlen : v.len.val = ((self.pts.val)[iter.start.val]!).val.length := by
        rw [h_v, h_sv, h_ss0, h_ss_eq, h_poly']
        simp only [alloc.vec.Vec.len, List.getElem!_eq_getElem?_getD, Usize.ofNatCore_val_eq]
      have h_np2 : i12.val = necessaryPoints self.pts_needed iter.start.val := by
        rw [h_i12, ← h_poly']; rfl
      split
      next h_c2 =>
        have h_c2' : ((self.pts.val)[iter.start.val]!).val.length <
            necessaryPoints self.pts_needed iter.start.val := by
          rw [← h_vlen, ← h_np2]; exact h_c2
        step as ⟨ss, back, h_ss, h_back⟩
        step with push_spec_insertPt ss _ (by rw [h_ss, h_ss_eq]; exact h_sorted') as
          ⟨_, ss1, h_r⟩
        subst h_back
        rw [h_ss, h_ss_eq] at h_r
        obtain ⟨h_frame, h_slot⟩ := push_update_insertPt _ _ _ _ h_plt h_r
        refine ⟨h_lt, h_start1, h_end1, ?_, { x := x, y := y }, h_cp, ?_⟩
        · intro k hk; exact h_frame k (by rw [h_poly']; exact hk)
        · rw [← h_poly', h_slot, addChunkSlot, ite_eq_left (Or.inr (by rw [h_poly']; exact h_c2'))]
      next h_c2 =>
        have h_c2' : ¬ ((self.pts.val)[iter.start.val]!).val.length <
            necessaryPoints self.pts_needed iter.start.val := by
          rw [← h_vlen, ← h_np2]; exact h_c2
        simp only [WP.spec_ok]
        refine ⟨h_lt, h_start1, h_end1, trivial, trivial, fun _ _ => trivial,
          { x := x, y := y }, h_cp, ?_⟩
        unfold addChunkSlot
        rw [ite_eq_right (by tauto)]
  · obtain ⟨h_opt_eq, rfl⟩ := h_none h_lt
    rw [h_opt_eq]
    exact (WP.spec_ok _).mpr ⟨rfl, h_lt⟩

end spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder.add_chunk_loop

namespace spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder

/-- `addChunkSlot` reads only `pts_needed` and slot `j` of the decoder. -/
theorem addChunkSlot_congr {a b : PolyDecoder} (chunk : encoding.Chunk) (j : Nat) (p : Pt)
    (h_pn : a.pts_needed = b.pts_needed) (h_slot : a.pts.val[j]! = b.pts.val[j]!) :
    addChunkSlot a chunk j p = addChunkSlot b chunk j p := by
  unfold addChunkSlot; rw [h_pn, h_slot]

/-- The slot that `addChunkSlot` returns is sorted when the old slot is. -/
theorem slotSorted_addChunkSlot (self : PolyDecoder) (chunk : encoding.Chunk) (j : Nat)
    (p : Pt) (h : SlotSorted (self.pts.val[j]!).val) :
    SlotSorted (addChunkSlot self chunk j p) := by
  unfold addChunkSlot
  split
  · exact slotSorted_insertPt _ _ h
  · exact h

/-- Assume every slot of `self` is sorted. Then `add_chunk self chunk` succeeds, keeps
`pts_needed` and `is_complete`, and sets slot `j` to `addChunkSlot self chunk j p` for the point
`p` that `chunk` carries for slot `j`. -/
theorem add_chunk_spec_insertPt (self : PolyDecoder) (chunk : encoding.Chunk)
    (h_valid : PointsValid self.pts) :
    add_chunk self chunk ⦃ (r : PolyDecoder) =>
      r.pts_needed = self.pts_needed ∧ r.is_complete = self.is_complete ∧
      ∀ j, j < 16 →
        ∃ p, ChunkPt chunk j p ∧ (r.pts.val[j]!).val = addChunkSlot self chunk j p ⦄ := by
  unfold add_chunk add_chunk_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Usize × PolyDecoder) => q.1.end - q.1.start)
    (inv := fun (q : core.ops.range.Range Usize × PolyDecoder) =>
      q.1.end.val = 16 ∧ q.1.start.val ≤ 16 ∧
      q.2.pts_needed = self.pts_needed ∧ q.2.is_complete = self.is_complete ∧
      (∀ k, q.1.start.val ≤ k → q.2.pts.val[k]! = self.pts.val[k]!) ∧
      (∀ k, k < q.1.start.val → k < 16 →
        ∃ p, ChunkPt chunk k p ∧ (q.2.pts.val[k]!).val = addChunkSlot self chunk k p))
  · rintro ⟨it, s⟩ ⟨h_end, h_st, h_pn, h_ic, h_same, h_done⟩
    dsimp only at h_end h_st h_pn h_ic h_same h_done ⊢
    apply WP.spec_mono (add_chunk_loop.body_spec_insertPt chunk it s (by omega)
      (fun h => by rw [h_same _ le_rfl]; exact h_valid.slot! _ h))
    rintro (⟨it1, s1⟩ | s_final) h_cf
    · obtain ⟨h_lt, h_start1, h_end1, h_pn1, h_ic1, h_frame, p, h_cp, h_slot⟩ := h_cf
      dsimp only
      have h_end1' : it1.end.val = it.end.val := by rw [h_end1]
      have h_lt' : it.start.val < it.end.val := h_lt
      refine ⟨⟨by rw [h_end1']; exact h_end, by omega, h_pn1.trans h_pn, h_ic1.trans h_ic,
        fun k hk => ?_, fun k hk hk16 => ?_⟩, by
          show it1.end.val - it1.start.val < it.end.val - it.start.val
          omega⟩
      · rw [h_frame k (by omega), h_same k (by omega)]
      · by_cases hks : k = it.start.val
        · subst hks
          exact ⟨p, h_cp, by
            rw [h_slot]; exact addChunkSlot_congr chunk _ p h_pn (h_same _ le_rfl)⟩
        · rw [h_frame k hks]; exact h_done k (by omega) hk16
    · obtain ⟨rfl, h_not⟩ := h_cf
      have h_not' : ¬ it.start.val < it.end.val := h_not
      exact ⟨h_pn, h_ic, fun j hj => h_done j (by omega) hj⟩
  · exact ⟨rfl, by simp only [UScalar.ofNatCore_val_eq, zero_le], rfl, rfl, fun k _ => rfl,
      fun k hk => by simp only [UScalar.ofNatCore_val_eq, not_lt_zero] at hk⟩

/-- Assume the slots of `self` are sorted and every slot `j < 16` of `r` is
`addChunkSlot self chunk j p` for the point `p` that `chunk` carries for slot `j`. Then the slots
of `r` are sorted. -/
theorem pointsValid_of_addChunkSlot {self r : PolyDecoder} {chunk : encoding.Chunk}
    (h_valid : PointsValid self.pts)
    (h : ∀ j, j < 16 → ∃ p, ChunkPt chunk j p ∧ (r.pts.val[j]!).val = addChunkSlot self chunk j p) :
    PointsValid r.pts := by
  apply PointsValid_of_slots!
  intro j hj
  obtain ⟨p, -, h_eq⟩ := h j hj
  rw [h_eq]
  exact slotSorted_addChunkSlot self chunk j p (h_valid.slot! j hj)

end spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder
