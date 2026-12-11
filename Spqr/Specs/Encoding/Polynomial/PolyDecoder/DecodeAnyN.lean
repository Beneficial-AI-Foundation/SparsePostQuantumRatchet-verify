/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Lara Stefanescu
-/
module

public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.AddChunkInsertPt
public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.DecodedMessage.DecodedMessage
public import Spqr.Specs.Encoding.Polynomial.PolyDecoder.New
public import Spqr.Specs.Encoding.Polynomial.PolyEncoder.EncodeBytes
public import Spqr.Specs.Encoding.Polynomial.PolyEncoder.NextChunk
public import Spqr.Math.Poly.Lagrange.InterpolantNodes
public import Spqr.Math.Poly.Lagrange.ScaledBasisDegree
import Spqr.Auxiliary.Aeneas.SpecImpExists
import Spqr.Math.Poly.CharTwo.ToGF216

/-!
# The polynomial decoder rebuilds a message from enough distinct chunks

A decoder built by `new` and fed chunks with `add_chunk` returns the message from
`decoded_message` once the chunks carry at least `N = L / 32` distinct indices, and returns
`None` while they carry fewer. `L` is one of SPQR's four message lengths, and every chunk is
emitted by `next_chunk` from the encoder of the same message. Chunks may arrive in any order and
may repeat.

## Proof outline

* The decoder side does not depend on the encoder. `DecInv` says that every stored point of
  slot `j` has an index seen so far as abscissa and satisfies a predicate `Good j`, and that
  slot `j` holds at least `min (necessaryPoints j) seen.card` points. `add_chunk` keeps it
  (`add_chunk_decInv`), because `SortedSet::push` is `insertPt`, which grows a slot by one
  point when the abscissa is new.
* Let `Good j p` say that `p` lies on a polynomial `F j` of degree below `necessaryPoints j`.
  If slot `j` holds at least `necessaryPoints j` points, then every value that
  `decoded_message` reads from it is `F j` at the index (`decodedValue_eq_of_on`). A stored
  point gives the value directly. Otherwise the interpolant of the first `necessaryPoints j`
  stored points is `F j`, by uniqueness of interpolation.
* The encoder side: word `j` of every honest chunk is the slot polynomial of the fresh encoder
  at the chunk index (`nextChunks_chunkWord`), and that polynomial takes message word
  `j + 16 k` at `k` for `k < L / 32`.

## Main statements

* `decoded_message_of_enough_indices` — at least `L / 32` distinct indices give the message.
* `decoded_message_none_of_few_indices` — fewer than `L / 32` distinct indices give `None`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result spqr.encoding.polynomial spqr.encoding.gf Polynomial
open spqr.encoding.polynomial.PolyDecoder.FunctionalModels

namespace spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder

/-! ## `insertPt` on a sorted slot -/

private theorem length_filter_split (l : List Pt) (a : Nat) :
    l.length = (l.filter (·.x.value.val < a)).length + (l.filter (a < ·.x.value.val)).length +
      (l.filter (·.x.value.val = a)).length := by
  induction l with
  | nil => simp only [List.length_nil, List.filter_nil, add_zero]
  | cons q l ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem length_filter_eq_le_one (l : List Pt) (a : Nat) (h : SlotSorted l) :
    (l.filter (·.x.value.val = a)).length ≤ 1 := by
  have hp : (l.filter (·.x.value.val = a)).Pairwise
      (fun p q => p.x.value.val < q.x.value.val) := List.Pairwise.filter _ h
  have hall : ∀ q ∈ l.filter (·.x.value.val = a), q.x.value.val = a := by
    intro q hq; simpa only [decide_eq_true_eq] using (List.mem_filter.mp hq).2
  generalize l.filter (·.x.value.val = a) = L at hp hall ⊢
  match L, hp, hall with
  | [], _, _ => simp only [List.length_nil, zero_le]
  | [_], _, _ => simp only [List.length_cons, List.length_nil, zero_add, Std.le_refl]
  | q₁ :: q₂ :: _, hp', hall' =>
    have h12 := (List.pairwise_cons.mp hp').1 q₂ (by simp only [List.mem_cons, true_or])
    have e1 := hall' q₁ (by simp only [List.mem_cons, true_or])
    have e2 := hall' q₂ (by simp only [List.mem_cons, true_or, or_true])
    omega

private theorem length_insertPt (l : List Pt) (p : Pt) :
    (insertPt l p).length = (l.filter (·.x.value.val < p.x.value.val)).length + 1 +
      (l.filter (p.x.value.val < ·.x.value.val)).length := by
  simp only [insertPt, List.length_append, List.length_cons]; omega

/-- If `l` is sorted, then `insertPt l p` is at least as long as `l`. -/
theorem length_le_insertPt (l : List Pt) (p : Pt) (h : SlotSorted l) :
    l.length ≤ (insertPt l p).length := by
  have := length_filter_split l p.x.value.val
  have := length_filter_eq_le_one l p.x.value.val h
  rw [length_insertPt]; omega

/-- If no point of `l` has the abscissa of `p`, then `insertPt l p` has one point more than
`l`. -/
theorem length_insertPt_fresh (l : List Pt) (p : Pt)
    (h : ∀ q ∈ l, q.x.value.val ≠ p.x.value.val) :
    (insertPt l p).length = l.length + 1 := by
  have hs := length_filter_split l p.x.value.val
  have h0 : (l.filter (·.x.value.val = p.x.value.val)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq; simpa only [decide_eq_true_eq, ne_eq] using h q hq
  rw [length_insertPt]; omega

/-- Every point of `insertPt l p` is `p` or a point of `l`. -/
theorem mem_insertPt {l : List Pt} {p q : Pt} (h : q ∈ insertPt l p) : q ∈ l ∨ q = p := by
  simp only [insertPt, List.mem_append, List.mem_cons, List.mem_filter] at h
  rcases h with ⟨h, -⟩ | rfl | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr rfl
  · exact Or.inl h

/-! ## The decoder invariant -/

/-- The decoder invariant. `d` needs `pn` points, is not complete, and has sorted slots. Every
point of slot `j` has an abscissa in `seen` and satisfies `Good j`, and slot `j` holds at least
`min (necessaryPoints pn j) seen.card` points. -/
def DecInv (pn : Usize) (Good : Nat → Pt → Prop) (seen : Finset Nat) (d : PolyDecoder) : Prop :=
  d.pts_needed = pn ∧ d.is_complete = false ∧ PointsValid d.pts ∧
    ∀ j, j < 16 →
      (∀ p ∈ (d.pts.val[j]!).val, p.x.value.val ∈ seen ∧ Good j p) ∧
      min (necessaryPoints pn j) seen.card ≤ (d.pts.val[j]!).val.length

/-- A fresh decoder satisfies the invariant with nothing seen. -/
theorem decInv_new {len : Usize} {d : PolyDecoder} (h_even : len.val % 2 = 0)
    (h : new len = ok (.Ok d)) (Good : Nat → Pt → Prop) :
    DecInv d.pts_needed Good ∅ d := by
  have h1 := WP.post_of_ok (new_spec len) h
  have h2 := WP.post_of_ok (new_spec_valid len) h
  simp only [h_even, ↓reduceIte] at h1
  obtain ⟨-, h_pts, h_ic⟩ := h1
  refine ⟨rfl, h_ic, h2, fun j hj => ⟨fun p hp => ?_, by
    simp only [Finset.card_empty, zero_le, inf_of_le_right]⟩⟩
  have h_slot := getElem!_replicate_default d.pts h_pts j hj
  rw [Array.getElem!_Nat_eq] at h_slot
  rw [h_slot] at hp
  exact absurd hp List.not_mem_nil

/-- Assume `d` satisfies the invariant and every point that `c` carries satisfies `Good`. Then
`add_chunk d c` satisfies the invariant with the chunk index added to `seen`. -/
theorem add_chunk_decInv {pn : Usize} {Good : Nat → Pt → Prop} {seen : Finset Nat}
    {d : PolyDecoder} (c : encoding.Chunk) (h : DecInv pn Good seen d)
    (hg : ∀ j, j < 16 → ∀ p, ChunkPt c j p → Good j p) :
    add_chunk d c ⦃ d' => DecInv pn Good (insert c.index.val seen) d' ⦄ := by
  obtain ⟨h_pn, h_ic, h_valid, h_slots⟩ := h
  apply WP.spec_mono (add_chunk_spec_insertPt d c h_valid)
  rintro r ⟨r_pn, r_ic, r_slots⟩
  refine ⟨r_pn.trans h_pn, r_ic.trans h_ic, pointsValid_of_addChunkSlot h_valid r_slots,
    fun j hj => ?_⟩
  obtain ⟨p, h_cp, h_eq⟩ := r_slots j hj
  obtain ⟨h_mem, h_min⟩ := h_slots j hj
  have h_sorted := h_valid.slot! j hj
  rw [h_eq]
  unfold addChunkSlot
  rw [h_pn]
  split
  · next h_cond =>
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases mem_insertPt hq with hq | rfl
      · exact ⟨Finset.mem_insert_of_mem (h_mem q hq).1, (h_mem q hq).2⟩
      · exact ⟨by rw [h_cp.1]; exact Finset.mem_insert_self _ _, hg j hj _ h_cp⟩
    · by_cases hx : c.index.val ∈ seen
      · rw [Finset.insert_eq_of_mem hx]
        exact h_min.trans (length_le_insertPt _ _ h_sorted)
      · have h_fresh : ∀ q ∈ (d.pts.val[j]!).val, q.x.value.val ≠ p.x.value.val := by
          intro q hq heq
          exact hx (h_cp.1 ▸ heq ▸ (h_mem q hq).1)
        rw [length_insertPt_fresh _ _ h_fresh, Finset.card_insert_of_notMem hx]
        omega
  · next h_cond =>
    refine ⟨fun q hq => ⟨Finset.mem_insert_of_mem (h_mem q hq).1, (h_mem q hq).2⟩, ?_⟩
    push Not at h_cond
    exact (min_le_left _ _).trans h_cond.2

/-- Assume `d` satisfies the invariant and every point that a chunk of `chunks` carries satisfies
`Good`. Then folding `add_chunk` over `chunks` keeps the invariant and adds every chunk index to
`seen`. -/
theorem foldlM_decInv {pn : Usize} {Good : Nat → Pt → Prop} :
    ∀ (chunks : List encoding.Chunk) (seen : Finset Nat) (d : PolyDecoder),
      DecInv pn Good seen d →
      (∀ c ∈ chunks, ∀ j, j < 16 → ∀ p, ChunkPt c j p → Good j p) →
      chunks.foldlM add_chunk d ⦃ d' =>
        DecInv pn Good (seen ∪ (chunks.map (·.index.val)).toFinset) d' ⦄
  | [], seen, d, h, _ => by
    simp only [List.foldlM_nil, List.map_nil, List.toFinset_nil, Finset.union_empty]
    exact (WP.spec_ok d).mpr h
  | c :: cs, seen, d, h, hg => by
    rw [List.foldlM_cons]
    apply WP.spec_bind (add_chunk_decInv c h (hg c (by simp only [List.mem_cons, true_or])))
    intro d1 h1
    apply WP.spec_mono (foldlM_decInv cs _ d1 h1 (fun c' hc' =>
      hg c' (by simp only [List.mem_cons, hc', or_true])))
    intro d' h'
    have h_eq : insert c.index.val seen ∪ (cs.map (·.index.val)).toFinset =
        seen ∪ ((c :: cs).map (·.index.val)).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.map_cons,
        List.mem_cons]; tauto
    rw [← h_eq]; exact h'

/-- If `l` is sorted and every abscissa of `l` lies in `seen`, then `l` has at most `seen.card`
points. -/
theorem length_le_card_of_sorted {l : List Pt} {seen : Finset Nat} (h_sorted : SlotSorted l)
    (h_mem : ∀ p ∈ l, p.x.value.val ∈ seen) : l.length ≤ seen.card := by
  classical
  have h_nd : (l.map (·.x.value.val)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact h_sorted.imp (fun h => Nat.ne_of_lt h)
  calc l.length = (l.map (·.x.value.val)).length := (List.length_map _).symm
    _ = (l.map (·.x.value.val)).toFinset.card := (List.toFinset_card_of_nodup h_nd).symm
    _ ≤ seen.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact h_mem p hp)

/-! ## Decoded values on a slot that lies on a polynomial -/

private theorem slot_lt {a : Array (sorted_vec.SortedSet Pt) 16#usize} {j : Nat} (hj : j < 16) :
    j < a.val.length := by
  simp only [Array.property, UScalar.ofNatCore_val_eq]; exact hj

/-- A `some` result of `lookupY` is the ordinate of a stored point with that abscissa. -/
theorem lookupY_some {l : List Pt} {x : Nat} {y : GF16} (h : lookupY l x = some y) :
    ∃ p ∈ l, p.x.value.val = x ∧ p.y = y := by
  induction l with
  | nil => simp only [lookupY, reduceCtorEq] at h
  | cons q l ih =>
    simp only [lookupY] at h
    split at h
    · obtain ⟨p, hp, h1, h2⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
    · split at h
      · next hx => exact ⟨q, List.mem_cons_self, hx, Option.some.inj h⟩
      · simp only [reduceCtorEq] at h

private theorem lagrangeInterpolantSum_eq_of_on' (l : List Pt) (n : Nat) (hn : l.length = n)
    (hnd : l.Pairwise (fun p q => p.x.value ≠ q.x.value)) (F : GF216[X])
    (hF : F.natDegree < n) (hon : ∀ p ∈ l, F.eval p.x.toGF216 = p.y.toGF216) :
    lagrangeInterpolantSum l n = F := by
  subst hn; exact lagrangeInterpolantSum_eq_of_on l hnd F hF hon

/-- Assume slot `k % 16` is sorted, holds at least `necessaryPoints pn (k % 16)` points, and all
its points lie on `F`, a polynomial of degree below that number. Then `decodedValue` at `k` is
`F` evaluated at `(k / 16) % 2 ^ 16`. -/
theorem decodedValue_eq_of_on (a : Array (sorted_vec.SortedSet Pt) 16#usize) (pn : Usize)
    (k : Nat) (F : GF216[X]) (h_sorted : SlotSorted (a.val[k % 16]!).val)
    (h_on : ∀ p ∈ (a.val[k % 16]!).val, F.eval p.x.toGF216 = p.y.toGF216)
    (h_len : necessaryPoints pn (k % 16) ≤ (a.val[k % 16]!).val.length)
    (h_deg : F.natDegree < necessaryPoints pn (k % 16)) :
    decodedValue a pn k = F.eval (Nat.toGF216 ((k / 16) % 2 ^ 16)) := by
  have h_get : a.val[k % 16]'(slot_lt (by omega)) = a.val[k % 16]! := by
    rw [getElem!_pos a.val (k % 16) (slot_lt (by omega))]
  unfold decodedValue
  simp only [h_get]
  split
  · next y hy =>
    obtain ⟨p, hp, hx, rfl⟩ := lookupY_some hy
    rw [← h_on p hp]
    unfold GF16.toGF216
    rw [hx]
  · have h_take_len : ((a.val[k % 16]!).val.take (necessaryPoints pn (k % 16))).length =
        necessaryPoints pn (k % 16) := by
      rw [List.length_take]; omega
    have h_nd : ((a.val[k % 16]!).val.take (necessaryPoints pn (k % 16))).Pairwise
        (fun p q => p.x.value ≠ q.x.value) :=
      (h_sorted.sublist (List.take_sublist _ _)).imp (fun h heq => by
        have := congrArg UScalar.val heq; omega)
    rw [lagrangeInterpolantSum_eq_of_on' _ _ h_take_len h_nd F h_deg
      (fun p hp => h_on p (List.mem_of_mem_take hp))]

private theorem slot_length_eq (a : Array (sorted_vec.SortedSet Pt) 16#usize) {j : Nat}
    (hj : j < 16) : (a.val[j]'(slot_lt hj)).length = (a.val[j]!).val.length := by
  rw [getElem!_pos a.val j (slot_lt hj)]

/-- `someIncomplete a pn 0 16` holds if and only if some slot `j < 16` of `a` holds fewer than
`necessaryPoints pn j` points. -/
theorem someIncomplete_iff (a : Array (sorted_vec.SortedSet Pt) 16#usize) (pn : Usize) :
    someIncomplete a pn 0 16 ↔ ∃ j, j < 16 ∧ (a.val[j]!).val.length < necessaryPoints pn j := by
  constructor
  · rintro ⟨j, hj, -, -, hlt⟩
    exact ⟨j, hj, by rw [← slot_length_eq a hj]; exact hlt⟩
  · rintro ⟨j, hj, hlt⟩
    exact ⟨j, hj, Nat.zero_le _, hj, by rw [slot_length_eq a hj]; exact hlt⟩

/-! ## Honest chunks and distinct indices -/

/-- A chunk is honest for `msg` if some run of `next_chunk` calls emits it from the encoder that
`encode_bytes msg` returns. -/
def HonestChunk (msg : Slice U8) (c : encoding.Chunk) : Prop :=
  ∃ (enc : PolyEncoder) (n : Nat) (cs : List encoding.Chunk) (enc' : PolyEncoder),
    PolyEncoder.Insts.SpqrEncodingEncoder.encode_bytes msg = ok (.Ok enc) ∧
    PolyEncoder.nextChunks n enc = ok (cs, enc') ∧ c ∈ cs

/-- The number of distinct chunk indices in a list of chunks. -/
def distinctIndices (chunks : List encoding.Chunk) : Nat :=
  (chunks.map (·.index)).dedup.length

/-- `distinctIndices` counts the distinct index values. -/
theorem distinctIndices_eq_card (chunks : List encoding.Chunk) :
    distinctIndices chunks = (chunks.map (·.index.val)).toFinset.card := by
  classical
  unfold distinctIndices
  have h : (chunks.map (·.index.val)) = (chunks.map (·.index)).map (·.val) := by
    rw [List.map_map]; rfl
  rw [h, List.card_toFinset,
    List.dedup_map_of_injective (fun a b hab => UScalar.eq_of_val_eq hab), List.length_map]

/-! ## The four message lengths -/

private theorem four_lengths {L : Nat}
    (h_len : L = 96 ∨ L = 960 ∨ L = 1152 ∨ L = 160) :
    L % 2 = 0 ∧ L ≤ 2 ^ 16 * 16 ∧ (L / 2) % 16 = 0 ∧ L / 2 / 16 = L / 32 ∧
      (L / 32 = 3 ∨ L / 32 = 30 ∨ L / 32 = 36 ∨ L / 32 = 5) := by
  rcases h_len with h | h | h | h <;> subst h <;> decide

private theorem necessaryPoints_four {pn : Usize} {L : Nat} (h_pn : pn.val = L / 2)
    (h_len : L = 96 ∨ L = 960 ∨ L = 1152 ∨ L = 160) (j : Nat) :
    necessaryPoints pn j = L / 32 := by
  obtain ⟨-, -, h_mod, h_div, -⟩ := four_lengths h_len
  unfold necessaryPoints
  rw [h_pn, h_mod, h_div]
  simp only [not_lt_zero, ↓reduceIte, add_zero]

/-- If `len` is even, then `new len` returns a decoder whose `pts_needed` is `len / 2`. -/
private theorem new_ok (len : Usize) (h_even : len.val % 2 = 0) :
    ∃ d, new len = ok (.Ok d) ∧ d.pts_needed.val = len.val / 2 := by
  obtain ⟨r, hr, hpost⟩ := WP.spec_imp_exists (new_spec len)
  simp only [h_even, ↓reduceIte] at hpost
  cases r with
  | Ok d => exact ⟨d, hr, by rw [hpost.1]; rfl⟩
  | Err _ => exact hpost.elim

/-- Assume `msg` has one of the four lengths. Then `new msg.len` returns a decoder `d` with
`msg.len` even, `pts_needed` equal to `msg.length / 2`, and `msg.length / 32` points needed in
every slot. -/
private theorem fresh_decoder (msg : Slice U8)
    (h_len : msg.length = 96 ∨ msg.length = 960 ∨ msg.length = 1152 ∨ msg.length = 160) :
    ∃ d, new msg.len = ok (.Ok d) ∧ msg.len.val % 2 = 0 ∧
      d.pts_needed.val = msg.length / 2 ∧
      ∀ j, necessaryPoints d.pts_needed j = msg.length / 32 := by
  obtain ⟨h_even, -, -, -, -⟩ := four_lengths h_len
  have h_lenv : msg.len.val = msg.length := Slice.len_val msg
  obtain ⟨d, h_new, h_pn⟩ := new_ok msg.len (by rw [h_lenv]; exact h_even)
  have h_pnL : d.pts_needed.val = msg.length / 2 := by rw [h_pn, h_lenv]
  exact ⟨d, h_new, by rw [h_lenv]; exact h_even, h_pnL, necessaryPoints_four h_pnL h_len⟩

/-! ## The encoder of a message of one of the four lengths -/

/-- Assume `msg` has one of the four lengths. Then `encode_bytes msg` returns an encoder at index
0 in the `Points` state, each slot holds `msg.length / 32` words, and word `k` of slot `j` is the
big-endian message word `j + 16 k`. -/
private theorem encoder_facts (msg : Slice U8)
    (h_len : msg.length = 96 ∨ msg.length = 960 ∨ msg.length = 1152 ∨ msg.length = 160) :
    ∃ pts : Std.Array Point 16#usize,
      PolyEncoder.Insts.SpqrEncodingEncoder.encode_bytes msg = ok (.Ok ⟨0#u32, .Points pts⟩) ∧
      (∀ j, j < 16 → (pts[j]!).value.length = msg.length / 32) ∧
      (∀ j, j < 16 → ∀ k, k < msg.length / 32 →
        (listToGF216Poly (pts[j]!).value).coeff k =
          (256 * msg[2 * (j + 16 * k)]! + (msg[2 * (j + 16 * k) + 1]!).val).toGF216) := by
  obtain ⟨h_even, h_le, h_mod, h_div, -⟩ := four_lengths h_len
  obtain ⟨r, hr, hpost⟩ :=
    WP.spec_imp_exists (PolyEncoder.Insts.SpqrEncodingEncoder.encode_bytes_spec msg h_even h_le)
  rcases r with ⟨idx, pts | polys⟩ | e
  · obtain ⟨h_idx, h_lens, h_coeff⟩ := hpost
    subst h_idx
    have h_lens' : ∀ j, j < 16 → (pts[j]!).value.length = msg.length / 32 := by
      intro j hj
      rw [h_lens j hj, h_mod, ite_eq_right (by omega), h_div]
    refine ⟨pts, hr, h_lens', fun j hj k hk => (h_coeff j hj k (by rw [h_lens' j hj]; exact hk)).2⟩
  · exact hpost.elim
  · exact hpost.elim

open PolyEncoder.Insts.SpqrEncodingEncoder in
/-- Assume `0 < N ≤ 2 ^ 16`, every slot of a fresh encoder holds `N` words, and `j < 16`. Then
slot polynomial `j` has degree below `N` and takes word `k` of slot `j` at `k < N`. -/
private theorem slotPoly_facts (pts : Std.Array Point 16#usize) (N : Nat) (hN : 0 < N)
    (hN2 : N ≤ 2 ^ 16) (h_lens : ∀ j, j < 16 → (pts[j]!).value.length = N) (j : Nat)
    (hj : j < 16) :
    (slotPoly ⟨0#u32, .Points pts⟩ j).natDegree < N ∧
      ∀ k, k < N → (slotPoly ⟨0#u32, .Points pts⟩ j).eval (Nat.toGF216 k) =
        (listToGF216Poly (pts[j]!).value).coeff k := by
  have h_len := h_lens j hj
  have h_val : (alloc.vec.Vec.len (pts[j]!).value).val = (pts[j]!).value.length := rfl
  refine ⟨?_, fun k hk => ?_⟩
  · have := natDegree_sum_scaledLagrangeBasis_lt (N := alloc.vec.Vec.len (pts[j]!).value)
      (by rw [h_val, h_len]; exact hN) (fun k => (((pts[j]!).value)[k]!).toGF216)
    rw [h_val, h_len] at this
    unfold slotPoly
    simp only
    rw [h_len]
    exact this
  · unfold slotPoly
    simp only
    rw [eval_interpolant_of_lt _ (by rw [h_len]; exact hN2) (by rw [h_len]; exact hk),
      ← getElem!_toGF216_eq_coeff]
    rfl

open PolyEncoder.Insts.SpqrEncodingEncoder in
/-- Assume `encode_bytes msg` returns a fresh encoder that is ready for `next_chunk`, and
`j < 16`. Then every point that an honest chunk carries for slot `j` lies on slot polynomial `j`
of that encoder. -/
private theorem honest_on (msg : Slice U8) (pts : Std.Array Point 16#usize)
    (h_enc : PolyEncoder.Insts.SpqrEncodingEncoder.encode_bytes msg =
      ok (.Ok ⟨0#u32, .Points pts⟩))
    (h_ready : PolyEncoder.NextChunkReady ⟨0#u32, .Points pts⟩) (c : encoding.Chunk)
    (hc : HonestChunk msg c) (j : Nat) (hj : j < 16) (p : Pt) (hp : ChunkPt c j p) :
    (slotPoly ⟨0#u32, .Points pts⟩ j).eval p.x.toGF216 = p.y.toGF216 := by
  obtain ⟨enc, n, cs, enc', h1, h2, hmem⟩ := hc
  rw [h_enc] at h1
  simp only [ok.injEq, core.result.Result.Ok.injEq] at h1
  subst h1
  have hw := WP.post_of_ok (nextChunks_chunkWord n _ h_ready) h2
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have h := hw i hi j hj
  have hx : p.x.toGF216 = Nat.toGF216 cs[i].index.val := by
    unfold GF16.toGF216; rw [hp.1]
  rw [hx, ← h]
  unfold PolyEncoder.chunkWord GF16.toGF216
  rw [hp.2]
  congr 1
  rw [Nat.mul_comm j 2]
  ring

private theorem usize_max_ge : (65537 : Nat) ≤ Usize.max :=
  le_trans (by decide) Usize.cMax_bound_concrete.1

/-! ## The two statements -/

/-- Assume `msg` has one of SPQR's four lengths and every chunk is honest for `msg`. If the
chunks carry at least `msg.length / 32` distinct indices, then a decoder built by `new` and fed
the chunks in list order with `add_chunk` returns `msg` from `decoded_message`. -/
theorem decoded_message_of_enough_indices (msg : Slice U8)
    (h_len : msg.length = 96 ∨ msg.length = 960 ∨ msg.length = 1152 ∨ msg.length = 160)
    (chunks : List encoding.Chunk) (h_honest : ∀ c ∈ chunks, HonestChunk msg c)
    (h_enough : msg.length / 32 ≤ distinctIndices chunks) :
    ∃ d, new msg.len = ok (.Ok d) ∧
      (do let d' ← chunks.foldlM add_chunk d; decoded_message d')
        ⦃ r => ∃ out, r = some out ∧ out.val = msg.val ⦄ := by
  obtain ⟨-, -, -, -, h_N⟩ := four_lengths h_len
  obtain ⟨d, h_new, h_even, h_pnL, h_np⟩ := fresh_decoder msg h_len
  refine ⟨d, h_new, ?_⟩
  obtain ⟨pts, h_enc, h_lens, h_coeff⟩ := encoder_facts msg h_len
  have hN : 0 < msg.length / 32 := by omega
  have hN2 : msg.length / 32 ≤ 2 ^ 16 := by omega
  have h_ready : PolyEncoder.NextChunkReady ⟨0#u32, .Points pts⟩ := by
    refine ⟨fun pts' hs j hj => ?_, fun polys hs => by cases hs⟩
    cases hs
    simp only
    rw [h_lens j hj]
    omega
  let F : Nat → GF216[X] := fun j =>
    PolyEncoder.Insts.SpqrEncodingEncoder.slotPoly ⟨0#u32, .Points pts⟩ j
  apply WP.spec_bind (foldlM_decInv (Good := fun j p => (F j).eval p.x.toGF216 = p.y.toGF216)
    chunks ∅ d (decInv_new h_even h_new _)
    (fun c hc j hj p hp => honest_on msg pts h_enc h_ready c (h_honest c hc) j hj p hp))
  intro d' hinv
  obtain ⟨h_pn', h_ic, h_valid, h_slots⟩ := hinv
  have h_card : (∅ ∪ (chunks.map (·.index.val)).toFinset).card = distinctIndices chunks := by
    rw [Finset.empty_union, distinctIndices_eq_card]
  have h_full : ∀ j, j < 16 → msg.length / 32 ≤ (d'.pts.val[j]!).val.length := by
    intro j hj
    have := (h_slots j hj).2
    rw [h_np, h_card] at this
    omega
  have h_cap : 2 * d'.pts_needed.val ≤ Usize.max := by
    rw [h_pn', h_pnL]; have := usize_max_ge; omega
  have h_notinc : ¬ someIncomplete d'.pts d'.pts_needed 0 16 := by
    rw [someIncomplete_iff]
    rintro ⟨j, hj, hlt⟩
    have := h_full j hj
    rw [h_pn', h_np] at hlt
    omega
  apply WP.spec_mono (decoded_message_spec d' h_valid h_cap)
  rintro (_ | out) hr
  · exfalso
    rcases hr with h | h
    · rw [h_ic] at h; cases h
    · exact h_notinc h
  · obtain ⟨-, -, h_olen, h_bytes⟩ := hr
    refine ⟨out, rfl, ?_⟩
    have h_word : ∀ m, m < msg.length / 2 → ∀ hi lo : U8, out.val[2 * m]? = some hi →
        out.val[2 * m + 1]? = some lo → hi = msg.val[2 * m]! ∧ lo = msg.val[2 * m + 1]! := by
      intro m hm hi lo h1 h2
      have hd := h_bytes m hi lo h1 h2
      have hj : m % 16 < 16 := Nat.mod_lt _ (by omega)
      have hk : m / 16 < msg.length / 32 := by omega
      obtain ⟨h_deg, h_eval⟩ := slotPoly_facts pts _ hN hN2 h_lens (m % 16) hj
      rw [Nat.zero_add, decodedValue_eq_of_on d'.pts d'.pts_needed m (F (m % 16))
        (h_valid.slot! _ hj) (fun p hp => ((h_slots _ hj).1 p hp).2)
        (by rw [h_pn', h_np]; exact h_full _ hj) (by rw [h_pn', h_np]; exact h_deg)] at hd
      rw [Nat.mod_eq_of_lt (show m / 16 < 2 ^ 16 by omega), h_eval _ hk,
        h_coeff _ hj _ hk] at hd
      have hm' : m % 16 + 16 * (m / 16) = m := by omega
      rw [hm', Slice.getElem!_Nat_eq, Slice.getElem!_Nat_eq] at hd
      have b1 := hi.hBounds
      have b2 := lo.hBounds
      have b3 := (msg.val[2 * m]!).hBounds
      have b4 := (msg.val[2 * m + 1]!).hBounds
      have h_eq := Nat.toGF216_injOn (by simp only [Set.mem_Iio]; scalar_tac)
        (by simp only [Set.mem_Iio]; scalar_tac) hd
      constructor <;> apply UScalar.eq_of_val_eq <;> scalar_tac
    have hpv : d'.pts_needed.val = msg.length / 2 := by rw [h_pn', h_pnL]
    have h_ml : msg.val.length = msg.length := rfl
    have h_olen' : out.val.length = msg.val.length := by
      have : out.val.length = out.length := rfl
      omega
    apply List.ext_getElem h_olen'
    intro i h1 h2
    have hm : i / 2 < msg.length / 2 := by omega
    obtain ⟨hhi, hlo⟩ := h_word (i / 2) hm out.val[2 * (i / 2)] out.val[2 * (i / 2) + 1]
      (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hi : 2 * (i / 2) = i := by omega
      simp only [hi] at hhi
      rw [hhi, getElem!_pos msg.val i h2]
    · have hi : 2 * (i / 2) + 1 = i := by omega
      simp only [hi] at hlo
      rw [hlo, getElem!_pos msg.val i h2]

/-- Assume `msg` has one of SPQR's four lengths and every chunk is honest for `msg`. If the
chunks carry fewer than `msg.length / 32` distinct indices, then a decoder built by `new` and fed
the chunks in list order with `add_chunk` returns `none` from `decoded_message`. -/
theorem decoded_message_none_of_few_indices (msg : Slice U8)
    (h_len : msg.length = 96 ∨ msg.length = 960 ∨ msg.length = 1152 ∨ msg.length = 160)
    (chunks : List encoding.Chunk) (h_honest : ∀ c ∈ chunks, HonestChunk msg c)
    (h_few : distinctIndices chunks < msg.length / 32) :
    ∃ d, new msg.len = ok (.Ok d) ∧
      (do let d' ← chunks.foldlM add_chunk d; decoded_message d') ⦃ r => r = none ⦄ := by
  -- The count of distinct indices alone forces `none`, so honesty is not used.
  have _ := h_honest
  obtain ⟨d, h_new, h_even, h_pnL, h_np⟩ := fresh_decoder msg h_len
  refine ⟨d, h_new, ?_⟩
  apply WP.spec_bind (foldlM_decInv (Good := fun _ _ => True) chunks ∅ d
    (decInv_new h_even h_new _) (fun _ _ _ _ _ _ => trivial))
  intro d' hinv
  obtain ⟨h_pn', -, h_valid, h_slots⟩ := hinv
  have h_card : (∅ ∪ (chunks.map (·.index.val)).toFinset).card = distinctIndices chunks := by
    rw [Finset.empty_union, distinctIndices_eq_card]
  have h_short : (d'.pts.val[0]!).val.length < msg.length / 32 := by
    have := length_le_card_of_sorted (h_valid.slot! 0 (by omega))
      (fun p hp => ((h_slots 0 (by omega)).1 p hp).1)
    rw [h_card] at this
    omega
  have h_inc : someIncomplete d'.pts d'.pts_needed 0 16 := by
    rw [someIncomplete_iff]
    exact ⟨0, by omega, by rw [h_pn', h_np]; exact h_short⟩
  have h_cap : 2 * d'.pts_needed.val ≤ Usize.max := by
    rw [h_pn', h_pnL]; have := usize_max_ge; have := four_lengths h_len; omega
  apply WP.spec_mono (decoded_message_spec d' h_valid h_cap)
  rintro (_ | out) hr
  · rfl
  · exact absurd h_inc hr.2.1

end spqr.encoding.polynomial.PolyDecoder.Insts.SpqrEncodingDecoder
