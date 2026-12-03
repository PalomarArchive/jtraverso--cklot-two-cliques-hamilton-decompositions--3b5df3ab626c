/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Counting22
public import CKLOTTwoCliques.TwoCliques.Choice261
public import CKLOTTwoCliques.TwoCliques.J0_261

/-!
# Lemma 2.6.1: auxiliary counting and the perfect matchings on one side

* `edeg_pairs_left`, `edeg_pairs_right`: the degree in `G[S, T]` (counted on the ordered pairs
  `pairs G S T`) is `|N(v) ∩ T|` for `v ∈ S` and `|N(v) ∩ S|` for `v ∈ T`;
* `edeg_sdiff_add`, `edeg_three_le`, `exists_not_touch`: counting the pairs at given vertices;
* `exists_side_mate`: a perfect matching of `G[X]` for a set `X` obtained from `S₀ ∪ S` by
  removing at most one vertex, containing a prescribed edge `w₁w₂` (the matchings `M_{A'}`,
  `M_{B'}` of the construction of `J₀` in the proof of Lemma 2.6.1).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

section Edeg

theorem mem_pairs_iff (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} {p : V × V} :
    p ∈ pairs G S T ↔ p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 := by
  simp only [pairs, mem_filter, mem_univ, true_and]

theorem edeg_pairs_left (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hST : Disjoint S T) {v : V} (hv : v ∈ S) :
    edeg (pairs G S T) v = neighboursIn G T v := by
  rw [edeg, neighboursIn]
  refine card_bij' (fun p _ => p.2) (fun b _ => (v, b)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_pairs_iff] at hp; simp only [Touches] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4 | h4⟩ := hp
    · subst h4
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨h3, h2⟩
    · exact absurd (h4 ▸ h2) (disjoint_left.mp hST hv)
  · intro b hb
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hb
    rw [mem_filter, mem_pairs_iff]; simp only [Touches]
    exact ⟨⟨hv, hb.2, hb.1⟩, by simp⟩
  · intro p hp
    rw [mem_filter, mem_pairs_iff] at hp; simp only [Touches] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4 | h4⟩ := hp
    · exact Prod.ext h4.symm rfl
    · exact absurd (h4 ▸ h2) (disjoint_left.mp hST hv)
  · intro b _
    rfl

theorem edeg_pairs_right (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V}
    (hST : Disjoint S T) {v : V} (hv : v ∈ T) :
    edeg (pairs G S T) v = neighboursIn G S v := by
  rw [edeg, neighboursIn]
  refine card_bij' (fun p _ => p.1) (fun a _ => (a, v)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_filter, mem_pairs_iff] at hp; simp only [Touches] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4 | h4⟩ := hp
    · exact absurd (h4 ▸ h1) (disjoint_right.mp hST hv)
    · subst h4
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨h3.symm, h1⟩
  · intro a ha
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at ha
    rw [mem_filter, mem_pairs_iff]; simp only [Touches]
    exact ⟨⟨ha.2, hv, ha.1.symm⟩, by simp⟩
  · intro p hp
    rw [mem_filter, mem_pairs_iff] at hp; simp only [Touches] at hp
    obtain ⟨⟨h1, h2, h3⟩, h4 | h4⟩ := hp
    · exact absurd (h4 ▸ h1) (disjoint_right.mp hST hv)
    · exact Prod.ext rfl h4.symm
  · intro a _
    rfl

theorem card_filter_not_adj_add (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (v : V) : #(S.filter fun w => ¬ G.Adj v w) + neighboursIn G S v = #S := by
  have h : neighboursIn G S v = #(S.filter fun w => G.Adj v w) := by
    unfold neighboursIn
    congr 1
    ext w
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    tauto
  rw [h, add_comm]
  exact card_filter_add_card_filter_not _

theorem neighboursIn_union_disj (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V}
    (h : Disjoint X Y) (v : V) :
    neighboursIn G (X ∪ Y) v = neighboursIn G X v + neighboursIn G Y v := by
  unfold neighboursIn
  have he : (G.neighborFinset v).filter (· ∈ X ∪ Y) =
      (G.neighborFinset v).filter (· ∈ X) ∪ (G.neighborFinset v).filter (· ∈ Y) := by
    ext w
    simp only [mem_filter, mem_union]
    tauto
  rw [he, card_union_of_disjoint (disjoint_filter.mpr fun _ _ hx hy => disjoint_left.mp h hx hy)]

theorem edeg_mono {E F : Finset (V × V)} (h : E ⊆ F) (v : V) : edeg E v ≤ edeg F v :=
  card_le_card (filter_subset_filter _ h)

theorem edeg_sdiff_add {E U : Finset (V × V)} (h : U ⊆ E) (v : V) :
    edeg (E \ U) v + edeg U v = edeg E v := by
  rw [edeg, edeg, edeg]
  conv_rhs => rw [← sdiff_union_of_subset h]
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint)]

theorem card_three_le {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #X + #Y + #Z ≤ #(X ∪ Y ∪ Z) + #(X ∩ Y) + #(X ∩ Z) + #(Y ∩ Z) := by
  have h1 := card_union_add_card_inter X Y
  have h2 := card_union_add_card_inter (X ∪ Y) Z
  have h3 : #((X ∪ Y) ∩ Z) ≤ #(X ∩ Z) + #(Y ∩ Z) := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  omega

/-- Three distinct vertices meet at most `#E + 6` pairs, counted with multiplicity. -/
theorem edeg_three_le (E : Finset (V × V)) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : edeg E x + edeg E y + edeg E z ≤ #E + 6 := by
  unfold edeg
  have h := card_three_le (E.filter fun p => Touches p x) (E.filter fun p => Touches p y)
    (E.filter fun p => Touches p z)
  rw [← filter_and, ← filter_and, ← filter_and] at h
  have h1 := card_touch_two_le E hxy
  have h2 := card_touch_two_le E hxz
  have h3 := card_touch_two_le E hyz
  have h4 : #((E.filter fun p => Touches p x) ∪ (E.filter fun p => Touches p y) ∪
      (E.filter fun p => Touches p z)) ≤ #E := by
    rw [← filter_or, ← filter_or]
    exact card_filter_le _ _
  omega

/-- If `E` has more pairs than the pairs at `x` and `y`, some pair avoids both. -/
theorem exists_not_touch {E : Finset (V × V)} {x y : V} (h : edeg E x + edeg E y < #E) :
    ∃ p ∈ E, ¬ Touches p x ∧ ¬ Touches p y := by
  unfold edeg at h
  obtain ⟨p, hp, hpY⟩ := exists_mem_notMem_of_lt (X := E)
    (Y := (E.filter fun p => Touches p x) ∪ (E.filter fun p => Touches p y))
    (lt_of_le_of_lt (card_union_le _ _) h)
  refine ⟨p, hp, fun h' => hpY (mem_union_left _ (mem_filter.mpr ⟨hp, h'⟩)),
    fun h' => hpY (mem_union_right _ (mem_filter.mpr ⟨hp, h'⟩))⟩

end Edeg

section Side

/-- **A perfect matching on one side.** Let `X` be `S₀ ∪ S` minus at most one vertex, of even
size. If every vertex of `S₀` has at least `|S₀| + 3` neighbours in `S`, and every vertex of `S`
misses few vertices of `S`, then `G[X]` has a perfect matching (an involution `m` with support
`X`), which contains `w₁w₂` if `w₁, w₂ ∈ X` are adjacent. -/
theorem exists_side_mate (G : SimpleGraph V) [DecidableRel G.Adj] {S S₀ X : Finset V}
    (hSS₀ : Disjoint S S₀) (hX : X ⊆ S₀ ∪ S) (hXc : #((S₀ ∪ S) \ X) ≤ 1) (hXe : Even #X)
    {w₁ w₂ : V} (hw : w₁ ≠ w₂)
    (hpoor : ∀ v ∈ S₀, #S₀ + 3 ≤ neighboursIn G S v)
    (hrich : ∀ v ∈ S, 4 * (#S - neighboursIn G S v) + 8 * #S₀ + 19 ≤ #S) :
    ∃ m : V → V, (∀ v ∈ X, m v ∈ X ∧ G.Adj v (m v)) ∧ (∀ v, m (m v) = v) ∧
      (∀ v ∉ X, m v = v) ∧ (w₁ ∈ X → w₂ ∈ X → G.Adj w₁ w₂ → m w₁ = w₂) := by
  set Q : Finset V := if w₁ ∈ X ∧ w₂ ∈ X ∧ G.Adj w₁ w₂ then {w₁, w₂} else ∅ with hQdef
  set m₀ : V → V := ⇑(Equiv.swap w₁ w₂) with hm₀def
  set P : Finset V := (X ∩ S₀) \ Q with hPdef
  set R : Finset V := (X \ Q) \ P with hRdef
  have hQ2 : #Q ≤ 2 := by
    rw [hQdef]; split_ifs
    · exact card_le_two
    · simp
  have hQX : Q ⊆ X := by
    rw [hQdef]; split_ifs with h
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact h.1
      · rw [mem_singleton.mp hv]; exact h.2.1
    · exact empty_subset _
  have hPX : P ⊆ X := fun v hv => (mem_inter.mp (mem_sdiff.mp hv).1).1
  have hQP : Disjoint Q P := disjoint_left.mpr fun v hvQ hvP => (mem_sdiff.mp hvP).2 hvQ
  have hQe : Even #Q := by
    rw [hQdef]; split_ifs
    · rw [card_pair hw]; exact even_two
    · simp
  have hm₀ : ∀ v ∈ Q, m₀ v ∈ Q ∧ m₀ (m₀ v) = v ∧ G.Adj v (m₀ v) := by
    intro v hv
    rw [hQdef] at hv
    split_ifs at hv with h
    · rcases mem_insert.mp hv with rfl | hv
      · refine ⟨?_, Equiv.swap_apply_self _ _ _, ?_⟩
        · rw [hQdef, if_pos h, hm₀def, Equiv.swap_apply_left]; simp
        · rw [hm₀def, Equiv.swap_apply_left]; exact h.2.2
      · rw [mem_singleton.mp hv]
        refine ⟨?_, Equiv.swap_apply_self _ _ _, ?_⟩
        · rw [hQdef, if_pos h, hm₀def, Equiv.swap_apply_right]; simp
        · rw [hm₀def, Equiv.swap_apply_right]; exact h.2.2.symm
    · simp at hv
  -- `R ⊆ S` and `S ⊆ R ∪ (S₀ ∪ S) \ X ∪ Q`
  have hRS : R ⊆ S := by
    intro v hv
    rw [hRdef, mem_sdiff, mem_sdiff] at hv
    rcases mem_union.mp (hX hv.1.1) with h | h
    · refine absurd ?_ hv.2
      rw [hPdef, mem_sdiff, mem_inter]
      exact ⟨⟨hv.1.1, h⟩, hv.1.2⟩
    · exact h
  have hSR : S ⊆ R ∪ ((S₀ ∪ S) \ X) ∪ Q := by
    intro v hv
    by_cases hvX : v ∈ X
    · by_cases hvQ : v ∈ Q
      · exact mem_union_right _ hvQ
      · refine mem_union_left _ (mem_union_left _ ?_)
        rw [hRdef, mem_sdiff, mem_sdiff, hPdef, mem_sdiff, mem_inter]
        exact ⟨⟨hvX, hvQ⟩, fun h => absurd h.1.2 (disjoint_left.mp hSS₀ hv)⟩
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ hv, hvX⟩))
  have hRcard : #S ≤ #R + 3 := by
    have h1 := card_le_card hSR
    have h2 := card_union_le (R ∪ ((S₀ ∪ S) \ X)) Q
    have h3 := card_union_le R ((S₀ ∪ S) \ X)
    omega
  have hPcard : #P ≤ #S₀ :=
    card_le_card fun v hv => (mem_inter.mp (mem_sdiff.mp hv).1).2
  obtain ⟨m, hmX, hinv, hout, hmQ⟩ := exists_perfect_mate G X Q P m₀ hQX hPX hQP hXe hQe hm₀
    (fun v hv => by
      rw [← hRdef]
      have hvS₀ : v ∈ S₀ := (mem_inter.mp (mem_sdiff.mp hv).1).2
      have h1 := hpoor v hvS₀
      have hsub : S.filter (G.Adj v) ⊆ (R.filter (G.Adj v)) ∪ ((S₀ ∪ S) \ X) ∪ Q := by
        intro y hy
        rcases mem_union.mp (hSR (mem_filter.mp hy).1) with h | h
        · rcases mem_union.mp h with h | h
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h, (mem_filter.mp hy).2⟩))
          · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      have h2 := card_le_card hsub
      have h2' := card_union_le ((R.filter (G.Adj v)) ∪ ((S₀ ∪ S) \ X)) Q
      have h2'' := card_union_le (R.filter (G.Adj v)) ((S₀ ∪ S) \ X)
      have h3 := card_filter_not_adj_add G S v
      have h4 := card_filter_add_card_filter_not (s := S) (G.Adj v)
      omega)
    (fun v hv => by
      rw [← hRdef] at hv ⊢
      have hvS := hRS hv
      have h1 := hrich v hvS
      have h2 : #(R.filter fun w => ¬ G.Adj v w) ≤ #(S.filter fun w => ¬ G.Adj v w) :=
        card_le_card (filter_subset_filter _ hRS)
      have h3 := card_filter_not_adj_add G S v
      omega)
  refine ⟨m, hmX, hinv, hout, fun h1 h2 h12 => ?_⟩
  have hw₁Q : w₁ ∈ Q := by rw [hQdef, if_pos ⟨h1, h2, h12⟩]; simp
  rw [hmQ w₁ hw₁Q, hm₀def, Equiv.swap_apply_left]

end Side

section Glue

/-- Gluing the side matchings and the `A'B'`-edge `ab` into a perfect matching. -/
theorem glue_perfect (G : SimpleGraph V) {XA XB : Finset V} (hd : Disjoint XA XB)
    {mA mB : V → V} (hmA : ∀ v ∈ XA, mA v ∈ XA ∧ G.Adj v (mA v)) (iA : ∀ v, mA (mA v) = v)
    (hmB : ∀ v ∈ XB, mB v ∈ XB ∧ G.Adj v (mB v)) (iB : ∀ v, mB (mB v) = v) {a b : V}
    (hout : ∀ v, v ∉ XA → v ∉ XB →
      (v = a ∨ v = b) ∧ a ∉ XA ∧ a ∉ XB ∧ b ∉ XA ∧ b ∉ XB ∧ a ≠ b ∧ G.Adj a b) :
    (∀ v, glueMate XA mA (glueMate XB mB (Equiv.swap a b))
        (glueMate XA mA (glueMate XB mB (Equiv.swap a b)) v) = v) ∧
      (∀ v, glueMate XA mA (glueMate XB mB (Equiv.swap a b)) v ≠ v ∧
        G.Adj v (glueMate XA mA (glueMate XB mB (Equiv.swap a b)) v)) := by
  have hsw : ∀ v, v ∉ XB → v ∉ XA → Equiv.swap a b v ∉ XB ∧ Equiv.swap a b v ∉ XA := by
    intro v h1 h2
    obtain ⟨hv, ha, ha', hb, hb', -, -⟩ := hout v h2 h1
    rcases hv with rfl | rfl
    · rw [Equiv.swap_apply_left]; exact ⟨hb', hb⟩
    · rw [Equiv.swap_apply_right]; exact ⟨ha', ha⟩
  have hinner : ∀ v, v ∉ XA → glueMate XB mB (Equiv.swap a b) v ∉ XA := by
    intro v hv
    unfold glueMate
    split_ifs with h
    · exact disjoint_right.mp hd (hmB v h).1
    · exact (hsw v h hv).2
  refine ⟨fun v => glueMate_invol (fun v hv => (hmA v hv).1) hinner (fun v _ => iA v)
    (fun v hv => ?_) v, fun v => ?_⟩
  · unfold glueMate
    by_cases h : v ∈ XB
    · rw [if_pos h, if_pos (hmB v h).1, iB v]
    · rw [if_neg h, if_neg (hsw v h hv).1]
      exact Equiv.swap_apply_self _ _ _
  · unfold glueMate
    by_cases hA : v ∈ XA
    · rw [if_pos hA]
      exact ⟨fun h => G.irrefl (h ▸ (hmA v hA).2), (hmA v hA).2⟩
    · rw [if_neg hA]
      by_cases hB : v ∈ XB
      · rw [if_pos hB]
        exact ⟨fun h => G.irrefl (h ▸ (hmB v hB).2), (hmB v hB).2⟩
      · rw [if_neg hB]
        obtain ⟨hv, -, -, -, -, hab, hadj⟩ := hout v hA hB
        rcases hv with rfl | rfl
        · rw [Equiv.swap_apply_left]; exact ⟨hab.symm, hadj⟩
        · rw [Equiv.swap_apply_right]; exact ⟨hab, hadj.symm⟩

end Glue

end CKLOT
