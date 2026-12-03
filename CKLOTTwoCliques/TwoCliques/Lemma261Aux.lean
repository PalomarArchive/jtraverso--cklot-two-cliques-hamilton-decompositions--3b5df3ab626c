/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma261J0
public import CKLOTTwoCliques.TwoCliques.Seq261
public import CKLOTTwoCliques.TwoCliques.Match261

/-!
# Lemma 2.6.1: auxiliary facts for the assembly

* `remJ0`: the graph `G' = G - J₀`;
* the chosen edges `f_s, f'_s` of a sequence of good choices (`Choice261`) are pairwise distinct
  (`sel_injOn`), so they are `2M` pairs, of which at least `M` touch `w₁` (resp. `w₂`) when
  `d(w₁) ≥ 2N` (resp. `d(w₂) ≥ 2N`);
* `card_nbrs_inner`: a vertex of `V₀` has exactly two neighbours in an exceptional system;
* `cross_of_mem_edges`: the only `A'B'`-pairs among the edges of the systems of `Seq261` are the
  chosen edges.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G - J₀` for an involution `j₀` (the edges `v j₀(v)` removed). -/
def remJ0 (G : SimpleGraph V) (j₀ : V → V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ j₀ u ≠ v ∧ j₀ v ≠ u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem remJ0_adj (G : SimpleGraph V) (j₀ : V → V) {u v : V} :
    (remJ0 G j₀).Adj u v ↔ G.Adj u v ∧ j₀ u ≠ v ∧ j₀ v ≠ u := Iff.rfl

theorem neighboursIn_remJ0 (G : SimpleGraph V) [DecidableRel G.Adj] (j₀ : V → V)
    (hinv : ∀ v, j₀ (j₀ v) = v) (X : Finset V) (v : V) :
    neighboursIn G X v ≤ neighboursIn (remJ0 G j₀) X v + 1 := by
  unfold neighboursIn
  have hsub : (G.neighborFinset v).filter (· ∈ X) ⊆
      ((remJ0 G j₀).neighborFinset v).filter (· ∈ X) ∪ {j₀ v} := by
    intro w hw
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
    by_cases h : j₀ v = w
    · exact mem_union_right _ (mem_singleton.mpr h.symm)
    · refine mem_union_left _ (mem_filter.mpr ⟨?_, hw.2⟩)
      rw [SimpleGraph.mem_neighborFinset, remJ0_adj]
      exact ⟨hw.1, h, fun h' => h (by rw [← h', hinv])⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_singleton] at this
  exact this

theorem mem_pairs_remJ0 (G : SimpleGraph V) [DecidableRel G.Adj] (j₀ : V → V)
    (hinv : ∀ v, j₀ (j₀ v) = v) (S T : Finset V) (p : V × V) :
    p ∈ pairs (remJ0 G j₀) S T ↔ p ∈ pairs G S T ∧ j₀ p.1 ≠ p.2 := by
  rw [mem_pairs_iff, mem_pairs_iff, remJ0_adj]
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4, fun h => h4 (by rw [← h, hinv])⟩

theorem pairs_remJ0 (G : SimpleGraph V) [DecidableRel G.Adj] (j₀ : V → V)
    (hinv : ∀ v, j₀ (j₀ v) = v) (S T : Finset V) :
    pairs (remJ0 G j₀) S T = (pairs G S T).filter fun p => j₀ p.1 ≠ p.2 := by
  ext p
  rw [mem_pairs_remJ0 G j₀ hinv, mem_filter]

omit [Fintype V] [DecidableEq V] in
theorem mem_crossPair_some {x : (V × V) × (V × V)} {e : Sym2 V} :
    e ∈ crossPair (some x) ↔ e = s(x.1.1, x.1.2) ∨ e = s(x.2.1, x.2.2) := by
  obtain ⟨⟨a, b⟩, a', b'⟩ := x
  simp [crossPair]

/-- Ordered pairs from `S` to `T` with the same underlying edge are equal. -/
theorem pair_eq_of_sym2 {S T : Finset V} (hST : Disjoint S T) {p q : V × V} (hp1 : p.1 ∈ S)
    (hp2 : p.2 ∈ T) (hq1 : q.1 ∈ S) (h : s(p.1, p.2) = s(q.1, q.2)) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (h2 ▸ hq1) (disjoint_right.mp hST hp2)

section Choices

variable {E : Finset (V × V)} {mate : ℕ → V → V} {w₁ w₂ : V} {N M : ℕ}
  {f : ℕ → (V × V) × (V × V)}

/-- The `b`-th chosen edge of step `s` (`f_s` for `false`, `f'_s` for `true`). -/
def sel (x : (V × V) × (V × V)) (b : Bool) : V × V := if b then x.2 else x.1

theorem sel_mem_usedE {s t : ℕ} (h : s < t) (b : Bool) : sel (f s) b ∈ usedE f t := by
  rw [mem_usedE]
  refine ⟨s, h, ?_⟩
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem GoodChoice.sel_mem {s : ℕ} (hg : GoodChoice E mate w₁ w₂ N f s) (b : Bool) :
    sel (f s) b ∈ E ∧ sel (f s) b ∉ usedE f s := by
  cases b
  · exact hg.mem₁
  · exact hg.mem₂

theorem GoodChoice.fst_ne_snd {s : ℕ} (hg : GoodChoice E mate w₁ w₂ N f s) :
    (f s).1 ≠ (f s).2 := by
  intro h
  apply hg.sep₁
  rw [← h, mem_comp]
  exact .inl rfl

theorem sel_injOn (hg : ∀ s < M, GoodChoice E mate w₁ w₂ N f s) :
    Set.InjOn (fun x : ℕ × Bool => sel (f x.1) x.2) ↑(range M ×ˢ (univ : Finset Bool)) := by
  rintro ⟨s, b⟩ hs ⟨t, c⟩ ht h
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range, coe_univ, Set.mem_univ,
    and_true] at hs ht
  simp only at h
  rcases lt_trichotomy s t with hst | rfl | hst
  · exact (((hg t ht).sel_mem c).2 (h ▸ sel_mem_usedE hst b)).elim
  · have hne := (hg s hs).fst_ne_snd
    cases b <;> cases c
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl
  · exact (((hg s hs).sel_mem b).2 (h ▸ sel_mem_usedE hst c)).elim

/-- The set of the chosen edges of the first `M` steps. -/
def chosen (f : ℕ → (V × V) × (V × V)) (M : ℕ) : Finset (V × V) :=
  (range M ×ˢ (univ : Finset Bool)).image fun x => sel (f x.1) x.2

theorem card_chosen (hg : ∀ s < M, GoodChoice E mate w₁ w₂ N f s) : #(chosen f M) = 2 * M := by
  rw [chosen, card_image_of_injOn (sel_injOn hg), card_product, card_range, card_univ,
    Fintype.card_bool, mul_comm]

theorem chosen_subset (hg : ∀ s < M, GoodChoice E mate w₁ w₂ N f s) : chosen f M ⊆ E := by
  intro p hp
  obtain ⟨⟨s, b⟩, hs, rfl⟩ := mem_image.mp hp
  simp only [mem_product, mem_range, mem_univ, and_true] at hs
  exact ((hg s hs).sel_mem b).1

theorem mem_chosen {p : V × V} : p ∈ chosen f M ↔ ∃ s < M, p = (f s).1 ∨ p = (f s).2 := by
  simp only [chosen, mem_image, mem_product, mem_range, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨s, b, hs, rfl⟩
    refine ⟨s, hs, ?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨s, false, hs, rfl⟩
    · exact ⟨s, true, hs, rfl⟩

/-- The second edges touch `w₁` if `d(w₁) ≥ 2N`: at least `M` chosen pairs at `w₁`. -/
theorem le_edeg_chosen_w₁ (hg : ∀ s < M, GoodChoice E mate w₁ w₂ N f s)
    (h : 2 * N ≤ edeg E w₁) : M ≤ edeg (chosen f M) w₁ := by
  have hsub : (range M).image (fun s => (f s).2) ⊆ (chosen f M).filter fun p => Touches p w₁ := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    rw [mem_range] at hs
    exact mem_filter.mpr ⟨mem_chosen.mpr ⟨s, hs, .inr rfl⟩, (hg s hs).prop₂ h⟩
  have hinj : Set.InjOn (fun s => (f s).2) ↑(range M) := by
    intro s hs t ht hst
    have hm1 : ((s, true) : ℕ × Bool) ∈ (↑(range M ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simpa using hs
    have hm2 : ((t, true) : ℕ × Bool) ∈ (↑(range M ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simpa using ht
    have := sel_injOn hg hm1 hm2 hst
    exact congrArg Prod.fst this
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  exact this

/-- The first edges touch `w₂` if `d(w₂) ≥ 2N` and `w₁w₂ ∉ M_0`. -/
theorem le_edeg_chosen_w₂ (hg : ∀ s < M, GoodChoice E mate w₁ w₂ N f s)
    (h : 2 * N ≤ edeg E w₂) (h0 : mate 0 w₁ ≠ w₂) : M ≤ edeg (chosen f M) w₂ := by
  have hsub : (range M).image (fun s => (f s).1) ⊆ (chosen f M).filter fun p => Touches p w₂ := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    rw [mem_range] at hs
    exact mem_filter.mpr ⟨mem_chosen.mpr ⟨s, hs, .inl rfl⟩, (hg s hs).prop₃ h (.inr h0)⟩
  have hinj : Set.InjOn (fun s => (f s).1) ↑(range M) := by
    intro s hs t ht hst
    have hm1 : ((s, false) : ℕ × Bool) ∈ (↑(range M ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simpa using hs
    have hm2 : ((t, false) : ℕ × Bool) ∈ (↑(range M ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simpa using ht
    have := sel_injOn hg hm1 hm2 hst
    exact congrArg Prod.fst this
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  exact this

end Choices

section Inner

omit [Fintype V] in
theorem infix_three (src tgt v : V) (inner : List V) (hv : v ∈ inner) :
    ∃ x y, [x, v, y] <:+: (src :: (inner ++ [tgt])) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  obtain ⟨x, l₁', hx⟩ : ∃ x l₁', src :: l₁ = l₁' ++ [x] :=
    ⟨(src :: l₁).getLast (List.cons_ne_nil _ _), (src :: l₁).dropLast,
      (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
  obtain ⟨y, l₂', hy⟩ : ∃ y l₂', l₂ ++ [tgt] = y :: l₂' := by
    rcases l₂ with _ | ⟨y, l⟩
    · exact ⟨tgt, [], rfl⟩
    · exact ⟨y, l ++ [tgt], rfl⟩
  refine ⟨x, y, l₁', l₂', ?_⟩
  have : src :: (l₁ ++ v :: l₂ ++ [tgt]) = (src :: l₁) ++ v :: (l₂ ++ [tgt]) := by simp
  rw [this, hx, hy]
  simp

omit [Fintype V] in
theorem ne_of_nodup_infix {x v y : V} {l : List V} (h : [x, v, y] <:+: l) (hl : l.Nodup) :
    x ≠ y ∧ x ≠ v ∧ v ≠ y := by
  have h3 : [x, v, y].Nodup := List.Nodup.sublist h.sublist hl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp at h3

/-- A vertex of `V₀` has exactly two neighbours along an exceptional cover. -/
theorem card_nbrs_inner {A A₀ B B₀ : Finset V} {J : ExcSys V} (hJ : IsExcCover A A₀ B B₀ J)
    {v : V} (hv : v ∈ A₀ ∪ B₀) : #(univ.filter fun w => s(v, w) ∈ J.edges) = 2 := by
  refine le_antisymm (ExcSys.card_nbrs_le hJ.nodup v) ?_
  obtain ⟨q, hq, hvq⟩ := hJ.cover v hv
  obtain ⟨x, y, hxy⟩ := infix_three q.src q.tgt v q.inner hvq
  have hnd : q.toList.Nodup := by
    have := hJ.nodup
    unfold ExcSys.verts at this
    exact (List.nodup_flatten.mp this).1 _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  obtain ⟨hne, -, -⟩ := ne_of_nodup_infix hxy hnd
  have hx : s(v, x) ∈ J.edges := ExcSys.mem_edges.mpr ⟨q, hq, by
    rw [Sym2.eq_swap]; exact mem_pathEdges_of_infix hxy (by simp [pathEdges])⟩
  have hy : s(v, y) ∈ J.edges := ExcSys.mem_edges.mpr ⟨q, hq,
    mem_pathEdges_of_infix hxy (by simp [pathEdges])⟩
  have hsub : ({x, y} : Finset V) ⊆ univ.filter fun w => s(v, w) ∈ J.edges := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_filter.mpr ⟨mem_univ _, hx⟩
    · rw [mem_singleton.mp hw]; exact mem_filter.mpr ⟨mem_univ _, hy⟩
  have := card_le_card hsub
  rwa [card_pair hne] at this

/-- An edge of a system whose paths follow `R` is an `R`-edge. -/
theorem exists_adj_of_mem_edges {R : V → V → Prop} {J : ExcSys V}
    (hl : ∀ q ∈ J.paths, Link R q.src q.inner q.tgt) {e : Sym2 V} (he : e ∈ J.edges) :
    ∃ x y, R x y ∧ e = s(x, y) := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  obtain ⟨x, y, h, rfl, -, -⟩ := exists_of_mem_pathEdges (hl q hq) he
  exact ⟨x, y, h, rfl⟩

end Inner

end CKLOT
