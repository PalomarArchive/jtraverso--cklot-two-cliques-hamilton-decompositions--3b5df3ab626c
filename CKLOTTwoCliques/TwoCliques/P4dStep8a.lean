/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dGrobDeg
public import CKLOTTwoCliques.TwoCliques.FewCross6

@[expose] public section

/-!
# P4d, Step 8: counting helpers

* `p4d_two_nbrs`: a piece (a Hamilton cycle through all vertices, or a pair of cycles on
  `A ∪ A₀` and `B ∪ B₀`) has exactly two edges at every vertex of `A ∪ B`.
* `p4d_cross_le_two`: a cycle whose edges are side edges or edges of a system `J` with
  `e_J(S, T) = 2` has at most two `ST`-pairs.
* `p4d_leftover_degree`: if the edges of `G₄` at `v` are those of the pieces (two per piece)
  and those of `H`, then `deg_H(v) = deg_{G₄}(v) − 2·#pieces`.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Two edges per piece** at a side vertex. -/
theorem p4d_two_nbrs {A A₀ B B₀ : Finset V} (hAB : Disjoint A B) (hA0 : Disjoint A (A₀ ∪ B₀))
    (hB0 : Disjoint B (A₀ ∪ B₀)) (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B) {ham : Prop}
    {T TA TB : List V} {E : V → V → Prop}
    (hT : ham → T.Nodup ∧ ∀ v, v ∈ T)
    (hTAB : ¬ ham → TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧ TB.Nodup ∧
      (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀))
    (hEh : ham → ∀ u v, E u v ↔ CycAdj T u v)
    (hEm : ¬ ham → ∀ u v, E u v ↔ CycAdj TA u v ∨ CycAdj TB u v)
    {v : V} (hv : v ∈ A ∪ B) : #(univ.filter (E v)) = 2 := by
  by_cases h1 : ham
  · obtain ⟨hnd, hmem⟩ := hT h1
    have hlen : 3 ≤ T.length := p4d_three_le_length hA3 fun x _ => hmem x
    rw [show univ.filter (E v) = univ.filter (CycAdj T v) by
      ext u; simp [hEh h1]]
    exact card_filter_cycAdj hnd hlen (hmem v)
  · obtain ⟨hndA, hmemA, hndB, hmemB⟩ := hTAB h1
    rcases mem_union.mp hv with hvA | hvB
    · have hvT : v ∈ TA := (hmemA v).mpr (mem_union_left _ hvA)
      have hvT' : v ∉ TB := by
        rw [hmemB v, mem_union]
        rintro (h | h)
        · exact disjoint_left.mp hAB hvA h
        · exact disjoint_left.mp hA0 hvA (mem_union_right _ h)
      have hlen : 3 ≤ TA.length :=
        p4d_three_le_length hA3 fun x hx => (hmemA x).mpr (mem_union_left _ hx)
      rw [show univ.filter (E v) = univ.filter (CycAdj TA v) by
        ext u
        simp only [mem_filter, mem_univ, true_and, hEm h1]
        exact ⟨fun h => h.resolve_right fun h' => hvT' (cycAdj_mem_left h'), Or.inl⟩]
      exact card_filter_cycAdj hndA hlen hvT
    · have hvT : v ∈ TB := (hmemB v).mpr (mem_union_left _ hvB)
      have hvT' : v ∉ TA := by
        rw [hmemA v, mem_union]
        rintro (h | h)
        · exact disjoint_left.mp hAB h hvB
        · exact disjoint_left.mp hB0 hvB (mem_union_left _ h)
      have hlen : 3 ≤ TB.length :=
        p4d_three_le_length hB3 fun x hx => (hmemB x).mpr (mem_union_left _ hx)
      rw [show univ.filter (E v) = univ.filter (CycAdj TB v) by
        ext u
        simp only [mem_filter, mem_univ, true_and, hEm h1]
        exact ⟨fun h => h.resolve_left fun h' => hvT' (cycAdj_mem_left h'), Or.inr⟩]
      exact card_filter_cycAdj hndB hlen hvT

/-- **At most two crossings.** -/
theorem p4d_cross_le_two (G : SimpleGraph V) [DecidableRel G.Adj] {S T A B : Finset V}
    (hST : Disjoint S T) (hAS : A ⊆ S) (hBT : B ⊆ T) {J : ExcSys V}
    (hJ : J.HasTwoCross S T) {R : V → V → Prop}
    (hR : ∀ u v, R u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ J.edges) :
    #((pairs G S T).filter fun p => R p.1 p.2) ≤ 2 := by
  obtain ⟨p, q, -, -, -, -, -, -, -, hpq⟩ := hJ
  refine (card_le_card (t := {p, q}) fun x hx => ?_).trans card_le_two
  rw [mem_filter, mem_pairs_iff] at hx
  obtain ⟨⟨hxS, hxT, -⟩, hR'⟩ := hx
  rcases hR _ _ hR' with h | h | h
  · exact absurd (hAS h.2) (disjoint_right.mp hST hxT)
  · exact absurd (hBT h.1) (disjoint_left.mp hST hxS)
  · rcases hpq _ hxS _ hxT h with h' | h'
    · rw [Prod.mk.eta] at h'; simp [h']
    · rw [Prod.mk.eta] at h'; simp [h']

/-- The number of neighbours over a family of pieces with two edges each at `v`. -/
theorem p4d_card_union_pieces {ι : Type*} [Fintype ι] (E : ι → V → V → Prop) (v : V)
    (hN : ∀ c, #(univ.filter (E c v)) = 2) (hdisj : ∀ c c' u, c ≠ c' → E c v u → ¬ E c' v u) :
    #(univ.filter fun u => ∃ c, E c v u) = 2 * Fintype.card ι := by
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun c => univ.filter (E c v) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact hdisj c c' u hne hu hu'
  have hU : (univ.filter fun u => ∃ c, E c v u) = univ.biUnion fun c => univ.filter (E c v) := by
    ext u; simp
  rw [hU, card_biUnion hpd]
  simp [hN, mul_comm]

/-- **The leftover degree.** -/
theorem p4d_leftover_degree {ι : Type*} [Fintype ι] (E : ι → V → V → Prop) (G₄ H : V → V → Prop)
    (v : V) (hN : ∀ c, #(univ.filter (E c v)) = 2)
    (hdisj : ∀ c c' u, c ≠ c' → E c v u → ¬ E c' v u)
    (hsplit : ∀ u, G₄ v u ↔ H v u ∨ ∃ c, E c v u) (hHE : ∀ u, H v u → ∀ c, ¬ E c v u) :
    #(univ.filter (G₄ v)) = #(univ.filter (H v)) + 2 * Fintype.card ι := by
  rw [← p4d_card_union_pieces E v hN hdisj, ← card_union_of_disjoint]
  · congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_union]
    exact hsplit u
  · rw [disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    obtain ⟨c, hc⟩ := hu'
    exact hHE u hu c hc

end CKLOT
