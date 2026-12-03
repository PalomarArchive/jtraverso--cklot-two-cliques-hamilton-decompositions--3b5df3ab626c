/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.BalancedSuperregular

@[expose] public section

/-!
# Edge counts in almost complete pairs

If every vertex of `B` has at least `(1 - μ) m` neighbours in a set `A` of size `m`, then between
`X ⊆ A` and `Y ⊆ B` there are at least `|Y| (|X| - μ m)` edges.
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V]

theorem neighboursIn_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (y : V) :
    neighboursIn G X y ≤ #X := by
  unfold neighboursIn
  apply card_le_card_of_injOn id
  · intro z hz
    exact (mem_filter.mp hz).2
  · intro a _ b _ h
    exact h

/-- Missing at most `#A - d` neighbours in `A` means missing at most that many in `X ⊆ A`. -/
theorem neighboursIn_subset_lower (G : SimpleGraph V) [DecidableRel G.Adj] {X A : Finset V}
    (hXA : X ⊆ A) (y : V) :
    (#X:ℝ) - ((#A:ℝ) - neighboursIn G A y) ≤ neighboursIn G X y := by
  have hsub : (G.neighborFinset y).filter (· ∈ A) ⊆
      ((G.neighborFinset y).filter (· ∈ X)) ∪ (A \ X) := by
    intro z hz
    rw [mem_filter] at hz
    rw [mem_union,mem_filter,mem_sdiff]
    by_cases hzX : z ∈ X
    · exact Or.inl ⟨hz.1,hzX⟩
    · exact Or.inr ⟨hz.2,hzX⟩
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : #(A \ X) = #A - #X := card_sdiff_of_subset hXA
  have h3 : #X ≤ #A := card_le_card hXA
  unfold neighboursIn
  have h4 : (#((G.neighborFinset y).filter (· ∈ A)):ℝ) ≤
      #((G.neighborFinset y).filter (· ∈ X)) + ((#A:ℝ) - #X) := by
    rw [←Nat.cast_sub h3,←h2]
    exact_mod_cast h1
  linarith

/-- The undirected incidences between `X ⊆ A` and `Y`, when every vertex of `Y` misses at most
`μ m` vertices of `A` and `#A = m`. -/
theorem incidences_lower_of_missing (G : SimpleGraph V) {A X Y : Finset V} {m : ℕ} {μ : ℝ}
    (hA : #A = m) (hXA : X ⊆ A) (hY : ∀ y ∈ Y, (1-μ)*m ≤ (neighboursIn G A y:ℝ)) :
    (#Y:ℝ)*((#X:ℝ)-μ*m) ≤ (EdgeSigningWeights.incidences G X Y:ℝ) := by
  unfold EdgeSigningWeights.incidences
  push_cast
  have h := Finset.card_nsmul_le_sum Y (fun y => (neighboursIn G X y:ℝ)) ((#X:ℝ)-μ*m) (by
    intro y hy
    have h := neighboursIn_subset_lower G hXA y
    rw [hA] at h
    have := hY y hy
    linarith)
  rwa [nsmul_eq_mul] at h

theorem incidences_upper (G : SimpleGraph V) (X Y : Finset V) :
    (EdgeSigningWeights.incidences G X Y:ℝ) ≤ (#X:ℝ)*(#Y:ℝ) := by
  unfold EdgeSigningWeights.incidences
  push_cast
  have h := Finset.sum_le_card_nsmul Y (fun y => (neighboursIn G X y:ℝ)) (#X:ℝ) (by
    intro y _
    exact_mod_cast neighboursIn_le_card G X y)
  rw [nsmul_eq_mul] at h
  linarith

universe u

open OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs in
/-- If the clusters `C i` (all of size `m`) are almost completely joined in `G`, there is an
orientation of the edges between different clusters in which every directed pair of different
clusters is `ε'`-superregular with density `1/2`. -/
theorem exists_superregular_cluster_orientation (ε' : ℝ) (hε' : 0 < ε') (hε'1 : ε' ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {K m : ℕ}
      (C : Fin K → Finset V) (μ : ℝ), 0 ≤ μ → μ ≤ ε'^2/4 → N ≤ m →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) → (∀ i, #(C i) = m) →
      (∀ i j, i ≠ j → ∀ v ∈ C j, (1-μ)*m ≤ (neighboursIn G (C i) v:ℝ)) →
      ∃ D : Digraph V,
        (∀ u v, D.Adj u v → G.Adj u v ∧ ∃ i j, i ≠ j ∧ u ∈ C i ∧ v ∈ C j) ∧
        (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, G.Adj u v → D.Adj u v ∨ D.Adj v u) ∧
        ∀ i j, i ≠ j → IsSuperregularPair D ε' (1/2) (C i) (C j) := by
  have hε : 0 < ε'^3/16 := by positivity
  obtain ⟨N₀,hN₀⟩ := exists_cluster_pair_orientation.{u} (ε'^3/16) hε
  refine ⟨N₀+1,?_⟩
  intro V _ G K m C μ hμ0 hμ hNm hDis hSize hMiss
  have hm : 0 < m := by omega
  have hUnion (i j : Fin K) (hij : i ≠ j) : #(C i ∪ C j) = 2*m := by
    rw [card_union_of_disjoint (hDis i j hij),hSize,hSize]
    ring
  obtain ⟨D,hArc,hAnti,hTot,hIn,hOut,hCut⟩ := hN₀ G C hDis (fun i j hij => by
    rw [hUnion i j hij]; omega)
  refine ⟨D,hArc,hAnti,hTot,fun i j hij => ?_⟩
  have hU : (#(C i ∪ C j):ℝ) = 2*m := by rw [hUnion i j hij]; push_cast; ring
  have hη : (ε'^3/16)*(2*(m:ℝ))^2 = ε'^3/4*(m:ℝ)^2 := by ring
  have hη' : (ε'^3/16)*(2*(m:ℝ)) ≤ ε'^3/4*(m:ℝ) := by
    have : (0:ℝ) ≤ ε'^3*m := by positivity
    nlinarith
  have hsing (x : V) (T : Finset V) :
      (EdgeSigningWeights.incidences G T {x}:ℝ) = neighboursIn G T x := by
    unfold EdgeSigningWeights.incidences
    rw [sum_singleton]
  apply superregular_of_balanced hm (hSize i) (hSize j) hε' hε'1 hμ0 hμ (by positivity) le_rfl
  · intro X hX Y hY
    exact incidences_lower_of_missing G (hSize i) hX (fun y hy => hMiss i j hij y (hY hy))
  · intro X _ Y _
    exact incidences_upper G X Y
  · intro X hX Y hY
    have h := hCut i j hij X hX Y hY
    rw [hU,hη] at h
    exact h
  · intro x hx
    rw [hsing]
    refine ⟨hMiss j i hij.symm x hx,?_⟩
    rw [←hSize j]
    exact_mod_cast neighboursIn_le_card G (C j) x
  · intro y hy
    rw [hsing]
    refine ⟨hMiss i j hij y hy,?_⟩
    rw [←hSize i]
    exact_mod_cast neighboursIn_le_card G (C i) y
  · intro x hx
    have h := hOut i j hij x hx
    rw [hU] at h
    exact h.trans_le hη'
  · intro y hy
    have h := hIn i j hij y hy
    rw [hU] at h
    exact h.trans_le hη'

end CKLOT
