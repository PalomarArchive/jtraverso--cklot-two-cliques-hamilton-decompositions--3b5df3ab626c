/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.CorSide

@[expose] public section

/-!
# The reduced digraphs of Corollary 2.9.5 in the two-cliques case (part of gap G4d)

In the two-cliques case all pairs of clusters are superregular, so the reduced digraphs `Rc b`
(on the `j` clusters of a chord interval) and `Rp b` (on the `jP` clusters of a parity interval)
of `RobustNumHyp` are complete digraphs without loops.

* `completeDigraph n`: the complete loopless digraph on `Fin n`;
* `completeDigraph_isRobustAt`: it is a robust `(r, t)`-outexpander whenever `r < t`;
* `completeDigraph_rob`: the field `rcRob` / `rpRob` of `RobustNumHyp` for `j ≥ 8` clusters,
  with `growth = 1`, `budget + 1 = ⌊(j-3)/4⌋`, provided `T·2(j+3) < routeCap·⌊(j-3)/4⌋`
  (e.g. `routeCap = 64 T + 1` when `j ≥ 11`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

/-- The complete loopless digraph on `Fin n`. -/
def completeDigraph (n : ℕ) : Digraph (Fin n) := ⟨fun i j => i ≠ j⟩

theorem completeDigraph_loop (n : ℕ) (i : Fin n) : ¬ (completeDigraph n).Adj i i :=
  fun h => h rfl

theorem inNeighbours_completeDigraph (n : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    #S ≤ inNeighbours (completeDigraph n) S v + 1 := by
  unfold inNeighbours
  have h : S ⊆ (S.filter fun u => (completeDigraph n).Adj u v) ∪ {v} := by
    intro u hu
    by_cases huv : u = v
    · exact mem_union_right _ (mem_singleton.mpr huv)
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, huv⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  simpa using this

theorem completeDigraph_isRobustAt {n r t : ℕ} (hrt : r < t) :
    IsRobustAt (completeDigraph n) r t := by
  intro S hS hSn
  have hall : neighbourhood (completeDigraph n) r S = univ := by
    ext v
    simp only [neighbourhood, mem_filter, mem_univ, true_and, iff_true]
    have := inNeighbours_completeDigraph n S v
    omega
  rw [hall, card_univ, Fintype.card_fin]
  have : Fintype.card (Fin n) = n := Fintype.card_fin n
  omega

theorem outDegree_completeDigraph (n : ℕ) (i : Fin n) :
    outDegree (completeDigraph n) i = n - 1 := by
  unfold outDegree
  have : (univ.filter fun w => (completeDigraph n).Adj i w) = univ.erase i := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact ne_comm
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem inDegree_completeDigraph (n : ℕ) (i : Fin n) :
    inDegree (completeDigraph n) i = n - 1 := by
  unfold inDegree inNeighbours
  have : (univ.filter fun u => (completeDigraph n).Adj u i) = univ.erase i := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]
    exact Iff.rfl
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The robustness field of `RobustNumHyp` for a complete reduced digraph. -/
theorem completeDigraph_rob {j T routeCap : ℕ} (hj : 8 ≤ j)
    (hroute : T * (2 * (j / 1 + 3)) < routeCap * ((j - 3) / 4)) :
    ∃ radius growth cutoff budget : ℕ, IsRobustAt (completeDigraph j) radius cutoff ∧
      0 < growth ∧ 2 * (budget + 1) + growth ≤ radius ∧
      (∀ i, cutoff + 2 * (budget + 1) ≤ outDegree (completeDigraph j) i) ∧
      (∀ i, cutoff ≤ inDegree (completeDigraph j) i) ∧
      T * (2 * (j / growth + 3)) < routeCap * (budget + 1) := by
  set B := (j - 3) / 4 with hB
  have hB1 : 1 ≤ B := by omega
  have hB4 : 4 * B + 3 ≤ j := by omega
  refine ⟨2 * B + 1, 1, 2 * B + 2, B - 1, completeDigraph_isRobustAt (by omega), by omega,
    by omega, fun i => ?_, fun i => ?_, ?_⟩
  · rw [outDegree_completeDigraph]; omega
  · rw [inDegree_completeDigraph]; omega
  · rw [show B - 1 + 1 = B by omega]; exact hroute

/-- A sufficient numerical condition for `completeDigraph_rob`: `routeCap ≥ 64 T + 1`. -/
theorem route_of_routeCap {j T routeCap : ℕ} (hj : 11 ≤ j) (hcap : 64 * T + 1 ≤ routeCap) :
    T * (2 * (j / 1 + 3)) < routeCap * ((j - 3) / 4) := by
  rw [Nat.div_one]
  have hB : j ≤ 8 * ((j - 3) / 4) := by omega
  have hB1 : 2 ≤ (j - 3) / 4 := by omega
  have h1 : T * (2 * (j + 3)) ≤ T * (32 * ((j - 3) / 4)) := Nat.mul_le_mul_left _ (by omega)
  have h2 : T * (32 * ((j - 3) / 4)) < (64 * T + 1) * ((j - 3) / 4) := by
    have : 0 < (j - 3) / 4 := by omega
    nlinarith
  have h3 : (64 * T + 1) * ((j - 3) / 4) ≤ routeCap * ((j - 3) / 4) :=
    Nat.mul_le_mul_right _ hcap
  omega

end CKLOT
