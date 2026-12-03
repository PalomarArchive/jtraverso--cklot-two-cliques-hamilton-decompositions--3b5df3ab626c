/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.KuhnOsthusExceptionalFactorSequence

@[expose] public section

/-!
# Factor packings without profile conditions

The robust decomposition lemma of PALOMAR-2026-11-22-000032 takes the special factors as a
`WoundFactorPacking … σ`, whose `profiles` field asks the cells to be `σ`-uniform refinements of the
clusters. The tolerance `σ` is a free parameter of the lemma (no hypothesis constrains it), and
for `σ > 1` the uniformity condition is vacuous: it only concerns profiles with at least `σ·|P|`
vertices in the cluster `P`. So a packing can be built from the cells and the pieces alone.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

theorem profileCount_le_card {V : Type*} (X Q : Finset V) : profileCount X Q ≤ X.card := by
  unfold profileCount
  exact_mod_cast card_le_card inter_subset_left

/-- For a tolerance `ε > 1` every subcell of a cluster is a uniform profile cell. -/
theorem uniformProfileCell_of_one_lt {V J : Type*} (profiles : J → Finset V)
    {P A : Finset V} (hAP : A ⊆ P) (ℓ : ℕ) {ε : ℝ} (hε : 1 < ε) :
    UniformProfileCell profiles P A ℓ ε := by
  intro j hj
  by_cases hP : P.card = 0
  · have hPe : P = ∅ := card_eq_zero.mp hP
    have hAe : A = ∅ := subset_empty.mp (hPe ▸ hAP)
    subst hPe hAe
    simp [profileCount]
  · exfalso
    have hpos : (0:ℝ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero hP
    have h1 := profileCount_le_card P (profiles j)
    nlinarith

/-- A factor packing with tolerance `2`, built from the cells and the pieces only. -/
noncomputable def woundFactorPackingOfPieces {V : Type*} [Fintype V] {l j : ℕ}
    (G : Digraph V) (Z : Finset V) (X : Fin (l*j) → Finset V) (hj : 0 < j) (K m r : ℕ)
    (cell : Fin K × Fin (l*j) → Finset V)
    (size : ∀ i, (cell i).card = m ∧ cell i ⊆ X i.2)
    (disjoint : ∀ i i', i ≠ i' → Disjoint (cell i) (cell i'))
    (cover : ∀ i, (univ : Finset (Fin K)).biUnion (fun a => cell (a,i)) = X i)
    (factors :
      let U (a : Fin K × Fin l) := (univ : Finset (Fin j)).biUnion
        (fun i => cell (a.1,intervalPosition a.2 i))
      let S (a : Fin K × Fin l) := cell (a.1,intervalPosition a.2 ⟨0,hj⟩)
      let next := (Equiv.refl (Fin K)).prodCongr (finRotate l)
      Fin r → ∀ a, OriginalInterval G Z (U a ∪ S (next a)) (S a) (S (next a)))
    (apart : Pairwise (fun i i' => Disjoint (⨆ a, (factors i a).digraph) (⨆ a, (factors i' a).digraph)))
    (degrees : ∀ v, let d := if v ∈ Z then K*l*r else r
      inDegree (⨆ i, ⨆ a, (factors i a).digraph) v = d ∧
        outDegree (⨆ i, ⨆ a, (factors i a).digraph) v = d) :
    WoundFactorPacking G Z X hj K m r 2 where
  cell := cell
  size := size
  disjoint := disjoint
  cover := cover
  profiles i := ⟨uniformProfileCell_of_one_lt _ (size i).2 K one_lt_two,
    uniformProfileCell_of_one_lt _ (size i).2 K one_lt_two⟩
  factors := factors
  apart := apart
  degrees := degrees

@[simp] theorem woundFactorPackingOfPieces_factors {V : Type*} [Fintype V] {l j : ℕ}
    (G : Digraph V) (Z : Finset V) (X : Fin (l*j) → Finset V) (hj : 0 < j) (K m r : ℕ)
    (cell size disjoint cover factors apart degrees) :
    (woundFactorPackingOfPieces G Z X hj K m r cell size disjoint cover factors apart
      degrees).factors = factors := rfl

/-- An interval piece in a host is also a piece in every larger host. -/
def originalIntervalMono {V : Type*} [Fintype V] {G G' : Digraph V} {Z A S T : Finset V}
    (P : OriginalInterval G Z A S T) (h : G ≤ G') : OriginalInterval G' Z A S T where
  digraph := P.digraph
  le := P.le.trans h
  path_system := P.path_system
  cover := P.cover
  no_internal := P.no_internal
  slots := P.slots
  exceptional_inside := P.exceptional_inside
  exceptional_matching := P.exceptional_matching
  projection := P.projection

@[simp] theorem originalIntervalMono_digraph {V : Type*} [Fintype V] {G G' : Digraph V}
    {Z A S T : Finset V} (P : OriginalInterval G Z A S T) (h : G ≤ G') :
    (originalIntervalMono P h).digraph = P.digraph := rfl

end CKLOT
