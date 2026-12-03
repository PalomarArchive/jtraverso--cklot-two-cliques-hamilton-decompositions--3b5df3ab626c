/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.P4dOrient
public import CKLOTTwoCliques.RobustDecomp.BridgeSuperregular

@[expose] public section

/-!
# The side hypotheses of Corollary 2.9.5 from the orientation (gap G4c of `P4D_PLAN.md`)

* `robustSideHyp_of_orientation`: an orientation as produced by `exists_coarse_orientation`
  (pairs of different coarse clusters `ε'`-superregular of density `1/2`, uniform profiles in the
  cells), with the cells `C (h, a)` of size `mStyle` covering the side and rows satisfying the slot
  conditions, gives `RobustSideHyp (1/2 - ε') d₁ ε' ε₀` with coarse clusters
  `X i = coarseCl C (finCongr hi i)`.
* `isSparseDeletion_removePairs`: deleting from `D` the arcs (in both directions) of a set of pairs
  in which every vertex lies in at most `Δ` pairs is an `IsSparseDeletion` with parameter `Δ`;
  `RobustSideHyp.of_deletion` then transfers the side hypotheses to the side without the padding
  edges (as `corollary_2_9_5` requires).
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

variable {α : Type*} [Fintype α]

/-- `D` without the arcs (in both directions) of the pairs of `Pad`. -/
def removePairs (D : Digraph α) (Pad : Finset (α × α)) : Digraph α :=
  ⟨fun u v => D.Adj u v ∧ (u, v) ∉ Pad ∧ (v, u) ∉ Pad⟩

theorem isSparseDeletion_removePairs [DecidableEq α] (D : Digraph α) (Pad : Finset (α × α))
    {Δ : ℕ} (hload : ∀ a, #(Pad.filter fun c => a ∈ pairEnds c) ≤ Δ) :
    IsSparseDeletion D (removePairs D Pad) Δ := by
  refine ⟨fun u v h => h.1, fun v => ?_, fun u => ?_⟩
  · -- deleted in-arcs at `v` inject into the pairs at `v`
    let g : α → α × α := fun u => if (u, v) ∈ Pad then (u, v) else (v, u)
    refine le_trans ?_ (hload v)
    apply card_le_card_of_injOn g
    · intro u hu
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, removePairs, not_and,
        not_not] at hu
      simp only [coe_filter, Set.mem_setOf_eq, g]
      by_cases h1 : (u, v) ∈ Pad
      · rw [if_pos h1]; exact ⟨h1, mem_pairEnds.mpr (Or.inr rfl)⟩
      · rw [if_neg h1]
        have h2 : (v, u) ∈ Pad := by
          by_contra h2; exact h1 (by have := hu.2 hu.1; tauto)
        exact ⟨h2, mem_pairEnds.mpr (Or.inl rfl)⟩
    · intro u _ u' _ h
      simp only [g] at h
      split_ifs at h <;> simp_all [Prod.ext_iff]
  · let g : α → α × α := fun v => if (u, v) ∈ Pad then (u, v) else (v, u)
    refine le_trans ?_ (hload u)
    apply card_le_card_of_injOn g
    · intro v hv
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and, removePairs, not_and,
        not_not] at hv
      simp only [coe_filter, Set.mem_setOf_eq, g]
      by_cases h1 : (u, v) ∈ Pad
      · rw [if_pos h1]; exact ⟨h1, mem_pairEnds.mpr (Or.inl rfl)⟩
      · rw [if_neg h1]
        have h2 : (v, u) ∈ Pad := by
          by_contra h2; exact h1 (by have := hv.2 hv.1; tauto)
        exact ⟨h2, mem_pairEnds.mpr (Or.inr rfl)⟩
    · intro v _ v' _ h
      simp only [g] at h
      split_ifs at h <;> simp_all [Prod.ext_iff]

theorem card_coarseCl {L K s : ℕ} (C : Fin L × Fin K → Finset α)
    (hdis : ∀ x y, x ≠ y → Disjoint (C x) (C y)) (hsize : ∀ x, #(C x) = s) (a : Fin K) :
    #(coarseCl C a) = L * s := by
  rw [coarseCl, card_biUnion (fun h _ h' _ hne => hdis _ _ (by simp [hne]))]
  simp [hsize]

theorem mem_coarseCl_finCongr {L n K : ℕ} (hi : n = K) (C : Fin L × Fin K → Finset α)
    (i : Fin K) (v : α) :
    v ∈ coarseCl C (finCongr hi (finCongr hi.symm i)) ↔ v ∈ coarseCl C i := by
  simp

/-- **The side hypotheses of Corollary 2.9.5** from an orientation of `exists_coarse_orientation`
type and rows satisfying the slot conditions. -/
theorem robustSideHyp_of_orientation [DecidableEq α] {d₁ ε' ε₀ : ℝ}
    {T n f j jP q m mStyle r₂ r₃ r : ℕ} (D : Digraph α)
    (C : Fin (q/f) × Fin (f*j) → Finset α) (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j)
    (hjP : 0 < jP) (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α)
    (hε'0 : 0 ≤ ε') (hε' : ε' ≤ ε₀)
    (hArc : ∀ u v, D.Adj u v → ∃ a b, a ≠ b ∧ u ∈ coarseCl C a ∧ v ∈ coarseCl C b)
    (hReg : ∀ a b, a ≠ b → IsSuperregularPair D ε' (1/2) (coarseCl C a) (coarseCl C b))
    (hProf : ∀ x, UniformProfileCell (inProfile D) (coarseCl C x.2) (C x) (q/f) ε₀ ∧
      UniformProfileCell (outProfile D) (coarseCl C x.2) (C x) (q/f) ε₀)
    (hcard : Fintype.card α = n * m) (hTle : T ≤ Fintype.card α)
    (hcover : ∀ v, ∃ x, v ∈ C x) (hdis : ∀ x y, x ≠ y → Disjoint (C x) (C y))
    (hsize : ∀ x, #(C x) = mStyle) (hm : m = (q/f) * mStyle)
    (hslot : ∀ k c c', c ≠ c' → (rows c k).1 ≠ (rows c' k).1 ∧ (rows c k).2 ≠ (rows c' k).2)
    (hdiff : ∀ c k, (rows c k).1 ≠ (rows c k).2)
    (hends : ∀ c k k', k ≠ k' → Disjoint (pairEnds (rows c k)) (pairEnds (rows c k')))
    (heligC : ∀ b k,
      (rows (Sum.inl b) k).1 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => C (b.2.1, intervalPosition b.2.2 t)) ∧
      (rows (Sum.inl b) k).2 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => C (b.2.1, intervalPosition b.2.2 t)))
    (heligP : ∀ b k,
      (rows (Sum.inr b) k).1 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t)))) ∧
      (rows (Sum.inr b) k).2 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t))))) :
    RobustSideHyp (1/2 - ε') d₁ ε' ε₀ (T := T) (n := n) (f := f) (j := j) (jP := jP) (q := q)
      (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) D
      (fun i => coarseCl C (finCongr hi i)) C hi hiP hj hjP rows := by
  have hXdis : ∀ a b, a ≠ b → Disjoint (coarseCl C a) (coarseCl C b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨h, hh⟩ := mem_coarseCl.mp hva
    obtain ⟨h', hh'⟩ := mem_coarseCl.mp hvb
    exact Finset.disjoint_left.mp (hdis (h, a) (h', b) (by simp [hab])) hh hh'
  have hXsize : ∀ a, #(coarseCl C a) = m := by
    intro a
    rw [card_coarseCl C hdis hsize a, hm]
  refine ⟨?_, hcard, hTle, ?_, ?_, ?_, hdis, ?_, hsize, ?_, ?_, ?_, ?_, hslot, hdiff, hends,
    heligC, ?_⟩
  · intro v hv
    obtain ⟨a, b, hab, hu, hv'⟩ := hArc v v hv
    exact Finset.disjoint_left.mp (hXdis a b hab) hu hv'
  · intro v
    obtain ⟨x, hx⟩ := hcover v
    exact ⟨finCongr hi.symm x.2, (mem_coarseCl_finCongr hi C x.2 v).mpr
      (mem_coarseCl.mpr ⟨x.1, hx⟩)⟩
  · intro i i' hii'
    exact hXdis _ _ (fun h => hii' ((finCongr hi).injective h))
  · intro i
    exact hXsize _
  · intro i
    ext v
    simp only [mem_biUnion, mem_univ, true_and]
    rw [mem_coarseCl_finCongr hi C i v, mem_coarseCl]
  · intro i i' hii'
    exact (lower_and_uniform_of_superregular_half
      (hReg _ _ (fun h => hii' ((finCongr hi).injective h))) hε' le_rfl).1
  · intro i i' hii'
    have h := lower_and_uniform_of_superregular_half
      (hReg _ _ (fun h => hii' ((finCongr hi).injective h))) hε' le_rfl
    exact ⟨h.2.1, h.2.2⟩
  · intro x
    have h := (hProf x).1
    simpa using h
  · intro x
    have h := (hProf x).2
    simpa using h
  · intro b k
    exact heligP b k

end CKLOT
