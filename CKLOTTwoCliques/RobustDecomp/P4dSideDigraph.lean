/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.P4dSide

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the oriented side of Corollary 2.9.5

`exists_side_digraph`: a side graph `Gs` whose fine clusters `C (h, a)` (cells, of size `mStyle`)
have almost complete bipartite pairs (every vertex misses at most `μ mStyle` vertices of any other
cell), rows with the slot conditions and eligible ends, and a set `Pad` of padding pairs with load
`≤ Δ` give an oriented side `D ⊆ Gs` without the padding pairs which satisfies
`RobustSideHyp d d₁ ξ ε₀`: `exists_coarse_orientation` (with `ε' = ξ/2` and profile tolerance
`ε₀/2`), `robustSideHyp_of_orientation`, then the deletion of the padding
(`isSparseDeletion_removePairs`, `RobustSideHyp.of_deletion`, which also lowers the density from
`1/2 - ξ/2` to `d`).
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
  OverfullWork.DirectedRegularPairs
open scoped Classical

universe u

set_option maxHeartbeats 4000000 in
/-- **The oriented side** for Corollary 2.9.5. -/
theorem exists_side_digraph (ξ ε₀ : ℝ) (hξ : 0 < ξ) (hξε : ξ ≤ ε₀) (hε₀1 : ε₀ ≤ 1) :
    ∃ N : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α] (Gs : SimpleGraph α) {d d₁ : ℝ}
      {T n f j jP q m mStyle r₂ r₃ r Δ : ℕ} (C : Fin (q/f) × Fin (f*j) → Finset α) (μ : ℝ)
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α)
      (Pad : Finset (α × α)),
      0 < q/f → 0 < mStyle → 0 ≤ μ → μ ≤ ξ^2/16 → μ ≤ ε₀/8 → N ≤ mStyle →
      (∀ x y, x ≠ y → Disjoint (C x) (C y)) → (∀ x, #(C x) = mStyle) → (∀ v, ∃ x, v ∈ C x) →
      (∀ x y, x ≠ y → ∀ v ∈ C y, (1-μ)*mStyle ≤ (neighboursIn Gs (C x) v:ℝ)) →
      Fintype.card α = n*m → m = (q/f)*mStyle → T ≤ Fintype.card α →
      (∀ k c c', c ≠ c' → (rows c k).1 ≠ (rows c' k).1 ∧ (rows c k).2 ≠ (rows c' k).2) →
      (∀ c k, (rows c k).1 ≠ (rows c k).2) →
      (∀ c k k', k ≠ k' → Disjoint (pairEnds (rows c k)) (pairEnds (rows c k'))) →
      (∀ b k,
        (rows (Sum.inl b) k).1 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
          (fun t => C (b.2.1, intervalPosition b.2.2 t)) ∧
        (rows (Sum.inl b) k).2 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
          (fun t => C (b.2.1, intervalPosition b.2.2 t))) →
      (∀ b k,
        (rows (Sum.inr b) k).1 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
          (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t)))) ∧
        (rows (Sum.inr b) k).2 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
          (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t))))) →
      (∀ a, #(Pad.filter fun x => a ∈ pairEnds x) ≤ Δ) →
      d*m + Δ ≤ (1/2 - ξ/2)*m → 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m → 2*(Δ:ℝ) ≤ (ε₀/2)*ε₀*m →
      (Δ:ℝ)*(ε₀/2+((q/f : ℕ):ℝ)) ≤ (ε₀/2)*ε₀*m →
      ∃ D : Digraph α,
        RobustSideHyp d d₁ ξ ε₀ (T := T) (n := n) (f := f) (j := j) (jP := jP) (q := q)
          (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) D
          (fun i => coarseCl C (finCongr hi i)) C hi hiP hj hjP rows ∧
        (∀ u v, D.Adj u v → Gs.Adj u v) ∧ (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧
        (∀ x ∈ Pad, ¬ D.Adj x.1 x.2 ∧ ¬ D.Adj x.2 x.1) := by
  have hξ2 : 0 < ξ/2 := by positivity
  have hε₀ : 0 < ε₀ := hξ.trans_le hξε
  obtain ⟨N, hN⟩ := exists_coarse_orientation.{u} (ξ/2) hξ2 (by linarith) (ε₀/2) (by positivity)
    (by linarith)
  refine ⟨N, ?_⟩
  intro α _ _ Gs d d₁ T n f j jP q m mStyle r₂ r₃ r Δ C μ hi hiP hj hjP rows Pad hq hmS hμ0 hμξ hμε
    hNm hdis hsize hcover hmiss hcard hm hTle hslot hdiff hends heligC heligP hload hd hξc hεc hpc
  obtain ⟨D, hArc, hAnti, -, hReg, hProf⟩ := hN Gs C μ hq hμ0
    (by have e : (ξ/2)^2/4 = ξ^2/16 := by ring
        linarith) (by linarith) hNm
    hdis hsize (fun x y hxy v hv => by convert hmiss x y hxy v hv)
  have hS := robustSideHyp_of_orientation (d₁ := d₁) (T := T) (r₂ := r₂) (r₃ := r₃) (r := r)
    (m := m) D C hi hiP hj hjP rows hξ2.le (by linarith)
    (fun u v h => (hArc u v h).2) hReg hProf hcard hTle hcover hdis hsize hm hslot hdiff hends
    heligC heligP
  have hm0 : 0 < m := by rw [hm]; positivity
  refine ⟨removePairs D Pad, ?_, fun u v h => (hArc u v h.1).1,
    fun u v h => hAnti u v ⟨h.1.1, h.2.1⟩, fun x hx => ⟨fun h => h.2.1 hx, fun h => h.2.2 hx⟩⟩
  exact RobustSideHyp.of_deletion hS (isSparseDeletion_removePairs D Pad hload) hm0 hq hd
    (by linarith) hξ (by linarith) (by rw [show ξ - ξ/2 = ξ/2 by ring]; exact hξc)
    (by positivity) (by linarith) hε₀ hε₀1 (by rw [show ε₀ - ε₀/2 = ε₀/2 by ring]; exact hεc)
    (by rw [show ε₀ - ε₀/2 = ε₀/2 by ring]; exact hpc)

end CKLOT
