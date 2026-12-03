/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.AssemblyTransfer
public import OverfullWork.MergeReservePacking

@[expose] public section

/-!
# Decoding a Hamilton decomposition of the encoded host

A family of edge-disjoint Hamilton cycles `σ c` of `α ⊕ Fin T` covering `ordinaryLift H ⊔ RB`,
the cycle `c` containing the exceptional arcs of the row `π c`, contracts to Hamilton cycles
`τ c` of `α`: `τ c` sends the starts of its row to the corresponding ends, its other arcs are
ordinary arcs, ordinary arcs of distinct cycles are distinct, and together they are exactly
`H ⊔ Rob`, where `Rob` is the ordinary part of `RB`.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {T M : ℕ} {ι : Type*}

theorem decode_decomposition (rows : ι → Fin T → α × α) (H : Digraph α)
    (RB : Digraph (α ⊕ Fin T)) (σ : Fin M → Equiv.Perm (α ⊕ Fin T)) (π : Fin M → ι)
    (hU : matchingUnion σ = ordinaryLift H ⊔ RB)
    (hCyc : ∀ c, HasSpanningCycle (fun x y => σ c x = y))
    (hDis : ∀ c c', c ≠ c' → ∀ v, σ c v ≠ σ c' v)
    (hRow : ∀ c x y, (rowArcs (rows (π c))).Adj x y → σ c x = y) :
    let Rob := pullDirectedPair Function.Embedding.inl Function.Embedding.inl RB
    ∃ τ : Fin M → Equiv.Perm α, (∀ c x y, (τ c).SameCycle x y) ∧
      (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
      (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
        τ c x ≠ τ c' x) ∧
      ∀ x y, (H ⊔ Rob).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y := by
  intro Rob
  choose τ hτ hstart hstep using
    fun c => decode_row_cycle (σ c) (hCyc c) (rows (π c)) (hRow c)
  have hStart (c : Fin M) (k : Fin T) :
      σ c (Sum.inl (rows (π c) k).1) = Sum.inr k :=
    hRow c _ _ ((rowArcs_inr.1).mpr rfl)
  have hOrd (c : Fin M) (x : α) (hx : ∀ k, (rows (π c) k).1 ≠ x) :
      σ c (Sum.inl x) = Sum.inl (τ c x) := by
    rcases hstep c x with h | ⟨k,hk,-⟩
    · exact h
    · exact absurd hk.symm (hx k)
  have hAdj (u v : α ⊕ Fin T) : (matchingUnion σ).Adj u v ↔ (ordinaryLift H ⊔ RB).Adj u v := by
    rw [hU]
  refine ⟨τ,hτ,hstart,?_,?_⟩
  · intro c c' x hcc hx hx' he
    apply hDis c c' hcc (Sum.inl x)
    rw [hOrd c x hx,hOrd c' x hx',he]
  · intro x y
    constructor
    · intro hxy
      have h : (ordinaryLift H ⊔ RB).Adj (Sum.inl x) (Sum.inl y) := by
        rcases hxy with hH | hR
        · exact Or.inl ((ordinaryLift_inl_inl H x y).mpr hH)
        · exact Or.inr hR
      obtain ⟨c,hc⟩ := (hAdj _ _).mpr h
      have hx : ∀ k, (rows (π c) k).1 ≠ x := by
        intro k hk
        rw [←hk,hStart c k] at hc
        exact Sum.inr_ne_inl hc
      refine ⟨c,hx,?_⟩
      rw [hOrd c x hx] at hc
      exact Sum.inl_injective hc
    · rintro ⟨c,hx,rfl⟩
      have h := (hAdj (Sum.inl x) (Sum.inl (τ c x))).mp ⟨c,hOrd c x hx⟩
      rcases h with hH | hR
      · exact Or.inl ((ordinaryLift_inl_inl H x _).mp hH)
      · exact Or.inr hR

end CKLOT
