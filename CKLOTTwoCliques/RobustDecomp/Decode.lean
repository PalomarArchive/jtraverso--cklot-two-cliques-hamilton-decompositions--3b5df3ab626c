/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.RobustHamiltonDecomposition
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

/-!
# Decoding Hamilton cycles through dummy exceptional vertices

A fictive arc `a → b` of CKLOT is encoded as `a → z → b` through a dummy exceptional vertex
`z ∈ Fin T`. A Hamilton cycle `σ` of `α ⊕ Fin T` in which every dummy is followed by an ordinary
vertex contracts to a Hamilton cycle `τ` of `α`: `τ x` is the next ordinary vertex after `x`.
-/

namespace CKLOT

open OverfullWork.DirectedRobustExpansion

variable {V : Type*}

theorem sameCycle_of_isChain (σ : Equiv.Perm V) :
    ∀ (L : List V) (a : V), (a :: L).IsChain (fun x y => σ x = y) → ∀ v ∈ a :: L, σ.SameCycle a v
  | [], a, _, v, hv => by
    rw [List.mem_singleton] at hv
    subst hv
    exact Equiv.Perm.SameCycle.refl σ _
  | b :: L, a, h, v, hv => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨hab,h⟩ := h
    have hstep : σ.SameCycle a b := ⟨1,by rw [zpow_one]; exact hab⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Equiv.Perm.SameCycle.refl σ v
    · exact hstep.trans (sameCycle_of_isChain σ L b h v hv)

/-- A spanning cycle of `σ` makes all vertices lie on one cycle of `σ`. -/
theorem sameCycle_of_hasSpanningCycle {σ : Equiv.Perm V}
    (h : HasSpanningCycle (fun x y => σ x = y)) (u v : V) : σ.SameCycle u v := by
  obtain ⟨L,x,-,hall,hhead,hchain⟩ := h
  obtain ⟨L',rfl⟩ : ∃ L', L = x :: L' := by
    cases L with
    | nil => simp at hhead
    | cons y L' =>
      simp only [List.head?_cons,Option.some.injEq] at hhead
      exact ⟨L',by rw [hhead]⟩
  have hx (w : V) : σ.SameCycle x w := by
    apply sameCycle_of_isChain σ (L' ++ [x]) x (by simpa using hchain)
    have := hall w
    simp only [List.mem_cons] at this ⊢
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_left _ h)
  exact (hx u).symm.trans (hx v)

/-- Contract the dummy vertices of a single-cycle permutation of `α ⊕ Fin T` in which every dummy
`k` is followed by the ordinary vertex `b k`: the next ordinary vertex defines a single-cycle
permutation `τ` of `α`. -/
theorem decode_cycle {α : Type*} [Finite α] {T : ℕ} (σ : Equiv.Perm (α ⊕ Fin T))
    (hσ : ∀ u v, σ.SameCycle u v) (b : Fin T → α) (hb : ∀ k, σ (Sum.inr k) = Sum.inl (b k)) :
    ∃ τ : Equiv.Perm α, (∀ x y, τ.SameCycle x y) ∧
      ∀ x, σ (Sum.inl x) = Sum.inl (τ x) ∨ ∃ k, σ (Sum.inl x) = Sum.inr k ∧ b k = τ x := by
  classical
  let next (x : α) : α := match σ (Sum.inl x) with
    | Sum.inl y => y
    | Sum.inr k => b k
  have hnext (x : α) : σ (Sum.inl x) = Sum.inl (next x) ∨
      ∃ k, σ (Sum.inl x) = Sum.inr k ∧ b k = next x := by
    rcases h : σ (Sum.inl x) with y | k
    · left
      simp only [next,h]
    · right
      exact ⟨k,rfl,by simp only [next,h]⟩
  have hinj : Function.Injective next := by
    intro x x' hxx
    rcases hnext x with h1 | ⟨k,h1,hk⟩ <;> rcases hnext x' with h2 | ⟨k',h2,hk'⟩
    · exact Sum.inl_injective (σ.injective (h1.trans (hxx ▸ h2.symm)))
    · exfalso
      have : σ (Sum.inl x) = σ (Sum.inr k') := by rw [h1,hb,hk',hxx]
      exact Sum.inl_ne_inr (σ.injective this)
    · exfalso
      have : σ (Sum.inl x') = σ (Sum.inr k) := by rw [h2,hb,hk,hxx]
      exact Sum.inl_ne_inr (σ.injective this)
    · have hkk : k = k' := by
        apply Sum.inr_injective
        apply σ.injective
        rw [hb,hb,hk,hk',hxx]
      subst hkk
      exact Sum.inl_injective (σ.injective (h1.trans h2.symm))
  let τ : Equiv.Perm α := Equiv.ofBijective next hinj.bijective_of_finite
  have hτ (x : α) : τ x = next x := rfl
  have hstep (x : α) : τ.SameCycle x (next x) := ⟨1,by rw [zpow_one,hτ]⟩
  have hpow (n : ℕ) (a : α ⊕ Fin T) : (σ ^ (n+1)) a = (σ ^ n) (σ a) := by
    rw [pow_succ,Equiv.Perm.mul_apply]
  have key : ∀ n : ℕ, ∀ x y : α, (σ ^ n) (Sum.inl x) = Sum.inl y → τ.SameCycle x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y h
      rcases n with _ | n
      · rw [pow_zero,Equiv.Perm.one_apply] at h
        exact (Sum.inl_injective h) ▸ Equiv.Perm.SameCycle.refl τ x
      rcases hnext x with h1 | ⟨k,h1,hk⟩
      · rw [hpow,h1] at h
        exact (hstep x).trans (ih n (Nat.lt_succ_self n) _ _ h)
      · rcases n with _ | n
        · rw [hpow,pow_zero,Equiv.Perm.one_apply,h1] at h
          exact absurd h Sum.inr_ne_inl
        · rw [hpow,hpow,h1,hb,hk] at h
          exact (hstep x).trans (ih n (by omega) _ _ h)
  refine ⟨τ,?_,fun x => ?_⟩
  · intro x y
    obtain ⟨n,hn⟩ := (hσ (Sum.inl x) (Sum.inl y)).exists_nat_pow_eq
    exact key n x y hn
  · rcases hnext x with h | ⟨k,h,hk⟩
    · exact Or.inl (by rw [hτ]; exact h)
    · exact Or.inr ⟨k,h,by rw [hτ]; exact hk⟩

end CKLOT
