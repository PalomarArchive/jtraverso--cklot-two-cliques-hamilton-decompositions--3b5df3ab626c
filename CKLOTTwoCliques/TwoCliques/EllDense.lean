/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllOrdered

/-!
# Edge-disjoint consistent side cycles on a dense side (Lemma 2.6.2, one side, any `ℓ`)

`exists_dense_ordered_side_cycles`: as `DenseHamDecomp.exists_dense_side_cycles`, but the `s`-th
Hamilton cycle on `A` also visits the tails of its first `o s` fictive arcs in their order (a
cyclic enumeration `T s` of the cycle contains them as a sublist), as required by
`exists_ham_of_side_cycles_ell`. The cycles are built one after the other in `G` minus the real
arcs of the previous cycles (`removeArcs`), by `exists_ordered_side_cycle_through_matching` when
`o s > 0` and by `exists_side_cycle_through_matching` otherwise.
-/

@[expose] public section

namespace CKLOT

open Finset DenseHamDecomp
open scoped Classical

universe u

/-- `exists_ordered_side_cycle_through_matching` with `o ≥ 1` ordered arcs. -/
theorem exists_ordered_side_cycle_through_matching' :
    ∃ N : ℕ, ∀ {V : Type u} (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (3 / 4 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ (k : ℕ) (M : Fin k → V × V), (k : ℝ) ≤ (1 / 4000 : ℝ) ^ 4 * #A →
      ∀ (hS : ∀ j, (M j).1 ∈ A ∧ (M j).2 ∈ A),
        Function.Injective (fun j => (M j).1) → Function.Injective (fun j => (M j).2) →
        (∀ i j, (M i).1 ≠ (M j).2) →
      ∀ (o : ℕ) (ho : o ≤ k), 0 < o →
      ∃ σ : Equiv.Perm A, (∀ x y, σ.SameCycle x y) ∧
        (∀ j, (σ ⟨_, (hS j).1⟩ : V) = (M j).2) ∧
        (∀ u : A, (∀ j, (M j).1 ≠ u) → G.Adj u (σ u)) ∧
        ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A) ∧
          CycChain (fun x y => ∃ hx : x ∈ A, (σ ⟨x, hx⟩ : V) = y) T ∧
          (List.ofFn fun j : Fin o => (M (Fin.castLE ho j)).1).Sublist T := by
  obtain ⟨N, hN⟩ := exists_ordered_side_cycle_through_matching.{u}
  refine ⟨N, fun {V} A G hA hdeg k M hk hS h1 h2 hab o ho hpos => ?_⟩
  obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
  exact hN A G hA hdeg k M hk hS h1 h2 hab o' ho

/-- **Lemma 2.6.2 (one side), consistent version.** Edge-disjoint Hamilton cycles on a dense side
`A`, the `s`-th containing the fictive matching `M s` (all other arcs real edges of `G`) and
visiting the tails of `M s 0, …, M s (o s - 1)` in this order, for `t ≤ |A|/40` small matchings. -/
theorem exists_dense_ordered_side_cycles :
    ∃ N : ℕ, ∀ {V : Type u} (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (4/5 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ (t : ℕ), 40 * t ≤ #A → ∀ (k : ℕ → ℕ) (M : (s : ℕ) → Fin (k s) → V × V) (o : ℕ → ℕ),
      (∀ s < t, (k s : ℝ) ≤ (1/4000 : ℝ)^4 * #A) →
      ∀ (ho : ∀ s, o s ≤ k s),
      ∀ (hS : ∀ s < t, ∀ j, (M s j).1 ∈ A ∧ (M s j).2 ∈ A),
      (∀ s < t, Function.Injective (fun j => (M s j).1)) →
      (∀ s < t, Function.Injective (fun j => (M s j).2)) →
      (∀ s < t, ∀ i j, (M s i).1 ≠ (M s j).2) →
      ∃ σ : ℕ → Equiv.Perm A, ∃ T : ℕ → List V,
        (∀ s (hs : s < t), (∀ x y, (σ s).SameCycle x y) ∧
          (∀ j, (σ s ⟨_, (hS s hs j).1⟩ : V) = (M s j).2) ∧
          (∀ u : A, (∀ j, (M s j).1 ≠ u) → G.Adj u (σ s u)) ∧
          (0 < o s → (T s).Nodup ∧ (∀ v, v ∈ T s ↔ v ∈ A) ∧
            CycChain (fun x y => ∃ hx : x ∈ A, (σ s ⟨x, hx⟩ : V) = y) (T s) ∧
            (List.ofFn fun j : Fin (o s) => (M s (Fin.castLE (ho s) j)).1).Sublist (T s))) ∧
        ∀ s < t, ∀ s' < t, s ≠ s' → ∀ u v : A, realArc M σ s u v →
          ¬ realArc M σ s' u v ∧ ¬ realArc M σ s' v u := by
  obtain ⟨N₁, hN₁⟩ := exists_side_cycle_through_matching.{u}
  obtain ⟨N₂, hN₂⟩ := exists_ordered_side_cycle_through_matching'.{u}
  refine ⟨max N₁ N₂, fun {V} A G hA hdeg t => ?_⟩
  induction t with
  | zero =>
    intro _ k M o _ ho hS _ _ _
    exact ⟨fun _ => 1, fun _ => [], fun s hs => absurd hs (Nat.not_lt_zero _),
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht k M o hk ho hS hi1 hi2 hab
    obtain ⟨σ, T, hσ, hdisj⟩ := ih (by omega) k M o (fun s hs => hk s (by omega)) ho
      (fun s hs => hS s (by omega))
      (fun s hs => hi1 s (by omega)) (fun s hs => hi2 s (by omega)) (fun s hs => hab s (by omega))
    set G' := removeArcs G A M σ t
    have hdeg' (x : A) : (3/4 : ℝ) * #A ≤ #(univ.filter fun y : A => G'.Adj x y) := by
      have h1 := card_removeArcs G A M σ t x
      have h2 := hdeg x
      have h3 : (40 * (t + 1) : ℝ) ≤ #A := by exact_mod_cast ht
      have h4 : (#(univ.filter fun y : A => G.Adj x y) : ℝ) ≤
          #(univ.filter fun y : A => G'.Adj x y) + 2 * t := by exact_mod_cast h1
      linarith
    have hkt := hk t (by omega)
    obtain ⟨τ, Tn, hτC, hτM, hτG, hTn⟩ : ∃ τ : Equiv.Perm A, ∃ Tn : List V,
        (∀ x y, τ.SameCycle x y) ∧ (∀ j, (τ ⟨_, (hS t (by omega) j).1⟩ : V) = (M t j).2) ∧
        (∀ u : A, (∀ j, (M t j).1 ≠ u) → G'.Adj u (τ u)) ∧
        (0 < o t → Tn.Nodup ∧ (∀ v, v ∈ Tn ↔ v ∈ A) ∧
          CycChain (fun x y => ∃ hx : x ∈ A, (τ ⟨x, hx⟩ : V) = y) Tn ∧
          (List.ofFn fun j : Fin (o t) => (M t (Fin.castLE (ho t) j)).1).Sublist Tn) := by
      by_cases hot : 0 < o t
      · obtain ⟨τ, h1, h2, h3, Tn, h4⟩ := hN₂ A G' ((le_max_right _ _).trans hA) hdeg' (k t)
          (M t) hkt (hS t (by omega)) (hi1 t (by omega)) (hi2 t (by omega)) (hab t (by omega))
          (o t) (ho t) hot
        exact ⟨τ, Tn, h1, h2, h3, fun _ => h4⟩
      · have hkt' : (k t : ℝ) ≤ (1/1000 : ℝ)^4 * #A :=
          hkt.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
        obtain ⟨τ, h1, h2, h3⟩ := hN₁ A G' ((le_max_left _ _).trans hA)
          hdeg' (k t) (M t) hkt'
          (hS t (by omega)) (hi1 t (by omega)) (hi2 t (by omega)) (hab t (by omega))
        exact ⟨τ, [], h1, h2, h3, fun h => absurd h hot⟩
    let σ' : ℕ → Equiv.Perm A := fun s => if s = t then τ else σ s
    let T' : ℕ → List V := fun s => if s = t then Tn else T s
    have hσ't : σ' t = τ := by simp [σ']
    have hT't : T' t = Tn := by simp [T']
    have hσ's (s : ℕ) (hs : s < t) : σ' s = σ s := by simp [σ', show s ≠ t by omega]
    have hT's (s : ℕ) (hs : s < t) : T' s = T s := by simp [T', show s ≠ t by omega]
    have hreal (s : ℕ) (hs : s < t) (u v : A) : realArc M σ' s u v ↔ realArc M σ s u v := by
      unfold realArc
      rw [hσ's s hs]
    -- the new cycle avoids the old real arcs
    have hnew (s : ℕ) (hs : s < t) (u v : A) (h : realArc M σ' t u v) :
        ¬ realArc M σ' s u v ∧ ¬ realArc M σ' s v u := by
      rw [hreal s hs, hreal s hs]
      have hG := hτG u h.1
      rw [← hσ't, h.2] at hG
      refine ⟨fun h' => hG.2 ⟨s, hs, u.2, v.2, Or.inl h'⟩,
        fun h' => hG.2 ⟨s, hs, u.2, v.2, Or.inr h'⟩⟩
    refine ⟨σ', T', fun s hs => ?_, fun s hs s' hs' hss u v h => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · rw [hσ's s hs, hT's s hs]
        exact hσ s hs
      · rw [hσ't, hT't]
        exact ⟨hτC, hτM, fun u hu => (hτG u hu).1, hTn⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | rfl
        · rw [hreal s hs] at h
          rw [hreal s' hs', hreal s' hs']
          exact hdisj s hs s' hs' hss u v h
        · exact ⟨fun h' => (hnew s hs u v h').1 h, fun h' => (hnew s hs v u h').2 h⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | rfl
        · exact hnew s' hs' u v h
        · exact absurd rfl hss

end CKLOT
