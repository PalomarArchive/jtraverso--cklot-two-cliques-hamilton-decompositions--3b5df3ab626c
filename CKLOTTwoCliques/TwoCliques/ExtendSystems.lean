/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import DenseHamDecomp.Robust
public import CKLOTTwoCliques.RobustDecomp.Decode
public import OverfullWork.HamiltonThroughMatching

@[expose] public section

/-!
# Extending exceptional systems: Hamilton cycles through a fictive matching (Lemma 2.6.2, core)

`exists_side_cycle_through_matching`: if every vertex of `A` has at least `(3/4)|A|` neighbours
in `A`, then for every small directed matching `M` on `A` there is a Hamilton cycle on `A` (a
permutation of `A` with a single orbit) which sends every start `(M j).1` to its end `(M j).2`
and all of whose other arcs are edges of `G`. This replaces the memoir's argument (contract a
consistent path and apply Dirac) by the registered Kühn–Osthus contraction
`exists_hamilton_through_matching` of PALOMAR-2026-11-22-000032.
-/

namespace DenseHamDecomp

open Finset OverfullWork.RobustExpansion OverfullWork.PrunedCore
open scoped Classical

universe u

/-- The induced graph on `A`, as a graph on the subtype. -/
def onSide {V : Type u} (G : SimpleGraph V) (A : Finset V) : SimpleGraph A :=
  G.comap Subtype.val

/-- The digraph on `A` with both orientations of the edges of `G[A]` and the arcs of `M`. -/
def sideDigraph {V : Type u} (G : SimpleGraph V) (A : Finset V) {k : ℕ} (M : Fin k → V × V) :
    Digraph A :=
  ⟨fun x y => G.Adj x y ∨ ∃ j, (M j).1 = x ∧ (M j).2 = y⟩

theorem sideDigraph_robust {V : Type u} (G : SimpleGraph V) (A : Finset V) {k : ℕ}
    (M : Fin k → V × V) {ν τ : ℝ} (h : IsRealRobust (onSide G A) ν τ) :
    OverfullWork.DirectedRobustExpansion.IsRealRobust (sideDigraph G A M) ν τ := by
  intro S hlo hhi
  refine (h S hlo hhi).trans ?_
  exact_mod_cast card_le_card (fun v hv => by
    simp only [realNeighbourhood, OverfullWork.DirectedRobustExpansion.realNeighbourhood,
      mem_filter, mem_univ, true_and] at hv ⊢
    refine hv.trans ?_
    rw [neighboursIn_eq_filter_card]
    exact_mod_cast card_le_card (fun u hu => by
      simp only [mem_filter] at hu ⊢
      exact ⟨hu.1, Or.inl ((onSide G A).adj_comm _ _ |>.mp hu.2)⟩))

theorem degree_onSide {V : Type u} (G : SimpleGraph V) (A : Finset V) (x : A) :
    (onSide G A).degree x = #(univ.filter fun y : A => G.Adj x y) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- **Hamilton cycle on a dense side through a small fictive matching.** -/
theorem exists_side_cycle_through_matching :
    ∃ N : ℕ, ∀ {V : Type u} (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (3/4 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ (k : ℕ) (M : Fin k → V × V), (k : ℝ) ≤ (1/1000 : ℝ)^4 * #A →
      ∀ (hS : ∀ j, (M j).1 ∈ A ∧ (M j).2 ∈ A),
        Function.Injective (fun j => (M j).1) → Function.Injective (fun j => (M j).2) →
        (∀ i j, (M i).1 ≠ (M j).2) →
      ∃ σ : Equiv.Perm A, (∀ x y, σ.SameCycle x y) ∧
        (∀ j, (σ ⟨_, (hS j).1⟩ : V) = (M j).2) ∧
        ∀ u : A, (∀ j, (M j).1 ≠ u) → G.Adj u (σ u) := by
  obtain ⟨N, hN⟩ := OverfullWork.DirectedRobustExpansion.exists_hamilton_through_matching.{u}
    (1/1000) (1/100) (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, fun {V} A G hA hdeg k M hk hS hinj1 hinj2 hab => ?_⟩
  have hcard : Fintype.card A = #A := Fintype.card_coe A
  have hR : IsRealRobust (onSide G A) (1/1000) (1/100) :=
    isRealRobust_of_minDegree (ε := 1/4) (onSide G A) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun x => by
        rw [degree_onSide, hcard]
        have := hdeg x
        linarith)
  let D := sideDigraph G A M
  have hdegD (x : A) : (3/4 : ℝ) * Fintype.card A ≤
      (OverfullWork.DirectedRobustExpansion.inDegree D x : ℝ) ∧
      (3/4 : ℝ) * Fintype.card A ≤ (OverfullWork.DirectedRobustExpansion.outDegree D x : ℝ) := by
    rw [hcard]
    refine ⟨(hdeg x).trans ?_, (hdeg x).trans ?_⟩
    · unfold OverfullWork.DirectedRobustExpansion.inDegree
        OverfullWork.DirectedRobustExpansion.inNeighbours
      exact_mod_cast card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact Or.inl (G.adj_comm _ _ |>.mp hu))
    · unfold OverfullWork.DirectedRobustExpansion.outDegree
      exact_mod_cast card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact Or.inl hu)
  let a : Fin k → A := fun j => ⟨_, (hS j).2⟩
  let b : Fin k → A := fun j => ⟨_, (hS j).1⟩
  obtain ⟨σ, hσD, hσM, hσC⟩ := hN D (by rw [hcard]; exact hA)
    (sideDigraph_robust G A M hR) (fun x => (hdegD x).1) (fun x => (hdegD x).2) k
    (by rw [hcard]; exact hk) a b
    (fun i j h => hinj2 (congrArg Subtype.val h)) (fun i j h => hinj1 (congrArg Subtype.val h))
    (fun i j h => hab j i (congrArg Subtype.val h).symm) (fun i => Or.inr ⟨i, rfl, rfl⟩)
  refine ⟨σ, CKLOT.sameCycle_of_hasSpanningCycle hσC, fun j => congrArg Subtype.val (hσM j),
    fun u hu => ?_⟩
  rcases hσD u with h | ⟨j, hj, -⟩
  · exact h
  · exact (hu j hj).elim


/-- The real arcs of the `s`-th side cycle: the arcs `u → σ u` with `u` not a start of `M s`. -/
def realArc {V : Type u} {A : Finset V} {k : ℕ → ℕ} (M : (s : ℕ) → Fin (k s) → V × V)
    (σ : ℕ → Equiv.Perm A) (s : ℕ) (u v : A) : Prop :=
  (∀ j, (M s j).1 ≠ u) ∧ σ s u = v

/-- `G` minus the real arcs of the first `t` side cycles. -/
def removeArcs {V : Type u} (G : SimpleGraph V) (A : Finset V) {k : ℕ → ℕ}
    (M : (s : ℕ) → Fin (k s) → V × V) (σ : ℕ → Equiv.Perm A) (t : ℕ) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ ¬ ∃ s < t, ∃ hu : u ∈ A, ∃ hw : w ∈ A,
    (realArc M σ s ⟨u, hu⟩ ⟨w, hw⟩ ∨ realArc M σ s ⟨w, hw⟩ ⟨u, hu⟩)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨s, hs, hw, hu, h'⟩ => h.2 ⟨s, hs, hu, hw, h'.symm⟩⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

theorem card_removeArcs {V : Type u} (G : SimpleGraph V) (A : Finset V) {k : ℕ → ℕ}
    (M : (s : ℕ) → Fin (k s) → V × V) (σ : ℕ → Equiv.Perm A) (t : ℕ) (x : A) :
    #(univ.filter fun y : A => G.Adj x y) ≤
      #(univ.filter fun y : A => (removeArcs G A M σ t).Adj x y) + 2 * t := by
  set E : Finset A := (range t).image (fun s => σ s x) ∪ (range t).image (fun s => (σ s).symm x)
  have hE : #E ≤ 2 * t := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := range t) (f := fun s => σ s x)
    have h2 := card_image_le (s := range t) (f := fun s => (σ s).symm x)
    rw [card_range] at h1 h2
    omega
  have hsub : (univ.filter fun y : A => G.Adj x y) ⊆
      (univ.filter fun y : A => (removeArcs G A M σ t).Adj x y) ∪ E := by
    intro y hy
    rw [mem_filter] at hy
    rw [mem_union, mem_filter]
    by_cases h : ∃ s < t, ∃ hu : (x : V) ∈ A, ∃ hw : (y : V) ∈ A,
        (realArc M σ s ⟨x, hu⟩ ⟨y, hw⟩ ∨ realArc M σ s ⟨y, hw⟩ ⟨x, hu⟩)
    · right
      obtain ⟨s, hs, hu, hw, h' | h'⟩ := h
      · exact mem_union_left _ (mem_image.mpr ⟨s, mem_range.mpr hs, h'.2⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨s, mem_range.mpr hs, ?_⟩)
        rw [Equiv.symm_apply_eq]
        exact h'.2.symm
    · exact Or.inl ⟨mem_univ _, hy.2, h⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- **Lemma 2.6.2 (one side).** Edge-disjoint Hamilton cycles on a dense side `A`, the `s`-th
containing the fictive matching `M s` (with all its other arcs real edges of `G`), for `t ≤ |A|/40`
small matchings. -/
theorem exists_dense_side_cycles :
    ∃ N : ℕ, ∀ {V : Type u} (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (4/5 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ (t : ℕ), 40 * t ≤ #A → ∀ (k : ℕ → ℕ) (M : (s : ℕ) → Fin (k s) → V × V),
      (∀ s < t, (k s : ℝ) ≤ (1/1000 : ℝ)^4 * #A) →
      ∀ (hS : ∀ s < t, ∀ j, (M s j).1 ∈ A ∧ (M s j).2 ∈ A),
      (∀ s < t, Function.Injective (fun j => (M s j).1)) →
      (∀ s < t, Function.Injective (fun j => (M s j).2)) →
      (∀ s < t, ∀ i j, (M s i).1 ≠ (M s j).2) →
      ∃ σ : ℕ → Equiv.Perm A, (∀ s (hs : s < t), (∀ x y, (σ s).SameCycle x y) ∧
          (∀ j, (σ s ⟨_, (hS s hs j).1⟩ : V) = (M s j).2) ∧
          ∀ u : A, (∀ j, (M s j).1 ≠ u) → G.Adj u (σ s u)) ∧
        ∀ s < t, ∀ s' < t, s ≠ s' → ∀ u v : A, realArc M σ s u v →
          ¬ realArc M σ s' u v ∧ ¬ realArc M σ s' v u := by
  obtain ⟨N, hN⟩ := exists_side_cycle_through_matching.{u}
  refine ⟨N, fun {V} A G hA hdeg t => ?_⟩
  induction t with
  | zero =>
    intro _ k M _ hS _ _ _
    exact ⟨fun _ => 1, fun s hs => absurd hs (Nat.not_lt_zero _),
      fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht k M hk hS hi1 hi2 hab
    obtain ⟨σ, hσ, hdisj⟩ := ih (by omega) k M (fun s hs => hk s (by omega))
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
    obtain ⟨τ, hτC, hτM, hτG⟩ := hN A G' hA hdeg' (k t) (M t) (hk t (by omega)) (hS t (by omega))
      (hi1 t (by omega)) (hi2 t (by omega)) (hab t (by omega))
    let σ' : ℕ → Equiv.Perm A := fun s => if s = t then τ else σ s
    have hσ't : σ' t = τ := by simp [σ']
    have hσ's (s : ℕ) (hs : s < t) : σ' s = σ s := by simp [σ', show s ≠ t by omega]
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
    refine ⟨σ', fun s hs => ?_, fun s hs s' hs' hss u v h => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · rw [hσ's s hs]
        exact hσ s hs
      · rw [hσ't]
        exact ⟨hτC, hτM, fun u hu => (hτG u hu).1⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | rfl
        · rw [hreal s hs] at h
          rw [hreal s' hs', hreal s' hs']
          exact hdisj s hs s' hs' hss u v h
        · exact ⟨fun h' => (hnew s hs u v h').1 h, fun h' => (hnew s hs v u h').2 h⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs' | rfl
        · exact hnew s' hs' u v h
        · exact absurd rfl hss

end DenseHamDecomp
