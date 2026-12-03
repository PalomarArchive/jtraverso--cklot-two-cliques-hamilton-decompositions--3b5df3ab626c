/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma263Cycles

/-!
# Lemma 2.6.3: perfect matchings and degree count

* `l263_matchings`: the two Hamilton cycles `TA t` (on `S`) and `TB t` (on `T`, the complement)
  of the `t`-th matching system, both of even length, give two perfect matchings `M (2t)`,
  `M (2t + 1)` of the whole vertex set (involutions); `M (2μ)` is `J₀` (when `d = 1`). The
  matchings are pairwise disjoint.
* `l263_card_nbrs`: the degree of a vertex in the union of edge-disjoint Hamilton cycles and
  perfect matchings.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem l263_length_eq {L : List V} (hL : L.Nodup) {X : Finset V} (h : ∀ v, v ∈ L ↔ v ∈ X) :
    L.length = #X := by
  rw [← List.toFinset_card_of_nodup hL]
  congr 1
  ext v
  rw [List.mem_toFinset, h]

/-- **Perfect matchings from the cycles of the matching systems.** -/
theorem l263_matchings {S T : Finset V} (hST : Disjoint S T) (hcov : ∀ v, v ∈ S ∨ v ∈ T)
    (TA TB : ℕ → List V) (μ d : ℕ) (j₀ : V → V) (hd : d ≤ 1)
    (hT : ∀ t < μ, (TA t).Nodup ∧ (∀ v, v ∈ TA t ↔ v ∈ S) ∧ (TB t).Nodup ∧
      (∀ v, v ∈ TB t ↔ v ∈ T))
    (hlen : 0 < μ → 3 ≤ #S ∧ 3 ≤ #T ∧ Even #S ∧ Even #T)
    (hj : 0 < d → ∀ v, j₀ (j₀ v) = v ∧ j₀ v ≠ v)
    (hX3 : ∀ t < μ, ∀ t' < μ, t ≠ t' → ∀ u v,
      mesAdj263 TA TB t u v → ¬ mesAdj263 TA TB t' u v)
    (hXj : ∀ t < μ, ∀ u v, mesAdj263 TA TB t u v → j₀ u ≠ v) :
    ∃ M : ℕ → V → V,
      (∀ k < 2 * μ + d, ∀ v, M k (M k v) = v ∧ M k v ≠ v) ∧
      (∀ k < 2 * μ + d, ∀ k' < 2 * μ + d, k ≠ k' → ∀ v, M k v ≠ M k' v) ∧
      (∀ k < 2 * μ, ∀ v, mesAdj263 TA TB (k / 2) v (M k v)) ∧
      (∀ k, 2 * μ ≤ k → M k = j₀) ∧
      (∀ t < μ, ∀ v w, mesAdj263 TA TB t v w → M (2 * t) v = w ∨ M (2 * t + 1) v = w) := by
  have hmat : ∀ (L : ℕ → List V) (X : Finset V),
      (∀ t < μ, (L t).Nodup ∧ ∀ v, v ∈ L t ↔ v ∈ X) → (0 < μ → 3 ≤ #X ∧ Even #X) →
      ∀ t, ∃ σ : ℕ → V → V, t < μ →
        ((∀ c, ∀ v ∈ L t, σ c v ∈ L t ∧ σ c (σ c v) = v ∧ σ c v ≠ v) ∧
          (∀ v ∈ L t, σ 0 v ≠ σ 1 v) ∧
          (∀ v ∈ L t, ∀ w, CycAdj (L t) v w ↔ σ 0 v = w ∨ σ 1 v = w)) := by
    intro L X hL hX t
    by_cases ht : t < μ
    · obtain ⟨h3, he⟩ := hX (by omega)
      have hl := l263_length_eq (hL t ht).1 (hL t ht).2
      obtain ⟨σ, h⟩ := l263_exists_matchings (hL t ht).1 (by omega) (by rw [hl]; exact he)
      exact ⟨σ, fun _ => h⟩
    · exact ⟨fun _ v => v, fun h => absurd h ht⟩
  choose σA hσA using hmat TA S (fun t ht => ⟨(hT t ht).1, (hT t ht).2.1⟩)
    (fun h => ⟨(hlen h).1, (hlen h).2.2.1⟩)
  choose σB hσB using hmat TB T (fun t ht => ⟨(hT t ht).2.2.1, (hT t ht).2.2.2⟩)
    (fun h => ⟨(hlen h).2.1, (hlen h).2.2.2⟩)
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ → V → V, ∀ k v, M k v = if k < 2 * μ then
      (if v ∈ S then σA (k / 2) (k % 2) v else σB (k / 2) (k % 2) v) else j₀ v :=
    ⟨_, fun _ _ => rfl⟩
  have hlt : ∀ k < 2 * μ, k / 2 < μ := fun k hk => by omega
  have hc : ∀ k, k % 2 = 0 ∨ k % 2 = 1 := fun k => by omega
  have hTS : ∀ v, v ∈ T → v ∉ S := fun v h h' => disjoint_left.mp hST h' h
  have hMA : ∀ k < 2 * μ, ∀ v ∈ S, M k v = σA (k / 2) (k % 2) v := by
    intro k hk v hv; rw [hMdef, if_pos hk, if_pos hv]
  have hMB : ∀ k < 2 * μ, ∀ v, v ∉ S → M k v = σB (k / 2) (k % 2) v := by
    intro k hk v hv; rw [hMdef, if_pos hk, if_neg hv]
  have hM4 : ∀ k, 2 * μ ≤ k → M k = j₀ := fun k hk => funext fun v => by
    rw [hMdef, if_neg (by omega)]
  have hinvol : ∀ k < 2 * μ, ∀ v, M k (M k v) = v ∧ M k v ≠ v ∧
      mesAdj263 TA TB (k / 2) v (M k v) := by
    intro k hk v
    have ht := hlt k hk
    by_cases hv : v ∈ S
    · have hvL := ((hT _ ht).2.1 v).mpr hv
      obtain ⟨h1, h2, h3⟩ := (hσA _ ht).1 (k % 2) v hvL
      have hwS : σA (k / 2) (k % 2) v ∈ S := ((hT _ ht).2.1 _).mp h1
      rw [hMA k hk v hv, hMA k hk _ hwS]
      refine ⟨h2, h3, Or.inl ?_⟩
      rw [(hσA _ ht).2.2 v hvL]
      rcases hc k with h | h <;> rw [h] <;> simp
    · have hvT := (hcov v).resolve_left hv
      have hvL := ((hT _ ht).2.2.2 v).mpr hvT
      obtain ⟨h1, h2, h3⟩ := (hσB _ ht).1 (k % 2) v hvL
      have hwS : σB (k / 2) (k % 2) v ∉ S := hTS _ (((hT _ ht).2.2.2 _).mp h1)
      rw [hMB k hk v hv, hMB k hk _ hwS]
      refine ⟨h2, h3, Or.inr ?_⟩
      rw [(hσB _ ht).2.2 v hvL]
      rcases hc k with h | h <;> rw [h] <;> simp
  refine ⟨M, fun k hk v => ?_, fun k hk k' hk' hne v heq => ?_, fun k hk v => (hinvol k hk v).2.2,
    hM4, fun t ht v w hX => ?_⟩
  · by_cases hk2 : k < 2 * μ
    · exact ⟨(hinvol k hk2 v).1, (hinvol k hk2 v).2.1⟩
    · rw [hM4 k (by omega)]
      exact hj (by omega) v
  · by_cases h1 : k < 2 * μ <;> by_cases h2 : k' < 2 * μ
    · have a1 := (hinvol k h1 v).2.2
      have a2 := (hinvol k' h2 v).2.2
      rw [heq] at a1
      by_cases ht : k / 2 = k' / 2
      · have hpar : k % 2 ≠ k' % 2 := by omega
        have ht' := hlt k' h2
        by_cases hv : v ∈ S
        · rw [hMA k h1 v hv, hMA k' h2 v hv, ht] at heq
          have hne' := (hσA _ ht').2.1 v (((hT _ ht').2.1 v).mpr hv)
          rcases hc k with h | h <;> rcases hc k' with h' | h'
          · omega
          · rw [h, h'] at heq; exact hne' heq
          · rw [h, h'] at heq; exact hne' heq.symm
          · omega
        · rw [hMB k h1 v hv, hMB k' h2 v hv, ht] at heq
          have hne' := (hσB _ ht').2.1 v (((hT _ ht').2.2.2 v).mpr ((hcov v).resolve_left hv))
          rcases hc k with h | h <;> rcases hc k' with h' | h'
          · omega
          · rw [h, h'] at heq; exact hne' heq
          · rw [h, h'] at heq; exact hne' heq.symm
          · omega
      · exact hX3 _ (hlt k h1) _ (hlt k' h2) ht v _ a1 a2
    · have a1 := (hinvol k h1 v).2.2
      rw [heq, hM4 k' (by omega)] at a1
      exact hXj _ (hlt k h1) v _ a1 rfl
    · have a2 := (hinvol k' h2 v).2.2
      rw [← heq, hM4 k (by omega)] at a2
      exact hXj _ (hlt k' h2) v _ a2 rfl
    · omega
  · have e1 : 2 * t / 2 = t := by omega
    have e2 : 2 * t % 2 = 0 := by omega
    have e3 : (2 * t + 1) / 2 = t := by omega
    have e4 : (2 * t + 1) % 2 = 1 := by omega
    by_cases hv : v ∈ S
    · rw [hMA (2 * t) (by omega) v hv, hMA (2 * t + 1) (by omega) v hv, e1, e2, e3, e4]
      have hvL := ((hT _ ht).2.1 v).mpr hv
      rcases hX with h | h
      · exact ((hσA _ ht).2.2 v hvL w).mp h
      · exact absurd ((hT _ ht).2.2.2 v |>.mp (l263_cycAdj_mem h).1) (fun h' => hTS v h' hv)
    · rw [hMB (2 * t) (by omega) v hv, hMB (2 * t + 1) (by omega) v hv, e1, e2, e3, e4]
      have hvL := ((hT _ ht).2.2.2 v).mpr ((hcov v).resolve_left hv)
      rcases hX with h | h
      · exact absurd ((hT _ ht).2.1 v |>.mp (l263_cycAdj_mem h).1) hv
      · exact ((hσB _ ht).2.2 v hvL w).mp h

/-- **Degree count**: a vertex on `h` edge-disjoint Hamilton cycles and `m` disjoint perfect
matchings (all edge-disjoint) has `2h + m` neighbours. -/
theorem l263_card_nbrs {h m : ℕ} (T : ℕ → List V) (M : ℕ → V → V) (v : V)
    (hT : ∀ s < h, (T s).Nodup ∧ 3 ≤ (T s).length ∧ v ∈ T s)
    (hTd : ∀ s < h, ∀ s' < h, s ≠ s' → ∀ w, CycAdj (T s) v w → ¬ CycAdj (T s') v w)
    (hMd : ∀ k < m, ∀ k' < m, k ≠ k' → M k v ≠ M k' v)
    (hTM : ∀ s < h, ∀ k < m, ¬ CycAdj (T s) v (M k v)) :
    #(univ.filter fun w => (∃ s < h, CycAdj (T s) v w) ∨ ∃ k < m, M k v = w) = 2 * h + m := by
  have heq : (univ.filter fun w => (∃ s < h, CycAdj (T s) v w) ∨ ∃ k < m, M k v = w) =
      ((range h).biUnion fun s => univ.filter (CycAdj (T s) v)) ∪
        (range m).image (fun k => M k v) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_range, mem_image]
  have hdisj : Disjoint ((range h).biUnion fun s => univ.filter (CycAdj (T s) v))
      ((range m).image (fun k => M k v)) := by
    rw [disjoint_left]
    intro w h1 h2
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and] at h1
    simp only [mem_image, mem_range] at h2
    obtain ⟨s, hs, h1⟩ := h1
    obtain ⟨k, hk, rfl⟩ := h2
    exact hTM s hs k hk h1
  have hpd : ((range h : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun s => univ.filter (CycAdj (T s) v)) := by
    intro s hs s' hs' hne
    rw [Function.onFun, disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hTd s (mem_range.mp hs) s' (mem_range.mp hs') hne w h1 h2
  have hinj : Set.InjOn (fun k => M k v) (range m : Finset ℕ) := by
    intro k hk k' hk' he
    by_contra hne
    exact hMd k (mem_range.mp hk) k' (mem_range.mp hk') hne he
  rw [heq, card_union_of_disjoint hdisj, card_biUnion hpd, card_image_of_injOn hinj,
    sum_congr rfl fun s hs => l263_card_cycAdj (hT s (mem_range.mp hs)).1
      (hT s (mem_range.mp hs)).2.1 (hT s (mem_range.mp hs)).2.2,
    sum_const, card_range, card_range, smul_eq_mul, mul_comm]

end CKLOT
