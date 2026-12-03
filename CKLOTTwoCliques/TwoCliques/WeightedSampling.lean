/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.UniformProfilePartitions
public import OverfullWork.UniformSamplingBudget

/-!
# Weighted sums over uniform random subsets

For a uniformly random `k`-subset `X` of a set of size `N ≥ 2` and real weights `w`, the sum
`S(X) = ∑_{u ∈ X} w u` has mean `μ = (k/N) ∑ w` and variance at most `(k/N) ∑ w²`
(`sum_sq_dev_le`, by exact counting of the `k`-subsets containing one or two given elements).
Chebyshev's inequality follows (`probability_weighted_dev_le`). Probabilities are those of
PALOMAR-2026-11-22-000032 (`OverfullWork.UniformSubsetSampling.probability`: the proportion of
`k`-subsets with a property), so that `exists_partition_avoiding` (a union bound over the blocks
of a random partition, using only the single-block marginals) applies.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical
open OverfullWork.UniformSubsetSampling

variable {V : Type*} [Fintype V]

/-- `#{X : |X| = k, u ∈ X} · N = C(N, k) · k`. -/
theorem card_powersetCard_mem_mul (k : ℕ) (u : V) :
    (#(((univ : Finset V).powersetCard k).filter fun X => u ∈ X ∧ u ∈ X) : ℝ) *
      Fintype.card V = ((Fintype.card V).choose k : ℝ) * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := card_filter_powersetCard_subset {u} (univ : Finset V) k (subset_univ _)
      (by rw [card_singleton]; exact hk)
    have hf : ((univ : Finset V).powersetCard k).filter (fun X => u ∈ X ∧ u ∈ X) =
        ((univ : Finset V).powersetCard k).filter ({u} ⊆ ·) := by
      ext X; simp
    rw [hf, h, card_singleton, card_univ]
    have hN : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    rw [hn]
    have := Nat.add_one_mul_choose_eq n j
    simp only [Nat.add_sub_cancel]
    rw [mul_comm]
    exact_mod_cast this

/-- `#{X : |X| = k, u, v ∈ X} · N (N - 1) = C(N, k) · k (k - 1)` for `u ≠ v`. -/
theorem card_powersetCard_mem_mem_mul (k : ℕ) {u v : V} (huv : u ≠ v) :
    (#(((univ : Finset V).powersetCard k).filter fun X => u ∈ X ∧ v ∈ X) : ℝ) *
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) =
      ((Fintype.card V).choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
  by_cases hk : k < 2
  · have hempty : ((univ : Finset V).powersetCard k).filter (fun X => u ∈ X ∧ v ∈ X) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro X hX ⟨hu, hv⟩
      have h2 : #({u, v} : Finset V) ≤ #X := card_le_card (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
      rw [card_pair huv, (mem_powersetCard.mp hX).2] at h2
      omega
    rw [hempty, card_empty]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  · push Not at hk
    have h := card_filter_powersetCard_subset {u, v} (univ : Finset V) k (subset_univ _)
      (by rw [card_pair huv]; exact hk)
    have hf : ((univ : Finset V).powersetCard k).filter (fun X => u ∈ X ∧ v ∈ X) =
        ((univ : Finset V).powersetCard k).filter ({u, v} ⊆ ·) := by
      ext X; simp [insert_subset_iff]
    rw [hf, h, card_pair huv, card_univ]
    have hN : 2 ≤ Fintype.card V := by
      have := card_le_univ ({u, v} : Finset V)
      rw [card_pair huv] at this; exact this
    obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨_, (Nat.sub_add_cancel hN).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
    rw [hn]
    simp only [Nat.add_sub_cancel]
    have h1 := Nat.add_one_mul_choose_eq n j
    have h2 := Nat.add_one_mul_choose_eq (n + 1) (j + 1)
    have key : n.choose j * ((n + 2) * (n + 1)) = (n + 2).choose (j + 2) * ((j + 2) * (j + 1)) := by
      calc n.choose j * ((n + 2) * (n + 1)) = (n + 2) * ((n + 1) * n.choose j) := by ring
        _ = (n + 2) * ((n + 1).choose (j + 1) * (j + 1)) := by rw [h1]
        _ = ((n + 2) * (n + 1).choose (j + 1)) * (j + 1) := by ring
        _ = (n + 2).choose (j + 2) * (j + 2) * (j + 1) := by rw [h2]
        _ = (n + 2).choose (j + 2) * ((j + 2) * (j + 1)) := by ring
    have keyR : ((n.choose j : ℕ) : ℝ) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) =
        (((n + 2).choose (j + 2) : ℕ) : ℝ) * (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
      exact_mod_cast key
    push_cast
    linear_combination keyR

/-- The variance of a weighted sum over a uniformly random `k`-subset, summed over all
`k`-subsets: `∑_X (S(X) - μ)² ≤ C(N, k) · (k/N) · ∑ w²`. -/
theorem sum_sq_dev_le (k : ℕ) (hN : 2 ≤ Fintype.card V) (hk : k ≤ Fintype.card V)
    (w : V → ℝ) :
    ∑ X ∈ (univ : Finset V).powersetCard k,
        (∑ u ∈ X, w u - (k : ℝ) / Fintype.card V * ∑ u, w u) ^ 2 ≤
      ((Fintype.card V).choose k : ℝ) * ((k : ℝ) / Fintype.card V) * ∑ u, w u ^ 2 := by
  set N := Fintype.card V with hNdef
  set P := (univ : Finset V).powersetCard k with hP
  set C : ℝ := (N.choose k : ℝ) with hC
  set W := ∑ u, w u with hW
  set Q := ∑ u, w u ^ 2 with hQ
  have hNpos : (0 : ℝ) < N := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                 linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                         linarith
  set c : V → V → ℝ := fun u v => (#(P.filter fun X => u ∈ X ∧ v ∈ X) : ℝ) with hc
  have hc1 : ∀ u, c u u = C * k / N := fun u => by
    rw [eq_div_iff hNpos.ne']; exact card_powersetCard_mem_mul k u
  set c₂ : ℝ := C * ((k : ℝ) * ((k : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) with hc₂
  have hc2 : ∀ u v, u ≠ v → c u v = c₂ := fun u v huv => by
    rw [hc₂, eq_div_iff (mul_pos hNpos hN1).ne']
    exact card_powersetCard_mem_mem_mul k huv
  have hind : ∀ X : Finset V, ∑ u ∈ X, w u = ∑ u, w u * (if u ∈ X then 1 else 0) := by
    intro X
    simp [mul_ite, Finset.sum_ite_mem]
  -- first moment
  have hS1 : ∑ X ∈ P, ∑ u ∈ X, w u = C * k / N * W := by
    simp_rw [hind]
    rw [Finset.sum_comm]
    have : ∀ u, ∑ X ∈ P, w u * (if u ∈ X then (1 : ℝ) else 0) = w u * c u u := by
      intro u
      rw [← Finset.mul_sum, Finset.sum_boole]
      simp [hc]
    simp_rw [this, hc1]
    rw [hW, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  -- second moment
  have hS2 : ∑ X ∈ P, (∑ u ∈ X, w u) ^ 2 = C * k / N * Q + c₂ * (W ^ 2 - Q) := by
    have hsq : ∀ X : Finset V, (∑ u ∈ X, w u) ^ 2 =
        ∑ u, ∑ v, w u * w v * (if u ∈ X ∧ v ∈ X then 1 else 0) := by
      intro X
      rw [hind, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hin : ∀ u, ∑ X ∈ P, ∑ v, w u * w v * (if u ∈ X ∧ v ∈ X then (1 : ℝ) else 0) =
        ∑ v, w u * w v * c u v := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, Finset.sum_boole]
    simp_rw [hin]
    have hrow : ∀ u, ∑ v, w u * w v * c u v = w u ^ 2 * (C * k / N) + c₂ * (w u * (W - w u)) := by
      intro u
      rw [← Finset.add_sum_erase _ _ (mem_univ u), hc1]
      have : ∑ v ∈ univ.erase u, w u * w v * c u v = ∑ v ∈ univ.erase u, c₂ * (w u * w v) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hc2 u v (Finset.ne_of_mem_erase hv).symm]; ring
      rw [this, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_erase_eq_sub (mem_univ u), ← hW]
      ring
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have : ∑ u, w u * (W - w u) = W ^ 2 - Q := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, hQ, sq]
    rw [this, hQ]
    ring
  have hcardP : (#P : ℝ) = C := by rw [hP, card_powersetCard, card_univ]
  -- expand the square
  have hexp : ∑ X ∈ P, (∑ u ∈ X, w u - (k : ℝ) / N * W) ^ 2 =
      ∑ X ∈ P, (∑ u ∈ X, w u) ^ 2 - 2 * ((k : ℝ) / N * W) * ∑ X ∈ P, ∑ u ∈ X, w u +
        #P * ((k : ℝ) / N * W) ^ 2 := by
    set a := (k : ℝ) / N * W
    have hX : ∀ X ∈ P, (∑ u ∈ X, w u - a) ^ 2 =
        (∑ u ∈ X, w u) ^ 2 - 2 * a * ∑ u ∈ X, w u + a ^ 2 := fun X _ => by ring
    rw [Finset.sum_congr rfl hX, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hS1, hS2, hcardP]
  -- the remaining inequality: `c₂ (W² - Q) ≤ C k² W² / N²`
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    apply div_nonneg
    · rcases Nat.eq_zero_or_pos k with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h0
        have : 0 ≤ C := by positivity
        positivity
    · positivity
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hC0 : 0 ≤ C := by positivity
  have hc₂le : c₂ * (N : ℝ) ^ 2 ≤ C * (k : ℝ) ^ 2 := by
    rw [hc₂, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hNpos hN1)]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg (mul_nonneg hC0 hk0) (mul_nonneg hNpos.le (sub_nonneg.mpr hkN))]
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have h1 : c₂ * (W ^ 2 - Q) ≤ c₂ * W ^ 2 := by nlinarith
  have h2 : c₂ * W ^ 2 * (N : ℝ) ^ 2 ≤ C * (k : ℝ) ^ 2 * W ^ 2 := by nlinarith
  have h3 : c₂ * W ^ 2 ≤ C * (k : ℝ) ^ 2 * W ^ 2 / (N : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact h2
  have h4 : C * k / N * Q + c₂ * (W ^ 2 - Q) - 2 * ((k : ℝ) / N * W) * (C * k / N * W) +
      C * ((k : ℝ) / N * W) ^ 2 =
      C * ((k : ℝ) / N) * Q + (c₂ * (W ^ 2 - Q) - C * (k : ℝ) ^ 2 * W ^ 2 / (N : ℝ) ^ 2) := by
    field_simp
    ring
  rw [h4]
  linarith

/-- **Chebyshev's inequality** for a weighted sum over a uniformly random `k`-subset. -/
theorem probability_weighted_dev_le (k : ℕ) (hN : 2 ≤ Fintype.card V)
    (hk : k ≤ Fintype.card V) (w : V → ℝ) {t : ℝ} (ht : 0 < t) :
    probability k (fun X : Finset V =>
        t ≤ |∑ u ∈ X, w u - (k : ℝ) / Fintype.card V * ∑ u, w u|) ≤
      (k : ℝ) / Fintype.card V * (∑ u, w u ^ 2) / t ^ 2 := by
  unfold probability
  set P := (univ : Finset V).powersetCard k
  set μ := (k : ℝ) / Fintype.card V * ∑ u, w u
  have hC : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hbad : (#(P.filter fun X => t ≤ |∑ u ∈ X, w u - μ|) : ℝ) * t ^ 2 ≤
      ∑ X ∈ P, (∑ u ∈ X, w u - μ) ^ 2 := by
    calc (#(P.filter fun X => t ≤ |∑ u ∈ X, w u - μ|) : ℝ) * t ^ 2
        = ∑ X ∈ P.filter (fun X => t ≤ |∑ u ∈ X, w u - μ|), t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ X ∈ P.filter (fun X => t ≤ |∑ u ∈ X, w u - μ|), (∑ u ∈ X, w u - μ) ^ 2 := by
          refine Finset.sum_le_sum fun X hX => ?_
          have h := (Finset.mem_filter.mp hX).2
          have : t ^ 2 ≤ |∑ u ∈ X, w u - μ| ^ 2 := pow_le_pow_left₀ ht.le h 2
          rwa [sq_abs] at this
      _ ≤ ∑ X ∈ P, (∑ u ∈ X, w u - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun X _ _ => sq_nonneg _
  have hvar := sum_sq_dev_le k hN hk w
  rw [div_le_div_iff₀ hC (by positivity)]
  calc (#(P.filter fun X => t ≤ |∑ u ∈ X, w u - μ|) : ℝ) * t ^ 2
      ≤ ((Fintype.card V).choose k : ℝ) * ((k : ℝ) / Fintype.card V) * ∑ u, w u ^ 2 :=
        hbad.trans hvar
    _ = (k : ℝ) / Fintype.card V * (∑ u, w u ^ 2) * ((Fintype.card V).choose k : ℝ) := by ring

/-- Union bound for two events. -/
theorem probability_or_le (k : ℕ) (P Q : Finset V → Prop) :
    probability k (fun X => P X ∨ Q X) ≤ probability k P + probability k Q := by
  unfold probability
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : #(((univ : Finset V).powersetCard k).filter fun X => P X ∨ Q X) ≤
      #(((univ : Finset V).powersetCard k).filter P ∪ ((univ : Finset V).powersetCard k).filter Q) :=
    card_le_card fun X hX => by
      simp only [Finset.mem_filter, Finset.mem_union] at hX ⊢
      tauto
  have h2 := h.trans (card_union_le _ _)
  have h3 : (#(((univ : Finset V).powersetCard k).filter fun X => P X ∨ Q X) : ℝ) ≤
      #(((univ : Finset V).powersetCard k).filter P) +
        #(((univ : Finset V).powersetCard k).filter Q) := by exact_mod_cast h2
  convert h3 using 3
  ext X
  simp only [Finset.mem_filter]

/-- Union bound for finitely many events. -/
theorem probability_exists_le (k : ℕ) {ι : Type*} [Fintype ι] (P : ι → Finset V → Prop) :
    probability k (fun X => ∃ j, P j X) ≤ ∑ j, probability k (P j) := by
  unfold probability
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hsub : ((univ : Finset V).powersetCard k).filter (fun X => ∃ j, P j X) ⊆
      univ.biUnion fun j => ((univ : Finset V).powersetCard k).filter (P j) := by
    intro X hX
    obtain ⟨hXP, j, hj⟩ := Finset.mem_filter.mp hX
    exact Finset.mem_biUnion.mpr ⟨j, mem_univ _, Finset.mem_filter.mpr ⟨hXP, hj⟩⟩
  have h2 := (card_le_card hsub).trans card_biUnion_le
  have h3 : (#(((univ : Finset V).powersetCard k).filter fun X => ∃ j, P j X) : ℝ) ≤
      ∑ j, (#(((univ : Finset V).powersetCard k).filter (P j)) : ℝ) := by exact_mod_cast h2
  convert h3 using 3
  ext X
  simp only [Finset.mem_filter]

end CKLOT
