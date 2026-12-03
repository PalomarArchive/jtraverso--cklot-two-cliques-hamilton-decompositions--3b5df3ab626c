/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.WeightedSampling
public import CKLOTTwoCliques.TwoCliques.Framework

/-!
# Random equipartitions (CKLOT, Lemma 1.4.7)

`exists_equipartition`: a set `U` with `|U| = K m` and `n ≤ 4 |U|` has a partition into `K` sets
`U₁, …, U_K` of size `m` such that

* (ii) `d(v, U_i) = (d(v, U) ± ε₁ n) / K` for every vertex `v` and every `i`;
* (v) `e(U_i, R_j) = (e(U, R_j) ± ε₂ max{n, e(U, R_j)}) / K` for every `i` and every `j ≤ r`,

provided that every vertex of `U` has at most `ε n` neighbours in each `R_j` and
`4 r K² ε ≤ ε₂²`. This is Lemma 1.4.7 (i), (ii), (v) of the memoir in the case "`d(u, R_j) ≤ ε n`
for all `u ∈ U`" (the only case used in Lemma 2.4.2). Degrees are controlled by the profile
threshold of PALOMAR-2026-11-22-000032 (`exists_uniform_profile_threshold`), the edge counts by
Chebyshev's inequality (`probability_weighted_dev_le`), and the blocks are assembled by the union
bound `exists_partition_avoiding` of 000032.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.UniformSubsetSampling

universe u

/-- **Lemma 1.4.7** ((i), (ii), (v), case `d(u, R_j) ≤ ε n`). -/
theorem exists_equipartition (K : ℕ) (hK : 0 < K) (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (U : Finset V) (m r : ℕ) (R : Fin r → Finset V) (ε ε₂ : ℝ),
      N₀ ≤ #U → #U = K * m → Fintype.card V ≤ 4 * #U → 0 < ε₂ → 0 ≤ ε →
      4 * r * (K : ℝ) ^ 2 * ε ≤ ε₂ ^ 2 →
      (∀ j, ∀ u ∈ U, (neighboursIn G (R j) u : ℝ) ≤ ε * Fintype.card V) →
      ∃ Ucl : Fin K → Finset V, (∀ i, Ucl i ⊆ U) ∧ (∀ i i', i ≠ i' → Disjoint (Ucl i) (Ucl i')) ∧
        (∀ u ∈ U, ∃ i, u ∈ Ucl i) ∧ (∀ i, #(Ucl i) = m) ∧
        (∀ v i, |(neighboursIn G (Ucl i) v : ℝ) - neighboursIn G U v / K| ≤
          ε₁ * Fintype.card V / K) ∧
        (∀ i j, |(#(pairs G (Ucl i) (R j)) : ℝ) - #(pairs G U (R j)) / K| ≤
          ε₂ * max (Fintype.card V : ℝ) (#(pairs G U (R j))) / K) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨N₁, hN₁⟩ := exists_uniform_profile_threshold.{u, u} 4 (ε₁ / K) (by norm_num)
    (div_pos hε₁ hKR)
  refine ⟨max N₁ (4 * K + 2), ?_⟩
  intro V _ _ G _ U m r R ε ε₂ hN hUm hVU hε₂ hε hεK hR
  classical
  set n := Fintype.card V with hn
  set W := {x // x ∈ U}
  have hW : Fintype.card W = #U := Fintype.card_coe U
  have hU2 : 4 * K + 2 ≤ #U := le_of_max_le_right hN
  have hUR : (0 : ℝ) < #U := by
    have : (2 : ℝ) ≤ #U := by exact_mod_cast (by omega : 2 ≤ #U)
    linarith
  have hmU : (m : ℝ) / #U = 1 / K := by
    rw [hUm]; push_cast
    have hm : (0 : ℝ) < m := by
      have : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hUm; omega
        · exact h
      exact_mod_cast this
    field_simp
  have hUn : (#U : ℝ) ≤ n := by exact_mod_cast card_le_univ U
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hUR hUn
  -- profiles and weights on the subtype `W`
  let prof : V → Finset W := fun v => univ.filter fun x : W => G.Adj v x.1
  let wt : Fin r → W → ℝ := fun j x => neighboursIn G (R j) x.1
  let t : Fin r → ℝ := fun j => ε₂ * max (n : ℝ) (#(pairs G U (R j))) / K
  have ht : ∀ j, 0 < t j := fun j => div_pos (mul_pos hε₂ (lt_max_of_lt_left hn0)) hKR
  let bad1 : Finset W → Prop := fun X => ∃ v, ε₁ / K * (Fintype.card W : ℝ) ≤
    |((X ∩ prof v).card : ℝ) - ((m : ℝ) / (Fintype.card W : ℝ)) * ((prof v).card : ℝ)|
  let bad2 : Fin r → Finset W → Prop := fun j X =>
    t j ≤ |∑ x ∈ X, wt j x - (m : ℝ) / Fintype.card W * ∑ x, wt j x|
  have hsumwt : ∀ j, ∑ x, wt j x = #(pairs G U (R j)) := by
    intro j
    rw [card_pairs]
    push_cast
    exact Finset.sum_coe_sort U fun u => (neighboursIn G (R j) u : ℝ)
  -- the probability of a bad block
  have hP1 : probability m bad1 ≤ 1 / (Fintype.card W : ℝ) ^ 2 := by
    convert hN₁ prof m (by rw [hW]; exact le_of_max_le_left hN)
      (by rw [hW, hUm]; exact Nat.le_mul_of_pos_left m hK)
      (by rw [hW]; exact_mod_cast hVU) using 8
    all_goals (congr 2; ext y; simp only [Finset.mem_inter])
  have hP2 : ∀ j, probability m (bad2 j) ≤ ε * K / ε₂ ^ 2 := by
    intro j
    have h := probability_weighted_dev_le m (by rw [hW]; omega)
      (by rw [hW, hUm]; exact Nat.le_mul_of_pos_left m hK) (wt j) (ht j)
    refine h.trans ?_
    rw [hW, hmU]
    set E : ℝ := (#(pairs G U (R j)) : ℝ) with hE
    have hE0 : 0 ≤ E := Nat.cast_nonneg _
    have hQ : ∑ x, wt j x ^ 2 ≤ ε * n * E := by
      rw [hE, ← hsumwt j, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h0 : 0 ≤ wt j x := Nat.cast_nonneg _
      have h1 : wt j x ≤ ε * n := hR j x.1 x.2
      nlinarith
    set M : ℝ := max (n : ℝ) E
    have hM0 : 0 < M := lt_max_of_lt_left hn0
    have hnM : (n : ℝ) ≤ M := le_max_left _ _
    have hEM : E ≤ M := le_max_right _ _
    have hnE : (n : ℝ) * E ≤ M ^ 2 := by nlinarith
    show 1 / (K : ℝ) * (∑ x, wt j x ^ 2) / (ε₂ * M / K) ^ 2 ≤ ε * K / ε₂ ^ 2
    rw [div_pow, mul_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hQ' : 1 / (K : ℝ) * (∑ x, wt j x ^ 2) * (K : ℝ) ^ 2 ≤ ε * n * E * K := by
      have : 1 / (K : ℝ) * (∑ x, wt j x ^ 2) * (K : ℝ) ^ 2 = (∑ x, wt j x ^ 2) * K := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hQ hKR.le
    have hεK0 : 0 ≤ ε * K := mul_nonneg hε hKR.le
    calc 1 / (K : ℝ) * (∑ x, wt j x ^ 2) * (K : ℝ) ^ 2 * ε₂ ^ 2
        ≤ ε * n * E * K * ε₂ ^ 2 := mul_le_mul_of_nonneg_right hQ' (sq_nonneg _)
      _ = ε * K * (n * E) * ε₂ ^ 2 := by ring
      _ ≤ ε * K * M ^ 2 * ε₂ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hnE hεK0
      _ = ε * K * (ε₂ ^ 2 * M ^ 2) := by ring
  have hBad : (∑ _i : Fin K, probability m (fun X => bad1 X ∨ ∃ j, bad2 j X)) < 1 := by
    have hone : ∀ i : Fin K, probability m (fun X => bad1 X ∨ ∃ j, bad2 j X) ≤
        1 / (Fintype.card W : ℝ) ^ 2 + r * (ε * K / ε₂ ^ 2) := by
      intro _
      refine (probability_or_le m _ _).trans (add_le_add hP1 ?_)
      refine (probability_exists_le m bad2).trans ?_
      calc ∑ j, probability m (bad2 j) ≤ ∑ _j : Fin r, ε * K / ε₂ ^ 2 :=
            Finset.sum_le_sum fun j _ => hP2 j
        _ = r * (ε * K / ε₂ ^ 2) := by simp
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hone i) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hW]
    have h1 : (K : ℝ) * (1 / (#U : ℝ) ^ 2) ≤ 1 / 4 := by
      have hU4 : (4 * K + 2 : ℝ) ≤ #U := by exact_mod_cast hU2
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : (K : ℝ) * (r * (ε * K / ε₂ ^ 2)) ≤ 1 / 4 := by
      have : (K : ℝ) * (r * (ε * K / ε₂ ^ 2)) = r * (K : ℝ) ^ 2 * ε / ε₂ ^ 2 := by ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    rw [mul_add]
    linarith
  obtain ⟨rank, hrank⟩ := exists_partition_avoiding (fun _ : Fin K => m)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hW, hUm])
    (fun _ X => bad1 X ∨ ∃ j, bad2 j X) hBad
  let emb : W ↪ V := Function.Embedding.subtype _
  refine ⟨fun i => (slice rank i).map emb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro i i' hii'
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', hyy⟩ := Finset.mem_map.mp hx'
    have : y' = y := Subtype.ext hyy
    subst this
    simp only [mem_slice] at hy hy'
    exact hii' (hy.symm.trans hy')
  · intro u hu
    refine ⟨rank ⟨u, hu⟩, Finset.mem_map.mpr ⟨⟨u, hu⟩, by simp, rfl⟩⟩
  · intro i
    rw [card_map]
    exact (hrank i).1
  · intro v i
    have hgood := (hrank i).2
    simp only [bad1, bad2, not_or, not_exists, not_le] at hgood
    have h := hgood.1 v
    have e1 : (neighboursIn G ((slice rank i).map emb) v : ℝ) = ((slice rank i ∩ prof v).card : ℝ) := by
      unfold neighboursIn
      congr 1
      rw [← card_map emb]
      congr 1
      ext y
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_map, mem_inter, prof, mem_univ,
        true_and, emb]
      constructor
      · rintro ⟨hadj, z, hz, rfl⟩; exact ⟨z, ⟨hz, hadj⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hadj⟩, rfl⟩; exact ⟨hadj, z, hz, rfl⟩
    have e2 : (neighboursIn G U v : ℝ) = ((prof v).card : ℝ) := by
      unfold neighboursIn
      congr 1
      rw [← card_map emb]
      congr 1
      ext y
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_map, prof, mem_univ, true_and,
        emb]
      constructor
      · rintro ⟨hadj, hy⟩; exact ⟨⟨y, hy⟩, hadj, rfl⟩
      · rintro ⟨z, hadj, rfl⟩; exact ⟨hadj, z.2⟩
    rw [e1, e2, div_eq_mul_one_div ((prof v).card : ℝ) (K : ℝ), mul_comm _ (1 / (K : ℝ)), ← hmU,
      ← hW]
    have hb : ε₁ / K * (Fintype.card W : ℝ) ≤ ε₁ * n / K := by
      rw [hW, div_mul_eq_mul_div, mul_comm ε₁, mul_comm ε₁]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hUn hε₁.le) hKR.le
    exact (le_of_lt h).trans hb
  · intro i j
    have hgood := (hrank i).2
    simp only [bad1, bad2, not_or, not_exists, not_le] at hgood
    have h := hgood.2 j
    have e1 : (#(pairs G ((slice rank i).map emb) (R j)) : ℝ) = ∑ x ∈ slice rank i, wt j x := by
      rw [card_pairs, Finset.sum_map]
      push_cast
      rfl
    have h' := le_of_lt h
    rw [hsumwt j, hW, hmU] at h'
    have e2 : (#(pairs G U (R j)) : ℝ) / K = 1 / K * #(pairs G U (R j)) := by ring
    rw [e1, e2]
    exact h'

end CKLOT
