/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSysNum

@[expose] public section

/-!
# Theorem 1.3.3, Step 3: concrete parameters for Lemmas 2.7.4 and 2.7.5

`sys274_num`: internal parameters `ζ₀, δ₁, ζu, η, c₀, c₂` satisfying all numerical hypotheses
of `lemma_2_7_4`; `sys275_num`: the numerical hypotheses of `lemma_2_7_5` with `L := r`
non-localized systems per pair. Same simple hypotheses as `sys273_num`.
-/

namespace CKLOT

set_option maxHeartbeats 2000000 in
/-- **The numerical hypotheses of Lemma 2.7.4.** -/
theorem sys274_num {K N D p L t r V0 : ℕ} {ε₀ ε : ℝ} (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1)
    (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * N) (hDn : N ≤ 2 * D + 2)
    (hp : 10 ^ 4 * p ≤ N) (hDL : D = p + 2 * K ^ 2 * L) (hV0 : (V0 : ℝ) ≤ ε₀ * N)
    (hr : √ε₀ * N + 100 * (ε * N) ≤ r) (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ N) :
    ∃ (ζ₀ δ₁ ζu η c₀ c₂ : ℕ),
      2642 ≤ N ∧ 4 * (K : ℝ) ^ 2 ≤ ε * N ∧ ε₀ ≤ 1 / 64 ∧ (8 : ℝ) ≤ √ε₀ * N ∧
      ε₀ * N ≤ c₀ ∧ 4 * ε * N ≤ K ^ 2 * ζ₀ ∧
      2 * (V0 + ζ₀ + c₀) + ζ₀ + 4 ≤ δ₁ ∧ V0 + ζ₀ + δ₁ ≤ ζu ∧ ζ₀ + K ^ 2 * ζu ≤ η ∧
      L = (L - r) + r ∧ t + r ≤ L ∧ δ₁ ≤ r ∧
      √ε₀ * N + η + δ₁ ≤ (r : ℝ) ∧ 4 * (V0 : ℝ) + √ε₀ * N ≤ c₂ ∧
      2 * (V0 + c₀) + (c₂ + 2 * V0) + K * K * (r + δ₁) < 2 * (K * K * r) ∧
      V0 ≤ t + r ∧ 2 ≤ t + r ∧
      100 * (p + K ^ 2 * (2 * c₀ + 3 * (t + r) + 6 * V0 + 3 * ζu + K ^ 2 * ζu + 40)) ≤
        K ^ 2 * L := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
    sysNum_basic hK hε₀ hε hε₀ε hε1 hn
  have hk0 : (0 : ℝ) < (K : ℝ) ^ 2 := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have he0 : 0 ≤ ε * N := by positivity
  have hz0 : 0 ≤ ε₀ * N := by positivity
  have hw0 : 0 ≤ √ε₀ * N := by positivity
  have hV00 : (0 : ℝ) ≤ V0 := Nat.cast_nonneg _
  have hkV : (K : ℝ) ^ 2 * V0 ≤ (K : ℝ) ^ 2 * (ε₀ * N) := mul_le_mul_of_nonneg_left hV0 hk0.le
  have hkz0 : 0 ≤ (K : ℝ) ^ 2 * (ε₀ * N) := by positivity
  have hkV0 : 0 ≤ (K : ℝ) ^ 2 * V0 := by positivity
  have hze : ε₀ * N ≤ ε * N := mul_le_mul_of_nonneg_right b3 hN0
  have hεN : ε * N ≤ N / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_right b2 hN0; linarith
  have hDR : (N : ℝ) ≤ 2 * D + 2 := by exact_mod_cast hDn
  have hpR : 10 ^ 4 * (p : ℝ) ≤ N := by exact_mod_cast hp
  have hDLR : (D : ℝ) = p + 2 * (K : ℝ) ^ 2 * L := by exact_mod_cast hDL
  have htrR : 10 ^ 4 * (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ N := by exact_mod_cast htr
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hkt0 : 0 ≤ (K : ℝ) ^ 2 * t := by positivity
  -- ζ₀
  have hζx : 0 ≤ 4 * ε * N / (K : ℝ) ^ 2 := by positivity
  obtain ⟨ζ₀, hζdef⟩ : ∃ ζ₀ : ℕ, ζ₀ = ⌈4 * ε * N / (K : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hζlo : 4 * ε * N / (K : ℝ) ^ 2 ≤ ζ₀ := by rw [hζdef]; exact Nat.le_ceil _
  have hζhi : (ζ₀ : ℝ) < 4 * ε * N / (K : ℝ) ^ 2 + 1 := by
    rw [hζdef]; exact Nat.ceil_lt_add_one hζx
  have hζ0 : (0 : ℝ) ≤ ζ₀ := Nat.cast_nonneg _
  have hkζ0 : 0 ≤ (K : ℝ) ^ 2 * ζ₀ := by positivity
  have hkx : (K : ℝ) ^ 2 * (4 * ε * N / (K : ℝ) ^ 2) = 4 * (ε * N) := by field_simp
  have hkζ : (K : ℝ) ^ 2 * ζ₀ ≤ 4 * (ε * N) + (K : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hζhi.le hk0.le
    linarith
  have hkζlo : 4 * (ε * N) ≤ (K : ℝ) ^ 2 * ζ₀ := by
    have h := mul_le_mul_of_nonneg_left hζlo hk0.le
    linarith
  have hζe : (ζ₀ : ℝ) ≤ ε * N + 1 := by
    have : 4 * ε * N / (K : ℝ) ^ 2 ≤ ε * N := by
      rw [div_le_iff₀ hk0]
      have := mul_le_mul_of_nonneg_left b1 he0
      linarith
    linarith
  -- c₀
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℕ, c₀ = ⌈ε₀ * N⌉₊ := ⟨_, rfl⟩
  have hc₀lo : ε₀ * N ≤ c₀ := by rw [hc₀def]; exact Nat.le_ceil _
  have hc₀hi : (c₀ : ℝ) < ε₀ * N + 1 := by rw [hc₀def]; exact Nat.ceil_lt_add_one hz0
  have hc₀0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg _
  have hkc₀ : (K : ℝ) ^ 2 * c₀ ≤ (K : ℝ) ^ 2 * (ε₀ * N + 1) :=
    mul_le_mul_of_nonneg_left hc₀hi.le hk0.le
  -- δ₁, ζu, η
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℕ, δ₁ = 2 * (V0 + ζ₀ + c₀) + ζ₀ + 4 := ⟨_, rfl⟩
  obtain ⟨ζu, hζu⟩ : ∃ ζu : ℕ, ζu = V0 + ζ₀ + δ₁ := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℕ, η = ζ₀ + K ^ 2 * ζu := ⟨_, rfl⟩
  have hδ₁R : (δ₁ : ℝ) = 2 * (V0 + ζ₀ + c₀) + ζ₀ + 4 := by rw [hδ₁]; push_cast; ring
  have hζuR : (ζu : ℝ) = V0 + ζ₀ + δ₁ := by rw [hζu]; push_cast; ring
  have hηR : (η : ℝ) = ζ₀ + (K : ℝ) ^ 2 * ζu := by rw [hη]; push_cast; ring
  have hkδ₁ : (K : ℝ) ^ 2 * δ₁ = (K : ℝ) ^ 2 * (2 * (V0 + ζ₀ + c₀) + ζ₀ + 4) := by rw [hδ₁R]
  have hkζu : (K : ℝ) ^ 2 * ζu = (K : ℝ) ^ 2 * (V0 + ζ₀ + δ₁) := by rw [hζuR]
  have hkζub : (K : ℝ) ^ 2 * ζu ≤ 18 * (ε * N) + 10 * (K : ℝ) ^ 2 := by linarith
  have hkkζu : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * ζu) ≤ (K : ℝ) ^ 2 * (18 * (ε * N) + 10 * (K : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hkζub hk0.le
  have hζu0 : (0 : ℝ) ≤ ζu := Nat.cast_nonneg _
  have hηb : (η : ℝ) ≤ 19 * (ε * N) + 10 * (K : ℝ) ^ 2 + 1 := by linarith
  have hδ₁b : (δ₁ : ℝ) ≤ 4 * (ε₀ * N) + 3 * (ε * N) + 9 := by linarith
  -- c₂
  have hxc₂0 : 0 ≤ 4 * (V0 : ℝ) + √ε₀ * N := by positivity
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℕ, c₂ = ⌈4 * (V0 : ℝ) + √ε₀ * N⌉₊ := ⟨_, rfl⟩
  have hc₂lo : 4 * (V0 : ℝ) + √ε₀ * N ≤ c₂ := by rw [hc₂def]; exact Nat.le_ceil _
  have hc₂hi : (c₂ : ℝ) < 4 * (V0 : ℝ) + √ε₀ * N + 1 := by
    rw [hc₂def]; exact Nat.ceil_lt_add_one hxc₂0
  have hrL : (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ (K : ℝ) ^ 2 * L := by linarith
  have hrL' : (r : ℝ) ≤ L := le_of_mul_le_mul_left (by linarith) hk0
  refine ⟨ζ₀, δ₁, ζu, η, c₀, c₂, ?_, by linarith, by linarith, by linarith, hc₀lo, by linarith,
    by rw [hδ₁], by rw [hζu], by rw [hη], ?_, ?_, ?_, by linarith, hc₂lo, ?_, ?_, ?_, ?_⟩
  · have : (2642 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  · exact (Nat.sub_add_cancel (by exact_mod_cast hrL')).symm
  · have h1 : ((t + r : ℕ) : ℝ) ≤ L := by
      push_cast; exact le_of_mul_le_mul_left hrL hk0
    exact_mod_cast h1
  · have h1 : (δ₁ : ℝ) ≤ r := by linarith
    exact_mod_cast h1
  · -- hm
    have h1 : ((2 * (V0 + c₀) + (c₂ + 2 * V0) + K * K * (r + δ₁) : ℕ) : ℝ) <
        ((2 * (K * K * r) : ℕ) : ℝ) := by
      push_cast
      have e3 : 4 * (r : ℝ) ≤ (K : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right b1 hr0
      have hKK : (K : ℝ) * K = (K : ℝ) ^ 2 := by ring
      rw [hKK]
      linarith
    exact_mod_cast h1
  · have h1 : (V0 : ℝ) ≤ ((t + r : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  · have h1 : (2 : ℝ) ≤ ((t + r : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h1
  · -- hslack
    have h1 : ((100 * (p + K ^ 2 * (2 * c₀ + 3 * (t + r) + 6 * V0 + 3 * ζu + K ^ 2 * ζu + 40)) :
        ℕ) : ℝ) ≤ ((K ^ 2 * L : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h1

set_option maxHeartbeats 1000000 in
/-- **The numerical hypotheses of Lemma 2.7.5** (`L := r` non-localized systems per pair,
`N₁` systems per pair, `n = 2(1 + p + 2K²N₁)`). -/
theorem sys275_num {K N N₁ p t r : ℕ} {ε₀ ε : ℝ} (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1)
    (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * N) (hN₁ : N = 2 * (1 + p + 2 * (K * K * N₁)))
    (hp : 10 ^ 4 * p ≤ N)
    (hr : √ε₀ * N + 100 * (ε * N) ≤ r) (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ N) :
    r ≤ N₁ ∧ t ≤ N₁ - r ∧ (2 : ℝ) ≤ √ε₀ * N ∧ 4 + 6 * ε₀ * N ≤ (K * K * r : ℝ) ∧
      (K : ℝ) * (4 + 2 * ε₀ * N) + ε * N ≤ K * K * r ∧ 4 * (K : ℝ) ^ 2 ≤ ε * N ∧
      ε₀ ≤ ε ∧ 90 * (ε * N) + 4 * (ε₀ * N) + 70 ≤ r := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ :=
    sysNum_basic hK hε₀ hε hε₀ε hε1 hn
  have hk0 : (0 : ℝ) < (K : ℝ) ^ 2 := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have he0 : 0 ≤ ε * N := by positivity
  have hz0 : 0 ≤ ε₀ * N := by positivity
  have hze : ε₀ * N ≤ ε * N := mul_le_mul_of_nonneg_right b3 hN0
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hpR : 10 ^ 4 * (p : ℝ) ≤ N := by exact_mod_cast hp
  have hN₁R : (N : ℝ) = 2 * (1 + p + 2 * ((K : ℝ) * K * N₁)) := by exact_mod_cast hN₁
  have htrR : 10 ^ 4 * (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ N := by exact_mod_cast htr
  have hkN : (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ (K : ℝ) ^ 2 * N₁ := by
    have : (K : ℝ) * K * N₁ = (K : ℝ) ^ 2 * N₁ := by ring
    linarith
  have htrN : (t : ℝ) + r ≤ N₁ := le_of_mul_le_mul_left hkN hk0
  have htrN' : t + r ≤ N₁ := by exact_mod_cast htrN
  have e3 : 4 * (r : ℝ) ≤ (K : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right b1 hr0
  have hKK : (K : ℝ) * K * r = (K : ℝ) ^ 2 * r := by ring
  refine ⟨by omega, by omega, by linarith, by rw [hKK]; linarith, ?_, by linarith, b3,
    by linarith⟩
  have h1 : 2 * ((K : ℝ) * r) ≤ (K : ℝ) * ((K : ℝ) * r) :=
    mul_le_mul_of_nonneg_right hK2 (by positivity)
  have h2 : (K : ℝ) * (4 + 2 * ε₀ * N) ≤ K * r :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (r : ℝ) ≤ K * r := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ K) hr0
    linarith
  have h4 : (K : ℝ) * K * r = (K : ℝ) * ((K : ℝ) * r) := by ring
  rw [h4]
  linarith

end CKLOT
