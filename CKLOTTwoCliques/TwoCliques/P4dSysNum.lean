/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# Theorem 1.3.3, Step 3: concrete parameters for Lemma 2.7.3

`sysNum_basic`: consequences of the simple parameter hypotheses used by the concrete versions of
Lemmas 2.7.3–2.7.5 (`2 ≤ K`, `8K⁴ε₀ ≤ ε²`, `10⁹K⁴ε ≤ 1`, `10⁶K⁴ ≤ ε₀n`).

`sys273_num`: with `n ≤ 2D + 2`, `5D ≤ 3n`, `10⁴p ≤ n`, `D = p + 2K²L`, `|V₀| ≤ ε₀n`,
`e(A', B') ≤ ε₀n²`, `√ε₀ n + 100εn ≤ r` and `10⁴K²(t + r) ≤ n`, there are internal parameters
`δ, θ, Δ₀, η, c₀, c₂, S_max` satisfying all numerical hypotheses of `lemma_2_7_3`.
-/

namespace CKLOT

/-- Consequences of the parameter hypotheses. -/
theorem sysNum_basic {K N : ℕ} {ε₀ ε : ℝ} (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1)
    (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * N) :
    4 ≤ (K : ℝ) ^ 2 ∧ ε ≤ 1 / 10 ^ 10 ∧ ε₀ ≤ ε ∧
      10 ^ 10 * (K : ℝ) ^ 2 * (ε₀ * N) ≤ ε * N ∧
      10 ^ 9 * (K : ℝ) ^ 2 * (ε * N) ≤ N ∧ ε₀ * N ≤ √ε₀ * N ∧
      2 * (K : ℝ) ^ 2 * (√ε₀ * N) ≤ ε * N ∧ 10 ^ 6 * (K : ℝ) ^ 2 ≤ ε₀ * N ∧
      10 ^ 7 ≤ ε₀ * N ∧ ε₀ * N ≤ N ∧
      (K : ℝ) ^ 2 * (ε₀ * N) ≤ √ε₀ * N / 10 ^ 10 ∧ ε₀ * N ≤ √ε₀ * N / 10 ^ 10 := by
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hK4 : (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 := by ring
  have hk16 : (16 : ℝ) ≤ (K : ℝ) ^ 4 := by rw [hK4]; nlinarith
  have hkk : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by rw [hK4]; nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hεs : ε ≤ 1 / 10 ^ 10 := by
    have : 10 ^ 9 * 16 * ε ≤ 1 := le_trans (by nlinarith) hε1
    linarith
  have hε1' : ε ≤ 1 := hεs.trans (by norm_num)
  have hεε : ε ^ 2 ≤ ε / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_left hεs hε.le
    nlinarith
  have h8 : 10 ^ 10 * (K : ℝ) ^ 2 * ε₀ ≤ ε := by nlinarith
  have hε₀ε' : ε₀ ≤ ε := by nlinarith
  have hε₀1 : ε₀ ≤ 1 := hε₀ε'.trans hε1'
  have hsq0 := Real.sqrt_nonneg ε₀
  have hsq2 := Real.sq_sqrt hε₀.le
  have hsqle : ε₀ ≤ √ε₀ := by
    rw [Real.le_sqrt hε₀.le hε₀.le]; nlinarith
  have hksq : 2 * (K : ℝ) ^ 2 * √ε₀ ≤ ε := by
    have hsq : (2 * (K : ℝ) ^ 2 * √ε₀) ^ 2 ≤ ε ^ 2 := by
      have : (2 * (K : ℝ) ^ 2 * √ε₀) ^ 2 = 4 * (K : ℝ) ^ 4 * ε₀ := by
        rw [mul_pow, hsq2, hK4]; ring
      rw [this]; nlinarith
    have h0 : 0 ≤ 2 * (K : ℝ) ^ 2 * √ε₀ := by positivity
    nlinarith
  have hsqs : √ε₀ ≤ 1 / 10 ^ 10 := by nlinarith
  have hsqN : 0 ≤ √ε₀ * N := by positivity
  have hε₀sq : ε₀ = √ε₀ * √ε₀ := (Real.mul_self_sqrt hε₀.le).symm
  refine ⟨hk4, hεs, hε₀ε', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h8 hN0; linarith
  · have h1 : 10 ^ 9 * (K : ℝ) ^ 2 * ε ≤ 1 := le_trans (by nlinarith) hε1
    have := mul_le_mul_of_nonneg_right h1 hN0; linarith
  · exact mul_le_mul_of_nonneg_right hsqle hN0
  · have := mul_le_mul_of_nonneg_right hksq hN0; linarith
  · nlinarith
  · nlinarith
  · have := mul_le_mul_of_nonneg_right hε₀1 hN0; linarith
  · have h1 : (K : ℝ) ^ 2 * √ε₀ ≤ 1 / 10 ^ 10 := by linarith
    have h2 : (K : ℝ) ^ 2 * (ε₀ * N) = ((K : ℝ) ^ 2 * √ε₀) * (√ε₀ * N) := by
      have hs : ε₀ * (N : ℝ) = √ε₀ * (√ε₀ * N) := by rw [← mul_assoc, Real.mul_self_sqrt hε₀.le]
      rw [hs]; ring
    rw [h2]
    have := mul_le_mul_of_nonneg_right h1 hsqN
    linarith
  · have h2 : ε₀ * (N : ℝ) = √ε₀ * (√ε₀ * N) := by rw [← mul_assoc, Real.mul_self_sqrt hε₀.le]
    rw [h2]
    have := mul_le_mul_of_nonneg_right hsqs hsqN
    linarith

set_option maxHeartbeats 2000000 in
/-- **The numerical hypotheses of Lemma 2.7.3.** -/
theorem sys273_num {K N D p L t r V0 X : ℕ} {ε₀ ε : ℝ} (hK : 2 ≤ K) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hε₀ε : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) (hε1 : 10 ^ 9 * (K : ℝ) ^ 4 * ε ≤ 1)
    (hn : 10 ^ 6 * (K : ℝ) ^ 4 ≤ ε₀ * N) (hDn : N ≤ 2 * D + 2) (hD5 : 5 * D ≤ 3 * N)
    (hp : 10 ^ 4 * p ≤ N) (hDL : D = p + 2 * K ^ 2 * L) (hV0 : (V0 : ℝ) ≤ ε₀ * N)
    (hX : (X : ℝ) ≤ ε₀ * (N : ℝ) ^ 2) (hr : √ε₀ * N + 100 * (ε * N) ≤ r)
    (htr : 10 ^ 4 * K ^ 2 * (t + r) ≤ N) :
    ∃ (δ θ Δ₀ η c₀ c₂ : ℕ) (Smax : ℝ),
      4 * (K : ℝ) ^ 2 ≤ ε * N ∧ 4 * ε < 1 ∧ 4 * ε * N / K ^ 2 ≤ δ ∧
      2 * (K : ℝ) ^ 2 * L ≤ (1 - 4 * ε) * N ∧
      ((D : ℝ) / 2 + 2 * ε * N) / K ^ 2 + V0 + δ + 1 ≤ Δ₀ ∧
      2 * L + 4 * (V0 + 1) ≤ 4 * θ ∧ (N : ℝ) ≤ Smax ∧
      (K : ℝ) ^ 2 * (2 * L + 3 * Δ₀ + 3 + K ^ 2 * (δ + 1)) ≤ (1 - 4 * ε) * Smax ∧
      11 * (D : ℝ) + 80 * ε * N + 40 * K ^ 2 * (V0 + δ + 2) ≤ 40 * K ^ 2 * θ ∧
      160 * ε * Smax + 40 * (K : ℝ) ^ 4 * (δ + 1) + 80 ≤ D ∧
      (V0 + 4 * ε * N) / K ^ 2 + K ^ 2 * (δ + 1) ≤ (η : ℝ) ∧
      ε₀ ≤ 1 / 64 ∧ ε₀ * N ≤ c₀ ∧ V0 + 1 ≤ θ ∧ c₀ ≤ θ ∧
      Δ₀ + θ + 4 * c₀ + 2 * (t + r) ≤ 2 * L + 4 ∧ 3 * (θ + 1) + 2 * (t + r) ≤ 2 * L ∧
      (((X + (θ + 1)) / (θ + 1) + 2 * V0 : ℕ) : ℝ) ≤ √ε₀ * N / 2 ∧
      L = (L - r) + r ∧ t + r ≤ L ∧ δ + 1 ≤ r ∧
      √ε₀ * N + η + (δ + 1) ≤ (r : ℝ) ∧ 4 * (V0 : ℝ) + √ε₀ * N ≤ c₂ ∧
      2 * (V0 + c₀) + (c₂ + 2 * V0) + K * K * (r + (δ + 1)) < 2 * (K * K * r) := by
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
  have hD5R : 5 * (D : ℝ) ≤ 3 * N := by exact_mod_cast hD5
  have hpR : 10 ^ 4 * (p : ℝ) ≤ N := by exact_mod_cast hp
  have hDLR : (D : ℝ) = p + 2 * (K : ℝ) ^ 2 * L := by exact_mod_cast hDL
  have htrR : 10 ^ 4 * (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ N := by exact_mod_cast htr
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hkt0 : 0 ≤ (K : ℝ) ^ 2 * t := by positivity
  -- δ
  have hδx : 0 ≤ 4 * ε * N / (K : ℝ) ^ 2 := by positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ, δ = ⌈4 * ε * N / (K : ℝ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hδlo : 4 * ε * N / (K : ℝ) ^ 2 ≤ δ := hδdef ▸ Nat.le_ceil _
  have hδhi : (δ : ℝ) < 4 * ε * N / (K : ℝ) ^ 2 + 1 := hδdef ▸ Nat.ceil_lt_add_one hδx
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hkδ0 : 0 ≤ (K : ℝ) ^ 2 * δ := by positivity
  have hkδ : (K : ℝ) ^ 2 * δ ≤ 4 * (ε * N) + (K : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hδhi.le hk0.le
    have h' : (K : ℝ) ^ 2 * (4 * ε * N / (K : ℝ) ^ 2 + 1) = 4 * (ε * N) + (K : ℝ) ^ 2 := by
      field_simp
    linarith
  have hδe : (δ : ℝ) ≤ ε * N + 1 := by
    have : 4 * ε * N / (K : ℝ) ^ 2 ≤ ε * N := by
      rw [div_le_iff₀ hk0]
      have := mul_le_mul_of_nonneg_left b1 he0
      linarith
    linarith
  have hzδ : ε₀ * N ≤ δ := by
    have : ε₀ * N ≤ 4 * ε * N / (K : ℝ) ^ 2 := by
      rw [le_div_iff₀ hk0]; linarith
    linarith
  -- c₀
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀ : ℕ, c₀ = ⌈ε₀ * N⌉₊ := ⟨_, rfl⟩
  have hc₀lo : ε₀ * N ≤ c₀ := hc₀def ▸ Nat.le_ceil _
  have hc₀hi : (c₀ : ℝ) < ε₀ * N + 1 := hc₀def ▸ Nat.ceil_lt_add_one hz0
  have hkc₀ : (K : ℝ) ^ 2 * c₀ ≤ (K : ℝ) ^ 2 * (ε₀ * N + 1) :=
    mul_le_mul_of_nonneg_left hc₀hi.le hk0.le
  -- θ
  have hxθ0 : 0 ≤ (11 * D + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2)) / (40 * (K : ℝ) ^ 2) := by
    positivity
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℕ,
      θ = ⌈(11 * D + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2)) / (40 * (K : ℝ) ^ 2)⌉₊ :=
    ⟨_, rfl⟩
  have hθlo := hθdef ▸ Nat.le_ceil
    ((11 * D + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2)) / (40 * (K : ℝ) ^ 2))
  have hθhi := hθdef ▸ Nat.ceil_lt_add_one hxθ0
  have hθ0 : (0 : ℝ) ≤ θ := Nat.cast_nonneg _
  have hk40 : (0 : ℝ) < 40 * (K : ℝ) ^ 2 := by linarith
  have hkθlo : 11 * (D : ℝ) + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2) ≤
      40 * (K : ℝ) ^ 2 * θ := by
    have := (div_le_iff₀ hk40).mp hθlo
    linarith
  have hkθhi : 40 * (K : ℝ) ^ 2 * θ ≤
      11 * (D : ℝ) + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2) + 40 * (K : ℝ) ^ 2 := by
    have h1 : 40 * (K : ℝ) ^ 2 * ((11 * D + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2)) /
        (40 * (K : ℝ) ^ 2) + 1) =
        11 * D + 80 * ε * N + 40 * (K : ℝ) ^ 2 * (V0 + δ + 2) + 40 * (K : ℝ) ^ 2 := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left hθhi.le hk40.le
    linarith
  have hθV : (V0 : ℝ) + δ + 2 ≤ θ := by
    have h1 : 40 * (K : ℝ) ^ 2 * ((V0 : ℝ) + δ + 2) ≤ 40 * (K : ℝ) ^ 2 * θ := by linarith
    exact le_of_mul_le_mul_left h1 hk40
  -- Δ₀
  have hxΔ0 : 0 ≤ ((D : ℝ) / 2 + 2 * ε * N) / (K : ℝ) ^ 2 + V0 + δ + 1 := by positivity
  obtain ⟨Δ₀, hΔdef⟩ : ∃ Δ₀ : ℕ,
      Δ₀ = ⌈((D : ℝ) / 2 + 2 * ε * N) / (K : ℝ) ^ 2 + V0 + δ + 1⌉₊ := ⟨_, rfl⟩
  have hΔlo := hΔdef ▸ Nat.le_ceil (((D : ℝ) / 2 + 2 * ε * N) / (K : ℝ) ^ 2 + V0 + δ + 1)
  have hΔhi := hΔdef ▸ Nat.ceil_lt_add_one hxΔ0
  have hkΔ : (K : ℝ) ^ 2 * Δ₀ ≤
      D / 2 + 2 * (ε * N) + (K : ℝ) ^ 2 * V0 + (K : ℝ) ^ 2 * δ + 2 * (K : ℝ) ^ 2 := by
    have h1 : (K : ℝ) ^ 2 * (((D : ℝ) / 2 + 2 * ε * N) / (K : ℝ) ^ 2 + V0 + δ + 1 + 1) =
        D / 2 + 2 * (ε * N) + (K : ℝ) ^ 2 * V0 + (K : ℝ) ^ 2 * δ + 2 * (K : ℝ) ^ 2 := by
      field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left hΔhi.le hk0.le
    linarith
  -- η
  have hxη0 : 0 ≤ (V0 + 4 * ε * N) / (K : ℝ) ^ 2 + (K : ℝ) ^ 2 * (δ + 1) := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ, η = ⌈(V0 + 4 * ε * N) / (K : ℝ) ^ 2 + (K : ℝ) ^ 2 * (δ + 1)⌉₊ :=
    ⟨_, rfl⟩
  have hηlo := hηdef ▸ Nat.le_ceil ((V0 + 4 * ε * N) / (K : ℝ) ^ 2 + (K : ℝ) ^ 2 * (δ + 1))
  have hηhi := hηdef ▸ Nat.ceil_lt_add_one hxη0
  have hηb : (η : ℝ) ≤ ε₀ * N + 5 * (ε * N) + 2 * (K : ℝ) ^ 2 + 1 := by
    have h1 : (V0 + 4 * ε * N) / (K : ℝ) ^ 2 ≤ (V0 + 4 * ε * N) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) b1
    linarith
  -- c₂
  have hxc₂0 : 0 ≤ 4 * (V0 : ℝ) + √ε₀ * N := by positivity
  obtain ⟨c₂, hc₂def⟩ : ∃ c₂ : ℕ, c₂ = ⌈4 * (V0 : ℝ) + √ε₀ * N⌉₊ := ⟨_, rfl⟩
  have hc₂lo := hc₂def ▸ Nat.le_ceil (4 * (V0 : ℝ) + √ε₀ * N)
  have hc₂hi := hc₂def ▸ Nat.ceil_lt_add_one hxc₂0
  -- S_max
  obtain ⟨XS, hXS⟩ : ∃ XS : ℝ, XS = (K : ℝ) ^ 2 * (2 * L + 3 * Δ₀ + 3 + (K : ℝ) ^ 2 * (δ + 1)) :=
    ⟨_, rfl⟩
  have hkkδ : (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 * δ) ≤ (K : ℝ) ^ 2 * (4 * (ε * N) + (K : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hkδ hk0.le
  have hXS0 : 0 ≤ XS := by rw [hXS]; positivity
  have hXSb : XS ≤ 3 * N := by rw [hXS]; linarith
  have hεXS : ε * XS ≤ ε * (3 * N) := mul_le_mul_of_nonneg_left hXSb hε.le
  -- the multiplied forms of the counting inequalities
  have hcapR : (K : ℝ) ^ 2 * ((Δ₀ : ℝ) + θ + 4 * c₀ + 2 * (t + r)) ≤ (K : ℝ) ^ 2 * (2 * L + 4) := by
    linarith
  have hcountR : (K : ℝ) ^ 2 * (3 * ((θ : ℝ) + 1) + 2 * (t + r)) ≤ (K : ℝ) ^ 2 * (2 * L) := by
    linarith
  have hrL : (K : ℝ) ^ 2 * ((t : ℝ) + r) ≤ (K : ℝ) ^ 2 * L := by linarith
  have hNθ : (N : ℝ) ≤ 8 * (K : ℝ) ^ 2 * ((θ : ℝ) + 1) := by linarith
  refine ⟨δ, θ, Δ₀, η, c₀, c₂, N + 2 * XS, by linarith, by linarith, hδlo, by linarith, hΔlo,
    ?_, by linarith, by linarith, hkθlo, by linarith, hηlo, by linarith, hc₀lo,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, hc₂lo, ?_⟩
  · -- hθ4
    have h1 : (K : ℝ) ^ 2 * (2 * L + 4 * (V0 + 1)) ≤ (K : ℝ) ^ 2 * (4 * θ) := by linarith
    have h2 := le_of_mul_le_mul_left h1 hk0
    exact_mod_cast h2
  · have : ((V0 + 1 : ℕ) : ℝ) ≤ θ := by push_cast; linarith
    exact_mod_cast this
  · have : (c₀ : ℝ) ≤ θ := by linarith
    exact_mod_cast this
  · have h2 := le_of_mul_le_mul_left hcapR hk0
    exact_mod_cast h2
  · have h2 := le_of_mul_le_mul_left hcountR hk0
    exact_mod_cast h2
  · -- hsize
    have hθ1 : 0 < θ + 1 := Nat.succ_pos _
    rw [Nat.add_div_right _ hθ1]
    push_cast
    have hdiv : ((X / (θ + 1) : ℕ) : ℝ) ≤ (X : ℝ) / ((θ : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := θ + 1)
      push_cast at this; exact this
    have hXd : (X : ℝ) / ((θ : ℝ) + 1) ≤ 8 * ((K : ℝ) ^ 2 * (ε₀ * N)) := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hNθ hz0
      have hX' : (X : ℝ) ≤ ε₀ * N * N := by rw [mul_assoc, ← sq]; exact hX
      linarith
    linarith
  · exact (Nat.sub_add_cancel (by
      have h1 : (r : ℝ) ≤ L := le_of_mul_le_mul_left (by linarith) hk0
      exact_mod_cast h1)).symm
  · have h1 : ((t + r : ℕ) : ℝ) ≤ L := by
      push_cast; exact le_of_mul_le_mul_left hrL hk0
    exact_mod_cast h1
  · have h1 : ((δ + 1 : ℕ) : ℝ) ≤ r := by push_cast; linarith
    exact_mod_cast h1
  · -- hm
    have h1 : ((2 * (V0 + c₀) + (c₂ + 2 * V0) + K * K * (r + (δ + 1)) : ℕ) : ℝ) <
        ((2 * (K * K * r) : ℕ) : ℝ) := by
      push_cast
      have e3 : 4 * (r : ℝ) ≤ (K : ℝ) ^ 2 * r := mul_le_mul_of_nonneg_right b1 hr0
      have hKK : (K : ℝ) * K = (K : ℝ) ^ 2 := by ring
      rw [hKK]
      linarith
    exact_mod_cast h1

end CKLOT
