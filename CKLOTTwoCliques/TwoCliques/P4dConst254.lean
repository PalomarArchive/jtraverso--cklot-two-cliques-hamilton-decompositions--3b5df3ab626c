/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# P4d constants: the numbers of Lemma 2.5.4 in the second application

`p4d_254_nums`: with `K₂ = 2K' + 1`, `K₂ m₂ = |A|`, `D = q + 2P + 2K₂²L₂`,
`μ₀ = 1 − ((X − ε₀n)/K₂ − K₂²r_s)/m₂`, `θ = (K₂²r_s + 2ε₀n/K₂)/m₂` (`X = D + 2r − q − 2P`),
`r' = P''/(m₂/Lℓ) + 1`, `ρ = γ/(10K_c)`, `p = 10¹⁰/K₂` and the hierarchy `10¹³K_c ≤ γK₂`,
`(δ + 100ε₃)·10²⁰K₂⁴K_c ≤ γ`, `10²⁰K₂⁴K_c ≤ γδn` (`δ = √ε₀`), all numerical hypotheses of
`exists_h3` (Lemma 2.5.4) in `p4d_second_half` hold. The slack of the group bound is
`2r/K₂ ≈ 2γ|A|/(K_c K₂)` against `ρ m₂ = γ|A|/(10 K_c K₂)`, `3L₂ ≲ 1.5n/K₂²` and smaller terms.
-/

namespace CKLOT

/-- Nat bounds for the group parameters. -/
theorem p4d_grp_bounds (K' L₂ rs : ℕ) (hK' : 1 ≤ K') :
    (2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) ≤ 3 * L₂ + 2 * (2 * K' + 1) ∧
    (2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) ≤
      2 * (2 * K' + 1) * L₂ + 3 * L₂ + 2 * (2 * K' + 1) := by
  have h1 : (2 * K' + 1) * (L₂ - rs) / K' ≤ 2 * L₂ + L₂ / K' := by
    have : (2 * K' + 1) * (L₂ - rs) ≤ L₂ + K' * (2 * L₂) := by
      have := Nat.mul_le_mul_left (2 * K' + 1) (Nat.sub_le L₂ rs)
      nlinarith
    calc (2 * K' + 1) * (L₂ - rs) / K' ≤ (L₂ + K' * (2 * L₂)) / K' := Nat.div_le_div_right this
      _ = L₂ / K' + 2 * L₂ := Nat.add_mul_div_left _ _ (by omega)
      _ = 2 * L₂ + L₂ / K' := by ring
  have h2 : L₂ / K' ≤ L₂ := Nat.div_le_self _ _
  have h3 : (2 * K' + 1) * (L₂ / K') ≤ 3 * L₂ := by
    have := Nat.mul_div_le L₂ K'
    have : (2 * K' + 1) * (L₂ / K') ≤ 3 * (K' * (L₂ / K')) := by
      have : 1 * (L₂ / K') ≤ K' * (L₂ / K') := Nat.mul_le_mul_right _ hK'
      nlinarith
    omega
  refine ⟨by omega, ?_⟩
  calc (2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) ≤
        (2 * K' + 1) * (2 * L₂ + L₂ / K' + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (2 * K' + 1) * L₂ + (2 * K' + 1) * (L₂ / K') + 2 * (2 * K' + 1) := by ring
    _ ≤ 2 * (2 * K' + 1) * L₂ + 3 * L₂ + 2 * (2 * K' + 1) := by omega


set_option maxHeartbeats 8000000 in
/-- **The numbers of Lemma 2.5.4** (second application). -/
theorem p4d_254_nums {K' L₂ rs Lℓ r' m₂ a n D q P r E : ℕ} {ε₀ δ ε₃ γ Kc ρ p θ μ₀ : ℝ}
    (hK' : 2 ≤ K') (ha : (2 * K' + 1) * m₂ = a) (hn2a : 2 * a ≤ n) (hna : (n : ℝ) ≤ 3 * a)
    (hD1 : n ≤ 2 * D + 2) (hD2 : (D : ℝ) ≤ a + 2 * (ε₀ * n))
    (hDL : D = q + 2 * P + 2 * (2 * K' + 1) ^ 2 * L₂)
    (hq : 2 * (ε₀ * n) + 2 ≤ (q : ℝ)) (hq' : (q : ℝ) ≤ 6 * (ε₀ * n) + 1)
    (hrP : r ≤ P) (hP : (P : ℝ) ≤ a / 10 ^ 10) (hr : γ * a / Kc - 1 ≤ r)
    (hE : (E : ℝ) ≤ ε₀ * n)
    (hε₀ : 0 ≤ ε₀) (hsq : √ε₀ = δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 7) (hε₃ : 0 ≤ ε₃)
    (hrs : (rs : ℝ) ≤ δ * n + 100 * (ε₃ * n) + 1)
    (hLℓ1 : δ * n ≤ Lℓ) (hLℓ2 : (Lℓ : ℝ) ≤ δ * n + 1)
    (hr' : r' = ((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1)) / (m₂ / Lℓ) + 1)
    (hKc : 1 ≤ Kc) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hρ : ρ = γ / (10 * Kc)) (hp : p = 10 ^ 10 / ((2 * K' + 1 : ℕ) : ℝ))
    (hK₂γ : 10 ^ 13 * Kc ≤ γ * ((2 * K' + 1 : ℕ) : ℝ))
    (hsmall : (δ + 100 * ε₃) * (10 ^ 20 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * Kc) ≤ γ)
    (hbig : 10 ^ 20 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * Kc ≤ γ * (δ * n))
    (hcp : δ * (2 * ((2 * K' + 1 : ℕ) : ℝ)) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3)
    (hμ₀ : μ₀ = 1 - (((D : ℝ) + 2 * r - q - 2 * P - ε₀ * n) / ((2 * K' + 1 : ℕ) : ℝ) -
      ((2 * K' + 1 : ℕ) : ℝ) * (((2 * K' + 1 : ℕ) : ℝ) * rs)) / m₂)
    (hθ : θ = (((2 * K' + 1 : ℕ) : ℝ) * (((2 * K' + 1 : ℕ) : ℝ) * rs) +
      2 * (ε₀ * n) / ((2 * K' + 1 : ℕ) : ℝ)) / m₂) :
    (1 - μ₀ - θ) * m₂ + 2 * ((2 * K' + 1) * ((2 * K' + 1) * rs)) ≤
        ((D : ℝ) + 2 * r - q - 2 * P - 3 * (ε₀ * n)) / ((2 * K' + 1 : ℕ) : ℝ) ∧
    ((D : ℝ) + 2 * r - q - 2 * P + ε₀ * n) / ((2 * K' + 1 : ℕ) : ℝ) ≤ (1 - μ₀ + θ) * m₂ ∧
    √ε₀ * n / 2 + E ≤ Lℓ ∧
    (2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) ≤ r' * (m₂ / Lℓ) ∧
    0 ≤ θ ∧ 0 ≤ μ₀ ∧ μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m₂ ≤ (1 / 10240) ^ 2 / 4 ∧
    (((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) ≤
      (1 / 10240) ^ 2 * p * m₂ / 4 ∧
    ((2 * Lℓ : ℕ) : ℝ) ≤ m₂ / 16 ∧
    θ + 2 * p + (2 * (((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) + 2) / m₂ ≤
      ρ / 8 ∧
    ρ ≤ 1 / 8 ∧
    (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) : ℕ) : ℝ) ≤
      (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ ∧
    256 / p ^ 2 ≤ m₂ ∧
    √ε₀ * n / 2 ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m₂ := by
  -- the scale
  set K : ℝ := ((2 * K' + 1 : ℕ) : ℝ) with hK
  have hKK' : K = 2 * (K' : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hK'R : (2 : ℝ) ≤ K' := by exact_mod_cast hK'
  have hK5 : (5 : ℝ) ≤ K := by linarith
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hKK'3 : K ≤ 3 * K' := by linarith
  have hε₀δ : ε₀ = δ * δ := by rw [← hsq, ← sq, Real.sq_sqrt hε₀]
  have hε₀δ' : ε₀ ≤ δ / 10 ^ 7 := by
    rw [hε₀δ]
    have := mul_le_mul_of_nonneg_left hδ hδ0.le
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ha0' : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hKc0 : (0 : ℝ) ≤ Kc := by linarith
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK1 (by norm_num)
  have hK23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK25 : (25 : ℝ) ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hK5 2; norm_num at this; linarith
  have hKcK4 : K ^ 4 ≤ K ^ 4 * Kc := le_mul_of_one_le_right (by positivity) hKc
  have hγδn : γ * (δ * n) ≤ δ * n := mul_le_of_le_one_left (by positivity) hγ1
  have hδn : δ * n ≤ n / 10 ^ 7 := by
    have := mul_le_mul_of_nonneg_right hδ hn0; linarith
  have hδnpos : 10 ^ 20 * K ^ 4 * Kc ≤ δ * n := by linarith
  have hδn1 : (10 : ℝ) ^ 20 ≤ δ * n := by linarith
  have hn1 : (10 : ℝ) ^ 27 ≤ n := by linarith
  have ha1 : (10 : ℝ) ^ 26 ≤ a := by linarith
  have ha2 : (a : ℝ) ≤ n / 2 := by
    have : ((2 * a : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2a
    push_cast at this; linarith
  have hDlo : (n : ℝ) / 2 - 1 ≤ D := by
    have : ((n : ℕ) : ℝ) ≤ ((2 * D + 2 : ℕ) : ℝ) := by exact_mod_cast hD1
    push_cast at this; linarith
  have hm₂ : K * m₂ = a := by rw [hK]; exact_mod_cast ha
  have hm₂0 : (0 : ℝ) < m₂ := by
    by_contra h; push Not at h
    have : K * m₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  -- `ε₀ n`, `r_s`
  have he1 : ε₀ * n ≤ δ * n / 10 ^ 7 := by
    have := mul_le_mul_of_nonneg_right hε₀δ' hn0; linarith
  have hsmall' : δ * (10 ^ 20 * K ^ 4 * Kc) + 100 * ε₃ * (10 ^ 20 * K ^ 4 * Kc) ≤ γ := by
    linarith
  have hε₃X : 0 ≤ 100 * ε₃ * (10 ^ 20 * K ^ 4 * Kc) := by positivity
  have hsm1 : δ * (10 ^ 20 * K ^ 4 * Kc) ≤ γ := by linarith
  have hrsK : 10 ^ 20 * K ^ 4 * Kc * rs ≤ 2 * (γ * n) := by
    have h1 := mul_le_mul_of_nonneg_left hrs (by positivity : (0:ℝ) ≤ 10 ^ 20 * K ^ 4 * Kc)
    have h2 := mul_le_mul_of_nonneg_right hsmall hn0
    have h3 : 10 ^ 20 * K ^ 4 * Kc ≤ γ * n := by
      have := mul_le_mul_of_nonneg_left hδn (hγ0.le)
      have : γ * (n / 10 ^ 7) ≤ γ * n := by
        have := mul_le_mul_of_nonneg_left (by linarith : (n:ℝ) / 10 ^ 7 ≤ n) hγ0.le; linarith
      linarith
    linarith
  have hrs0 : (0 : ℝ) ≤ rs := Nat.cast_nonneg _
  have hγa : γ * n ≤ 3 * (γ * a) := by
    have := mul_le_mul_of_nonneg_left hna hγ0.le; linarith
  have hKa : 10 ^ 26 * K ^ 4 * Kc ≤ γ * a := by
    have h1 := mul_le_mul_of_nonneg_left hδn hγ0.le
    linarith
  have hδK : δ * (10 ^ 20 * K ^ 4) ≤ γ / Kc := by
    rw [le_div_iff₀ (by linarith)]; linarith
  -- `L₂`
  have hy : 2 * K ^ 2 * L₂ = (D : ℝ) - q - 2 * P := by
    have : ((D : ℕ) : ℝ) = q + 2 * P + 2 * ((2 * K' + 1 : ℕ) : ℝ) ^ 2 * L₂ := by
      rw [hDL]; push_cast; ring
    rw [hK]; linarith
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hy1 : 2 * K ^ 2 * L₂ ≤ n := by linarith
  have hy2 : (n : ℝ) / 4 ≤ 2 * K ^ 2 * L₂ := by linarith
  have hL₂0 : (0 : ℝ) ≤ L₂ := Nat.cast_nonneg _
  -- the group parameters
  obtain ⟨hg1, hg2⟩ := p4d_grp_bounds K' L₂ rs (by omega)
  have hP''R : ((((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ)) : ℝ) ≤
      3 * L₂ + 2 * K := by
    have : ((((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ)) : ℝ) ≤
        ((3 * L₂ + 2 * (2 * K' + 1) : ℕ) : ℝ) := by exact_mod_cast hg1
    rw [hKK']; push_cast at this ⊢; linarith
  have hGR : (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) : ℕ) : ℝ) ≤
      2 * K * L₂ + 3 * L₂ + 2 * K := by
    have : (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) : ℕ) : ℝ) ≤
        ((2 * (2 * K' + 1) * L₂ + 3 * L₂ + 2 * (2 * K' + 1) : ℕ) : ℝ) := by exact_mod_cast hg2
    rw [hKK']; push_cast at this ⊢; linarith
  -- `K² L₂ ≤ n/2`, so `3 L₂ ≤ 4.5 a / K²`; `K ≤ a / (10²⁶ K³)`
  have h3y : 3 * L₂ * (K ^ 2) ≤ 9 / 2 * a := by linarith
  have hK3a : 10 ^ 26 * K ^ 3 ≤ a := by
    have h1 : K ^ 3 ≤ K ^ 4 * Kc := hK34.trans hKcK4
    have h2 : γ * a ≤ a := mul_le_of_le_one_left ha0' hγ1
    linarith
  -- `δ K 10²⁰ ≤ 1`, `δ K² Kc 10²⁰ ≤ γ`
  have hKK4 : K ≤ K ^ 4 * Kc := (hK2.trans (hK23.trans hK34)).trans hKcK4
  have hδK1 : δ * K * 10 ^ 20 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hKK4 hδ0.le
    linarith
  have hδK2 : δ * (K ^ 2 * Kc) * 10 ^ 20 ≤ γ := by
    have h1 : K ^ 2 * Kc ≤ K ^ 4 * Kc := mul_le_mul_of_nonneg_right (hK23.trans hK34) hKc0
    have := mul_le_mul_of_nonneg_left h1 hδ0.le
    linarith
  have hδKc : δ * Kc * 10 ^ 20 ≤ γ := by
    have h1 : Kc ≤ K ^ 4 * Kc := le_mul_of_one_le_left hKc0 (by linarith)
    have := mul_le_mul_of_nonneg_left h1 hδ0.le
    linarith
  -- `Lℓ`, `w = m₂ / Lℓ`
  have hLℓ0 : (1 : ℝ) ≤ Lℓ := by linarith
  have hLℓpos : 0 < Lℓ := by exact_mod_cast (show (0 : ℝ) < Lℓ by linarith)
  have hδnK : δ * n * K ≤ 3 * a / 10 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hδK1 hn0
    linarith
  have hLℓm : 32 * (Lℓ : ℝ) * K ≤ a := by
    have h1 := mul_le_mul_of_nonneg_right hLℓ2 (by linarith : (0:ℝ) ≤ K)
    linarith
  have hLℓm2 : 32 * (Lℓ : ℝ) ≤ m₂ := by
    have h1 : 32 * (Lℓ : ℝ) * K ≤ m₂ * K := by linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hLℓm' : ((2 * Lℓ : ℕ) : ℝ) ≤ m₂ / 16 := by
    push_cast; rw [le_div_iff₀ (by norm_num)]; linarith
  set w := m₂ / Lℓ with hw
  have hwR : (m₂ : ℝ) ≤ (w + 1) * Lℓ := by
    have h1 := Nat.lt_div_mul_add (a := m₂) hLℓpos
    have h2 : ((m₂ : ℕ) : ℝ) < ((m₂ / Lℓ * Lℓ + Lℓ : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2; rw [← hw] at h2; linarith
  have hw2 : (m₂ : ℝ) ≤ 2 * w * Lℓ := by
    have : (1 : ℝ) * Lℓ ≤ w * Lℓ := by
      have h1 : (32 : ℝ) * Lℓ ≤ (w + 1) * Lℓ := by linarith
      have h2 : (32 : ℝ) ≤ w + 1 := le_of_mul_le_mul_right h1 (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hw0 : 0 < w := by
    have : (0 : ℝ) < w * Lℓ := by linarith
    have : (0 : ℝ) < w := pos_of_mul_pos_left this (by linarith)
    exact_mod_cast this
  have hwR0 : (0 : ℝ) < w := by exact_mod_cast hw0
  -- `r'`
  set P'' := (2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) with hP''
  have hu : (r' : ℝ) ≤ 2 * Lℓ + 1 := by
    have h1 : (r' : ℝ) ≤ (P'' : ℝ) / w + 1 := by
      rw [hr']; push_cast
      have := Nat.cast_div_le (α := ℝ) (m := P'') (n := w)
      linarith
    have h2 : (P'' : ℝ) / w ≤ 2 * Lℓ := by
      rw [div_le_iff₀ hwR0]
      -- `P'' ≤ 3 L₂ + 2K ≤ a / K = m₂ ≤ 2 w Lℓ`
      have h3 : (3 * L₂ + 2 * K) * K ≤ a := by
        have h4 : 3 * L₂ * K * 5 ≤ 3 * L₂ * K * K := mul_le_mul_of_nonneg_left hK5 (by positivity)
        have h5 : K ^ 2 ≤ K ^ 3 := hK23
        linarith
      have h4 : (3 * L₂ + 2 * K) ≤ m₂ := by
        have : (3 * L₂ + 2 * K) * K ≤ m₂ * K := by linarith
        exact le_of_mul_le_mul_right this (by linarith)
      linarith
    linarith
  have hu0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
  have hKu : (K' : ℝ) * r' ≤ K * (2 * δ * n + 3) := by
    have h1 : (K' : ℝ) * r' ≤ K * r' := mul_le_mul_of_nonneg_right (by linarith) hu0
    have h2 : K * r' ≤ K * (2 * Lℓ + 1) := mul_le_mul_of_nonneg_left hu (by linarith)
    have h3 : K * (2 * Lℓ + 1) ≤ K * (2 * δ * n + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hKKu : K * ((K' : ℝ) * r') ≤ K ^ 2 * (2 * δ * n + 3) := by
    have := mul_le_mul_of_nonneg_left hKu (by linarith : (0:ℝ) ≤ K)
    linarith
  -- the scale `S = γ a / Kc`: the small terms
  have hS1 : 3 * L₂ * K * Kc * 10 ^ 13 ≤ 9 / 2 * (γ * a) := by
    have h1 := mul_le_mul_of_nonneg_left hK₂γ (by positivity : (0:ℝ) ≤ 3 * L₂ * K)
    have h2 := mul_le_mul_of_nonneg_left h3y hγ0.le
    linarith
  have hS2 : K ^ 2 * Kc * 10 ^ 26 ≤ γ * a := by
    have h1 : K ^ 2 * Kc ≤ K ^ 4 * Kc := mul_le_mul_of_nonneg_right (hK23.trans hK34) hKc0
    linarith
  have hS3 : K ^ 3 * rs * Kc * 10 ^ 20 ≤ 6 * (γ * a) := by
    have h1 : K ^ 3 * rs * Kc ≤ K ^ 4 * Kc * rs := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK34 hKc0) hrs0
      linarith
    linarith
  have hS4 : K ^ 2 * (2 * δ * n + 3) * Kc * 10 ^ 19 ≤ γ * a := by
    have h1 := mul_le_mul_of_nonneg_right hδK2 hn0
    linarith
  have hS5 : ε₀ * n * Kc * 10 ^ 26 ≤ γ * a := by
    have h1 := mul_le_mul_of_nonneg_right hδKc hn0
    have h2 := mul_le_mul_of_nonneg_right he1 hKc0
    linarith
  have hS6 : (2 : ℝ) * Kc * 10 ^ 26 ≤ γ * a := by
    have : 2 * Kc ≤ K ^ 4 * Kc := mul_le_mul_of_nonneg_right (by linarith) hKc0
    linarith
  -- `X = D + 2r - q - 2P`
  have hX : (D : ℝ) + 2 * r - q - 2 * P = 2 * K ^ 2 * L₂ + 2 * r := by linarith
  have hrR : γ * a / Kc - 1 ≤ (r : ℝ) := hr
  have hra : γ * a ≤ (r + 1) * Kc := by
    have := (div_le_iff₀ (by linarith : (0:ℝ) < Kc)).mp (by linarith : γ * a / Kc ≤ r + 1)
    linarith
  have hrP' : (r : ℝ) ≤ P := by exact_mod_cast hrP
  have hKK'e : (2 * (K' : ℝ) + 1) = K := hKK'.symm
  have hKm : K * m₂ ≠ 0 := by positivity
  have hm₂ne : (m₂ : ℝ) ≠ 0 := hm₂0.ne'
  have hKne : K ≠ 0 := by positivity
  -- the two degree conditions (equalities)
  have hc1 : (1 - μ₀ - θ) * m₂ + 2 * ((2 * K' + 1) * ((2 * K' + 1) * rs)) ≤
      ((D : ℝ) + 2 * r - q - 2 * P - 3 * (ε₀ * n)) / ((2 * K' + 1 : ℕ) : ℝ) := by
    rw [hKK'e, ← hK, hμ₀, hθ]
    apply le_of_eq
    field_simp
    ring
  have hc2 : ((D : ℝ) + 2 * r - q - 2 * P + ε₀ * n) / ((2 * K' + 1 : ℕ) : ℝ) ≤
      (1 - μ₀ + θ) * m₂ := by
    rw [← hK, hμ₀, hθ]
    apply le_of_eq
    field_simp
    ring
  -- `Lℓ`
  have hc3 : √ε₀ * n / 2 + E ≤ Lℓ := by
    rw [hsq]; linarith
  have hc4 : P'' ≤ r' * w := by
    rw [hr', mul_comm]; exact (Nat.lt_mul_div_succ _ hw0).le
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hμ₀0 : 0 ≤ μ₀ := by
    rw [hμ₀, sub_nonneg, div_le_one hm₂0]
    have h1 : ((D : ℝ) + 2 * r - q - 2 * P - ε₀ * n) / K ≤ m₂ := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have : (0 : ℝ) ≤ K * (K * rs) := by positivity
    linarith
  -- `μ₀ + θ + K' r' / m₂`
  have hc5 : μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m₂ ≤ (1 / 10240) ^ 2 / 4 := by
    have key : μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m₂ = (K * m₂ - ((D : ℝ) + 2 * r - q - 2 * P) +
        3 * (ε₀ * n) + 2 * (K ^ 3 * rs) + K * ((K' : ℝ) * r')) / (K * m₂) := by
      rw [hμ₀, hθ]; push_cast; field_simp; ring
    rw [key, div_le_iff₀ (by positivity), hm₂]
    have h1 : 2 * (K ^ 3 * rs) ≤ 12 * a / 10 ^ 20 := by
      have : K ^ 3 * rs ≤ K ^ 3 * rs * Kc := le_mul_of_one_le_right (by positivity) hKc
      have : γ * a ≤ a := mul_le_of_le_one_left ha0' hγ1
      linarith
    have h2 : K * ((K' : ℝ) * r') ≤ 6 * a / 10 ^ 19 := by
      have : K ^ 2 * (2 * δ * n + 3) ≤ K ^ 2 * (2 * δ * n + 3) * Kc :=
        le_mul_of_one_le_right (by positivity) hKc
      have : γ * a ≤ a := mul_le_of_le_one_left ha0' hγ1
      linarith
    have h3 : ε₀ * n ≤ a / 10 ^ 20 := by
      have : ε₀ * n ≤ ε₀ * n * Kc := le_mul_of_one_le_right (by positivity) hKc
      have : γ * a ≤ a := mul_le_of_le_one_left ha0' hγ1
      linarith
    linarith
  -- `P''`
  have hc6 : (P'' : ℝ) ≤ (1 / 10240) ^ 2 * p * m₂ / 4 := by
    have e : (1 / 10240) ^ 2 * p * m₂ / 4 = 10 ^ 10 / 419430400 * (a / K ^ 2) := by
      rw [hp, ← hm₂]; field_simp; ring
    rw [e]
    have h1 : (3 * L₂ + 2 * K) * K ^ 2 ≤ 23 * a := by
      have : K ^ 3 ≤ a / 10 ^ 26 := by linarith
      linarith
    have h2 : (3 * L₂ + 2 * K) ≤ 23 * (a / K ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    linarith
  -- `θ + 2p + (2P'' + 2)/m₂ ≤ ρ/8`
  have hKc0' : (0 : ℝ) < Kc := by linarith
  have hθb : θ * (500 * Kc) ≤ γ := by
    have e : θ * (K * m₂) = K ^ 3 * rs + 2 * (ε₀ * n) := by
      rw [hθ]; field_simp <;> ring
    rw [hm₂] at e
    have h1 : (K ^ 3 * rs + 2 * (ε₀ * n)) * (500 * Kc) ≤ γ * a := by linarith
    have h2 : θ * (500 * Kc) * a ≤ γ * a := by
      calc θ * (500 * Kc) * a = (θ * a) * (500 * Kc) := by ring
        _ = (K ^ 3 * rs + 2 * (ε₀ * n)) * (500 * Kc) := by rw [e]
        _ ≤ γ * a := h1
    exact le_of_mul_le_mul_right h2 (by linarith)
  have hpb : 2 * p * (500 * Kc) ≤ γ := by
    rw [hp]
    rw [show 2 * (10 ^ 10 / K) * (500 * Kc) = 10 ^ 13 * Kc / K by field_simp; ring,
      div_le_iff₀ (by linarith)]
    linarith
  have hYb : (2 * (P'' : ℝ) + 2) / m₂ * (500 * Kc) ≤ γ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm₂0]
    have h1 : (2 * (P'' : ℝ) + 2) * (500 * Kc) * K ≤ γ * a := by
      have h2 : (2 * (P'' : ℝ) + 2) * K ≤ (6 * L₂ + 4 * K + 2) * K :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 500 * Kc)
      have h5 : K * Kc ≤ K ^ 2 * Kc := mul_le_mul_of_nonneg_right hK2 hKc0
      linarith
    have h5 : (2 * (P'' : ℝ) + 2) * (500 * Kc) * K ≤ γ * m₂ * K := by
      rw [show γ * m₂ * K = γ * a by rw [← hm₂]; ring]; exact h1
    exact le_of_mul_le_mul_right h5 (by linarith)
  have hc7 : θ + 2 * p + (2 * (P'' : ℝ) + 2) / m₂ ≤ ρ / 8 := by
    have h1 : (θ + 2 * p + (2 * (P'' : ℝ) + 2) / m₂) * (500 * Kc) ≤ ρ / 8 * (500 * Kc) := by
      rw [hρ, show γ / (10 * Kc) / 8 * (500 * Kc) = 25 / 4 * γ by field_simp; ring]
      linarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hc8 : ρ ≤ 1 / 8 := by
    rw [hρ, div_le_iff₀ (by positivity)]; linarith
  -- the group bound
  have hc9 : (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) : ℕ) : ℝ) ≤
      (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ := by
    have key : (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ * K =
        ((D : ℝ) + 2 * r - q - 2 * P - ε₀ * n) - K ^ 3 * rs - K * ((K' : ℝ) * r') - ρ * a := by
      rw [hμ₀, ← hm₂]; push_cast; field_simp; ring
    have hρa : ρ * a * Kc * 10 = γ * a := by rw [hρ]; field_simp
    have h1 : (2 * K * L₂ + 3 * L₂ + 2 * K) * K ≤
        (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ * K := by
      rw [key, hX]
      -- `3 L₂ K + 2K² + K³ r_s + K K' r' + ε₀ n + ρ a ≤ 2r`
      have hsum : (3 * L₂ * K + 2 * K ^ 2 + K ^ 3 * rs + K * ((K' : ℝ) * r') + ε₀ * n + ρ * a) *
          Kc * 100 ≤ 20 * (γ * a) := by
        have := mul_le_mul_of_nonneg_right hKKu hKc0
        linarith
      have h2 : (3 * L₂ * K + 2 * K ^ 2 + K ^ 3 * rs + K * ((K' : ℝ) * r') + ε₀ * n + ρ * a) * Kc
          ≤ (2 * r) * Kc := by linarith
      have h3 := le_of_mul_le_mul_right h2 hKc0'
      linarith
    have h2 := le_of_mul_le_mul_right h1 (by linarith : (0:ℝ) < K)
    linarith
  -- `p` and `ε₀`
  have hc10 : 256 / p ^ 2 ≤ m₂ := by
    have e : 256 / p ^ 2 = 256 * K ^ 2 / 10 ^ 20 := by rw [hp]; field_simp
    rw [e, div_le_iff₀ (by norm_num)]
    have h1 : 256 * K ^ 2 * K ≤ m₂ * 10 ^ 20 * K := by
      have : 256 * K ^ 3 ≤ a := by linarith
      have : (0:ℝ) ≤ K * m₂ := by positivity
      linarith
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hc11 : √ε₀ * n / 2 ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m₂ := by
    rw [hsq]
    have h1 := mul_le_mul_of_nonneg_right hcp hm₂0.le
    have h2 : δ * (2 * K) * m₂ = 2 * δ * a := by rw [← hm₂]; ring
    have h3 := mul_le_mul_of_nonneg_left hna hδ0.le
    linarith
  exact ⟨hc1, hc2, hc3, hc4, hθ0, hμ₀0, hc5, hc6, hLℓm', hc7, hc8, hc9, hc10, hc11⟩

end CKLOT
