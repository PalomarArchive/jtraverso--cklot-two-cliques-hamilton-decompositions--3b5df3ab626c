/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# P4d constants: the numbers of `G^rob` (`exists_grob`)

With `g = 802`, `f = 802 F` (`10¹² ≤ d₁² F`), `L = f`, `j = 420·C·L`, `jP = 60·C·L·f`,
`K_c = f j`, `K_f = L K_c`, `γ·10⁷g²K_c f² ≤ d₁`, cluster sizes `m = 8LK₂t`, `m_S = 8K₂t`,
`r = ⌊γ m⌋`, `r₂ = 192 g² K_c r`, `r₃ = r j`, `P = r f K_c + 7 s` and a small `T`
(`10³⁰L⁴K_f T ≤ ξ² m_S`), `p4d_grob_nums` derives all numerical hypotheses of `exists_grob`
(those of `robustNumHyp_concrete` and of the two side packages).
-/

namespace CKLOT

/-- `f = 802 F` with `10¹² ≤ d₁² F`. -/
theorem p4d_f_facts {d₁ : ℝ} {F : ℕ} (hd₁0 : 0 < d₁) (hd₁ : d₁ ≤ 1 / 10 ^ 10)
    (hF : (10:ℝ) ^ 12 ≤ d₁ ^ 2 * F) :
    (10:ℝ) ^ 12 ≤ (F:ℝ) ∧ (10:ℝ) ^ 12 ≤ d₁ * F ∧ 10 ^ 12 ≤ F := by
  have hF0 : (0:ℝ) ≤ F := Nat.cast_nonneg _
  have h1 : d₁ ≤ 1 := hd₁.trans (by norm_num)
  have h2 : d₁ ^ 2 ≤ d₁ := by nlinarith
  have h3 : d₁ ^ 2 * F ≤ d₁ * F := mul_le_mul_of_nonneg_right h2 hF0
  have h4 : d₁ * F ≤ 1 * F := mul_le_mul_of_nonneg_right h1 hF0
  refine ⟨by linarith, by linarith, ?_⟩
  exact_mod_cast (show ((10 ^ 12 : ℕ) : ℝ) ≤ F by push_cast; linarith)

set_option maxHeartbeats 16000000 in
/-- **The numbers of `exists_grob`.** -/
theorem p4d_grob_nums {d₁ γ ξ d₃ ε₂ : ℝ}
    {g F f L C j jP Kc Kf K₂ t m mS mWalk r r₂ r₃ s P T Δ H₀ M eF N : ℕ}
    (hd₁0 : 0 < d₁) (hd₁ : d₁ ≤ 1 / 10 ^ 10) (hg : g = 802) (hfg : f = g * F)
    (hF : (10:ℝ) ^ 12 ≤ d₁ ^ 2 * F) (hL : L = f) (hC : 1 ≤ C) (hj : j = 420 * C * L)
    (hjP : jP = 60 * C * L * f) (hKc : Kc = f * j) (hKf : Kf = L * Kc)
    (hγ0 : 0 < γ) (hγ : γ * (10 ^ 7 * (g:ℝ) ^ 2 * Kc * (f:ℝ) ^ 2) ≤ d₁) (hγd₃ : γ ≤ d₃)
    (hξ0 : 0 < ξ) (hξ : ξ ≤ 1 / (1024 * (L:ℝ)))
    (ht1 : 1 ≤ t) (hNt : N ≤ t) (hK₂ : 1 ≤ K₂) (hm : m = 8 * L * K₂ * t) (hmS : mS = 8 * K₂ * t)
    (hmW : mWalk = L * K₂ * t) (hr : r = ⌊γ * m⌋₊) (hr₂ : r₂ = r * (96 * 2 * g ^ 2 * Kc))
    (hr₃ : r₃ = r * j) (hs : s ≤ ⌊d₁ * m⌋₊ + r₂ + r) (hP : P = r * (f * Kc) + s * 7)
    (hT1 : 1 ≤ T) (hT : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T ≤ ξ ^ 2 * mS)
    (hΔ : Δ = 2 * (P * T) / mS + 1) (hH : H₀ = mS) (hM : M = Nat.sqrt (2 * (P * T)) + 1)
    (hε₂0 : 0 ≤ ε₂) (hε₂ : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * ε₂ ≤ ξ ^ 2)
    (heF : eF = ⌈ε₂ * mS⌉₊) :
    802 ≤ g ∧ g ∣ f ∧ 4*2*390*(8*g^2) ≤ f ∧
    (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ) ∧ (16:ℝ) ≤ (d₁/128)^2*(f:ℝ) ∧
    f ≤ L ∧ L ∣ Kc ∧ 11 ≤ j ∧ 11 ≤ jP ∧
    (∃ b d' : ℕ, f*Kc = b*10 ∧ f*Kc = d'*3*C) ∧ 14 ∣ Kc ∧ 210 ≤ Kc ∧
    m = 4*2*mWalk ∧ m = L * mS ∧ f ≤ m ∧ 20000 * T + 2000 ≤ mS ∧
    N + 70 * T + 3 ≤ mS ∧ N ≤ mWalk ∧ r * Kc = L * r₃ ∧
    (L*f)*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ ∧ r*Kc*f^2 ≤ m ∧ r₂ + r ≤ ⌊d₁*(m:ℝ)⌋₊ ∧ r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ ∧
    262144 * r₃ ≤ mS ∧ 262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) ≤ m ∧
    r ≤ ⌊d₃*(m:ℝ)⌋₊ ∧
    0 < Δ ∧ 2 * (P * T) ≤ Δ * H₀ ∧
    ε₂ ≤ ξ^2/16 ∧ ε₂ ≤ 1 / (1024 * (L : ℝ)) / 8 ∧ ε₂ * mS ≤ eF ∧
    4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (j - 3) * mS ∧
    4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (jP - 3) * L * mS ∧
    2 * (P * T) < M * M ∧
    1/4*(m:ℝ) + Δ ≤ (1/2 - ξ/2)*m ∧ 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m ∧
    2*(Δ:ℝ) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m ∧
    (Δ:ℝ)*(1 / (1024 * (L : ℝ))/2+(L:ℝ)) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m ∧
    (P:ℝ) ≤ 8 * d₁ * m ∧ (r:ℝ) ≤ γ * m ∧ (s:ℝ) ≤ 2 * d₁ * m := by
  subst hg
  obtain ⟨hFR, hdF, hFN⟩ := p4d_f_facts hd₁0 hd₁ hF
  -- naturals
  have hF1 : 1 ≤ F := by omega
  have hf1 : 802 ≤ f := by rw [hfg]; omega
  have hL1 : 802 ≤ L := by omega
  have hj420 : 420 * L ≤ j := by
    rw [hj]; exact Nat.mul_le_mul_right L (by omega)
  have hjP60 : 60 * L ≤ jP := by
    rw [hjP]
    calc 60 * L = 60 * 1 * L * 1 := by ring
      _ ≤ 60 * C * L * f := Nat.mul_le_mul (Nat.mul_le_mul_right L (by omega)) (by omega)
  have hjKc : j ≤ Kc := by rw [hKc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hKc1 : 1 ≤ Kc := by omega
  have hKcKf : Kc ≤ Kf := by rw [hKf]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hmL : m = L * mS := by rw [hm, hmS]; ring
  have hmS1 : 8 ≤ mS := by
    rw [hmS]
    calc 8 = 8 * 1 * 1 := by ring
      _ ≤ 8 * K₂ * t := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK₂) ht1
  -- reals
  have hfR : (802 : ℝ) ≤ f := by exact_mod_cast hf1
  have hLR : (802 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLf : (L : ℝ) = f := by rw [hL]
  have hKcR : (1 : ℝ) ≤ Kc := by exact_mod_cast hKc1
  have hjKcR : (j : ℝ) ≤ Kc := by exact_mod_cast hjKc
  have hmR : (m : ℝ) = L * mS := by rw [hmL]; push_cast; ring
  have hmS8 : (8 : ℝ) ≤ mS := by exact_mod_cast hmS1
  have hmS0 : (0 : ℝ) ≤ mS := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hξ1 : ξ ≤ 1 / 1024 := by
    refine hξ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hξ2 : ξ ^ 2 ≤ 1 := pow_le_one₀ hξ0.le (by linarith)
  have hξ20 : (0 : ℝ) ≤ ξ ^ 2 := by positivity
  -- `γ`
  set Z : ℝ := γ * Kc * f with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hW : 10 ^ 7 * 643204 * (Z * f) ≤ d₁ := by
    have : γ * (10 ^ 7 * ((802 : ℕ) : ℝ) ^ 2 * Kc * (f:ℝ) ^ 2) = 10 ^ 7 * 643204 * (Z * f) := by
      rw [hZ]; push_cast; ring
    linarith
  have hZf : Z ≤ Z * f := le_mul_of_one_le_right hZ0 (by linarith)
  have hZd : 10 ^ 7 * 643204 * Z ≤ d₁ := by linarith
  have hγKc : γ * Kc ≤ Z := by rw [hZ]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  -- `r`
  have hrR : (r : ℝ) ≤ γ * m := by rw [hr]; exact Nat.floor_le (by positivity)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hrfKc : (r : ℝ) * (f * Kc) ≤ Z * m := by
    have := mul_le_mul_of_nonneg_right hrR (by positivity : (0:ℝ) ≤ f * Kc)
    rw [hZ]; linarith
  have hrKc : (r : ℝ) * Kc ≤ Z * m := by
    have h1 := mul_le_mul_of_nonneg_right hrR (by positivity : (0:ℝ) ≤ Kc)
    have h2 := mul_le_mul_of_nonneg_right hγKc hm0
    linarith
  have hr₂rR : ((r₂ + r : ℕ) : ℝ) ≤ 123495169 * (Z * m) := by
    rw [hr₂]; push_cast
    have hrr : (r : ℝ) ≤ r * Kc := le_mul_of_one_le_right hr0 hKcR
    linarith
  have hr₃R : (r₃ : ℝ) ≤ Z * m := by
    rw [hr₃]; push_cast
    have : (r : ℝ) * j ≤ r * Kc := mul_le_mul_of_nonneg_left hjKcR hr0
    linarith
  have hr₃L : (r₃ : ℝ) * L = r * Kc := by
    rw [hr₃, hLf, hKc]; push_cast; ring
  have hfloor : (⌊d₁ * (m:ℝ)⌋₊ : ℝ) ≤ d₁ * m := Nat.floor_le (by positivity)
  have hZm' : 0 ≤ Z * m := mul_nonneg hZ0 hm0
  have hZm0 : 10 ^ 7 * 643204 * (Z * m) ≤ d₁ * m := by
    have := mul_le_mul_of_nonneg_right hZd hm0; linarith
  have hs1 : (s : ℝ) ≤ d₁ * m + 123495169 * (Z * m) := by
    have h' : s ≤ ⌊d₁ * (m:ℝ)⌋₊ + (r₂ + r) := by omega
    have : (s : ℝ) ≤ ⌊d₁ * (m:ℝ)⌋₊ + ((r₂ + r : ℕ) : ℝ) := by exact_mod_cast h'
    linarith
  have hdm0 : 0 ≤ d₁ * m := mul_nonneg hd₁0.le hm0
  have hsR : (s : ℝ) ≤ 2 * d₁ * m := by linarith
  have hPR : (P : ℝ) ≤ 8 * d₁ * m := by
    have : (P : ℝ) = r * (f * Kc) + s * 7 := by rw [hP]; push_cast; ring
    linarith
  -- `T`, `K_f`, `ε₂`
  have hKf1 : (1 : ℝ) ≤ Kf := by exact_mod_cast (hKc1.trans hKcKf)
  have hL4' : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hL34 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL23 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL13 : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hL4Kf : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 4 * Kf := le_mul_of_one_le_right (by positivity) hKf1
  have hKfL : (Kf : ℝ) ≤ (L : ℝ) ^ 4 * Kf := le_mul_of_one_le_left (by positivity) hL4'
  have hL4 : (1 : ℝ) ≤ (L : ℝ) ^ 4 * Kf := by linarith
  have hT0 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0' : (0 : ℝ) ≤ T := by linarith
  have hξmS := mul_le_mul_of_nonneg_right hξ2 hmS0
  have hA1 : (T : ℝ) ≤ (L : ℝ) ^ 4 * Kf * T := le_mul_of_one_le_left hT0' hL4
  have hTm : (10 : ℝ) ^ 30 * T ≤ mS := by linarith
  have hA2 : (L : ℝ) ^ 3 * T ≤ (L : ℝ) ^ 4 * Kf * T :=
    mul_le_mul_of_nonneg_right (hL34.trans hL4Kf) hT0'
  have hLT : (10 : ℝ) ^ 30 * (L : ℝ) ^ 3 * T ≤ mS := by linarith
  have hA3 : (Kf : ℝ) ≤ (L : ℝ) ^ 4 * Kf * T := hKfL.trans (le_mul_of_one_le_right (by positivity) hT0)
  have hKfm : (10 : ℝ) ^ 30 * Kf ≤ mS := by linarith
  have hε₂K : (10 : ℝ) ^ 30 * Kf * ε₂ ≤ 1 := by
    have : (Kf : ℝ) * ε₂ ≤ (L : ℝ) ^ 4 * Kf * ε₂ := mul_le_mul_of_nonneg_right hKfL hε₂0
    linarith
  have heFR : (eF : ℝ) ≤ ε₂ * mS + 1 := by
    rw [heF]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hKfeF : 4 * (Kf : ℝ) * eF ≤ mS := by
    have h1 : (Kf : ℝ) * eF ≤ Kf * (ε₂ * mS + 1) :=
      mul_le_mul_of_nonneg_left heFR (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hε₂K hmS0
    linarith
  have hPLm : (P : ℝ) ≤ L * mS := by
    have h1 := mul_le_mul_of_nonneg_right hd₁ hm0
    linarith
  -- naturals from the reals
  have hTmN : 10 * T ≤ mS := by
    exact_mod_cast (show ((10 * T : ℕ) : ℝ) ≤ mS by push_cast; linarith)
  have hPN : P ≤ L * mS := by
    exact_mod_cast (show (P : ℝ) ≤ ((L * mS : ℕ) : ℝ) by push_cast; linarith)
  have hKfeFN : 4 * Kf * eF ≤ mS := by exact_mod_cast hKfeF
  have hA4 : (L : ℝ) * T ≤ (L : ℝ) ^ 3 * T := mul_le_mul_of_nonneg_right hL13 hT0'
  have hLTm : 2 * (L : ℝ) * T ≤ mS := by linarith
  have hPT : 2 * (P * T) ≤ mS * mS := by
    have h1 := mul_le_mul_of_nonneg_right hPLm hT0'
    have h3 := mul_le_mul_of_nonneg_right hLTm hmS0
    exact_mod_cast (show ((2 * (P * T) : ℕ) : ℝ) ≤ ((mS * mS : ℕ) : ℝ) by push_cast; linarith)
  have hMm : M ≤ mS + 1 := by
    rw [hM]
    have := Nat.sqrt_le_sqrt hPT
    rw [Nat.sqrt_eq] at this
    omega
  -- `Δ`
  have hmS0' : (0 : ℝ) < mS := by linarith
  have hLT1 : (1 : ℝ) ≤ L * T := one_le_mul_of_one_le_of_one_le (by linarith) hT0
  have hΔR : (Δ : ℝ) ≤ 3 * L * T := by
    rw [hΔ]; push_cast
    have h1 := Nat.cast_div_le (α := ℝ) (m := 2 * (P * T)) (n := mS)
    push_cast at h1
    have h2 : 2 * ((P : ℝ) * T) / mS ≤ 2 * L * T := by
      rw [div_le_iff₀ hmS0']
      have := mul_le_mul_of_nonneg_right hPLm hT0'
      linarith
    linarith
  have hTξ : 12 * (T : ℝ) ≤ ξ ^ 2 * mS := by linarith
  have hkey : (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m = mS / (2097152 * L) := by
    rw [hmR]; field_simp; ring
  have hL2T : 2097152 * 12 * (L : ℝ) ^ 2 * T ≤ mS := by
    have := mul_le_mul_of_nonneg_right hL23 hT0'
    linarith
  have hc1 : 1/4*(m:ℝ) + Δ ≤ (1/2 - ξ/2)*m := by
    have h1 := mul_le_mul_of_nonneg_right hξ1 hm0
    have h2 : 15 * (T : ℝ) ≤ mS := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ L)
    rw [hmR] at h1 ⊢
    linarith
  have hc2 : 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m := by
    have h3 := mul_le_mul_of_nonneg_left hTξ (by linarith : (0:ℝ) ≤ L)
    rw [hmR]; linarith
  have hc3 : 2*(Δ:ℝ) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m := by
    rw [hkey, le_div_iff₀ (by positivity)]
    have h1 : 2 * (Δ : ℝ) * (2097152 * L) ≤ 2 * (3 * L * T) * (2097152 * L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hc4 : (Δ:ℝ)*(1 / (1024 * (L : ℝ))/2+(L:ℝ)) ≤
      (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m := by
    rw [hkey, le_div_iff₀ (by positivity)]
    have he : 1 / (1024 * (L : ℝ)) / 2 ≤ L := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ L * (1024 * L * 2) := by
        have : (1 : ℝ) ≤ 1024 * L * 2 := by linarith
        exact one_le_mul_of_one_le_of_one_le (by linarith) this
      linarith
    have h1 : (Δ : ℝ) * (1 / (1024 * (L : ℝ))/2+(L:ℝ)) ≤ (3 * L * T) * (2 * L) :=
      mul_le_mul hΔR (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 2097152 * L)
    linarith
  -- `ε₂`
  have hLL : (L : ℝ) ≤ (L : ℝ) ^ 4 * Kf := by linarith
  have hε₂a : ε₂ ≤ (L : ℝ) ^ 4 * Kf * ε₂ := le_mul_of_one_le_left hε₂0 hL4
  have hε₂b : ε₂ * L ≤ ε₂ * ((L : ℝ) ^ 4 * Kf) := mul_le_mul_of_nonneg_left hLL hε₂0
  have hc5 : ε₂ ≤ ξ^2/16 := by linarith
  have hc6 : ε₂ ≤ 1 / (1024 * (L : ℝ)) / 8 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  -- naturals
  have hjPL : Kf = 7 * (jP * L) := by rw [hKf, hKc, hj, hjP, hL]; ring
  have hS : (jP - 3) * L * eF + (j - 3) * eF ≤ 2 * (Kf * eF) := by
    have h1 : (jP - 3) * L * eF ≤ Kf * eF :=
      Nat.mul_le_mul_right eF (by rw [hjPL]; exact (Nat.mul_le_mul_right L (Nat.sub_le _ _)).trans (by omega))
    have h2 : (j - 3) * eF ≤ Kf * eF := Nat.mul_le_mul_right eF (by omega)
    omega
  have hKfeF' : 4 * (Kf * eF) ≤ mS := by rw [← mul_assoc]; exact hKfeFN
  have hR1 : (4 * L + 5) * mS ≤ (j - 3) * mS := Nat.mul_le_mul_right mS (by omega)
  have hR2 : (4 * L + 5) * mS ≤ (jP - 3) * L * mS := by
    refine Nat.mul_le_mul_right mS ?_
    have : 5 * L ≤ (jP - 3) * L := Nat.mul_le_mul_right L (by omega)
    omega
  have hexp : (4 * L + 5) * mS = 4 * (L * mS) + 5 * mS := by ring
  have h8t : 8 * t ≤ mS := by rw [hmS]; exact Nat.mul_le_mul_right t (by omega)
  have htW : t ≤ mWalk := by rw [hmW]; exact Nat.le_mul_of_pos_left t (Nat.mul_pos (by omega) (by omega))
  have hTm2 : 30000 * T ≤ mS := by
    exact_mod_cast (show ((30000 * T : ℕ) : ℝ) ≤ mS by push_cast; linarith)
  have hfm : f ≤ m := by rw [hmL, ← hL]; exact Nat.le_mul_of_pos_right _ (by omega)
  -- the floors
  have hdm : d₁ * m ≤ m / 10 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hd₁ hm0; linarith
  have hfl1 : (L*f)*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ := by
    apply Nat.le_floor
    have : (((L*f)*r₃ : ℕ) : ℝ) = r * (f * Kc) := by
      rw [hr₃, hL, hKc]; push_cast; ring
    rw [this]; linarith
  have hfl2 : r*Kc*f^2 ≤ m := by
    have h1 := mul_le_mul_of_nonneg_right hrR (by positivity : (0:ℝ) ≤ Kc * (f:ℝ) ^ 2)
    have h2 : γ * m * (Kc * (f:ℝ) ^ 2) = (Z * f) * m := by rw [hZ]; ring
    have h3 := mul_le_mul_of_nonneg_right hW hm0
    exact_mod_cast (show ((r*Kc*f^2 : ℕ) : ℝ) ≤ m by push_cast; linarith)
  have hfl3 : r₂ + r ≤ ⌊d₁*(m:ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hfl4 : r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hfl5 : 262144 * r₃ ≤ mS := by
    have h1 : (262144 * r₃ : ℝ) * L ≤ mS * L := by
      have : (262144 * r₃ : ℝ) * L = 262144 * (r * Kc) := by rw [← hr₃L]; ring
      rw [this, mul_comm (mS : ℝ), ← hmR]; linarith
    have h2 := le_of_mul_le_mul_right h1 (by linarith : (0:ℝ) < L)
    exact_mod_cast h2
  have hfl6 : 262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) ≤ m := by
    have h1 : ((r₂ + r : ℕ) : ℝ) = r₂ + r := by push_cast; ring
    exact_mod_cast (show ((262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) : ℕ) : ℝ) ≤ m by
      push_cast; linarith)
  have hfl7 : r ≤ ⌊d₃*(m:ℝ)⌋₊ := by
    rw [hr]; exact Nat.floor_mono (mul_le_mul_of_nonneg_right hγd₃ hm0)
  have hΔH : 2 * (P * T) ≤ Δ * H₀ := by
    rw [hΔ, hH]
    exact (Nat.lt_mul_div_succ (2 * (P * T)) (by omega : 0 < mS)).le.trans (le_of_eq (mul_comm _ _))
  have hroom1 : 4 * T + 4 * P + mS + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (j - 3) * mS := by
    have e1 : 4 * P ≤ 4 * (L * mS) := Nat.mul_le_mul_left 4 hPN
    calc _ ≤ 4 * (L * mS) + 5 * mS := by omega
      _ = (4 * L + 5) * mS := hexp.symm
      _ ≤ (j - 3) * mS := hR1
  have hroom2 : 4 * T + 4 * P + mS + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (jP - 3) * L * mS := by
    have e1 : 4 * P ≤ 4 * (L * mS) := Nat.mul_le_mul_left 4 hPN
    calc _ ≤ 4 * (L * mS) + 5 * mS := by omega
      _ = (4 * L + 5) * mS := hexp.symm
      _ ≤ (jP - 3) * L * mS := hR2
  have hf' : (f : ℝ) = 802 * F := by rw [hfg]; push_cast; ring
  refine ⟨le_refl _, ⟨F, hfg⟩, by rw [hfg]; omega, ?_, ?_, le_of_eq hL.symm,
    ⟨f * (420 * C), by rw [hKc, hj]; ring⟩, by omega, by omega,
    ⟨42 * f * f * C * L, 140 * f * f * L, by rw [hKc, hj]; ring, by rw [hKc, hj]; ring⟩,
    ⟨30 * f * C * L, by rw [hKc, hj]; ring⟩, by omega, by rw [hm, hmW]; ring, hmL, hfm,
    by omega, by omega, by omega, by rw [hr₃, hL, hKc]; ring, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6,
    hfl7, by rw [hΔ]; exact Nat.succ_pos _, hΔH, hc5, hc6, by rw [heF]; exact Nat.le_ceil _, by rw [hH]; exact hroom1,
    by rw [hH]; exact hroom2, by rw [hM]; exact Nat.lt_succ_sqrt _, hc1, hc2, hc3, hc4, hPR, hrR, hsR⟩
  · rw [hf']; push_cast; linarith
  · rw [hf']; push_cast; linarith

end CKLOT
