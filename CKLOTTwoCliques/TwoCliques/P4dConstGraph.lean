/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# P4d constants: the remaining numbers of Steps 2–8

* `p4d_label_nums`: the slot counts `t_c = r + 1`, `t_p = ⌊s/(L²(j_P−3)²)⌋ + 1` of the piece
  labels (`exists_label_systems`) and `10¹⁰K_f²(t_c + t_p) ≤ 2 m K_c + 2·10¹⁰K_f²`.
* `p4d_graph_nums`: from `2|A| ≤ n ≤ 3|A|`, `n/2 − 1 ≤ D ≤ |A| + 2ε₀n`, `ε₀n + 8 ≤ ñ ≤ 3ε₀n`,
  `P ≤ |A|/10¹⁰` and the smallness of `δ = √ε₀`, `ε₁`, `ε₃` against `K_f`, `K₂`, all numerical
  hypotheses of the two applications of Lemmas 2.7.3–2.7.5, of the two schemes, of Lemma 2.6.2,
  of `T` (`exists_grob`) and of `ñ` (`Steps2to8`).
-/

namespace CKLOT

set_option maxHeartbeats 4000000 in
/-- The slot counts of the piece labels. -/
theorem p4d_label_nums {d₁ γ : ℝ} {L j jP Kc Kf m r r₃ s tc tp : ℕ}
    (hd₁0 : 0 < d₁) (hd₁ : d₁ ≤ 1 / 10 ^ 10) (hj : 7 ≤ j) (hjP7 : Kc = 7 * jP) (hjP : 6 ≤ jP)
    (hKf : Kf = L * Kc) (hKc : 392 ≤ Kc) (hγ0 : 0 < γ)
    (hγL : γ * (10 ^ 7 * (L : ℝ) ^ 2 * Kc) ≤ d₁)
    (hr : (r : ℝ) ≤ γ * m) (hs : (s : ℝ) ≤ 2 * d₁ * m) (hr₃ : r₃ = r * j) (htc : tc = r + 1)
    (htp : tp = s / (L ^ 2 * (jP - 3) ^ 2) + 1) (hL : 1 ≤ L) :
    r₃ ≤ (j - 3) ^ 2 * tc ∧ s ≤ L ^ 2 * (jP - 3) ^ 2 * tp ∧
    ((tc + tp : ℕ) : ℝ) * (10 ^ 10 * (Kf : ℝ) ^ 2) ≤ 2 * ((m : ℝ) * Kc) + 2 * (10 ^ 10 * (Kf : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hKcR : (392 : ℝ) ≤ Kc := by exact_mod_cast hKc
  -- `r j ≤ (j-3)² (r+1)`
  have h1 : r₃ ≤ (j - 3) ^ 2 * tc := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 7 := ⟨j - 7, by omega⟩
    rw [hr₃, htc, show k + 7 - 3 = k + 4 by omega]
    nlinarith
  -- `s ≤ d (s/d + 1)`
  have hd : 0 < L ^ 2 * (jP - 3) ^ 2 := Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
  have h2 : s ≤ L ^ 2 * (jP - 3) ^ 2 * tp := by
    rw [htp]; exact (Nat.lt_mul_div_succ _ hd).le
  refine ⟨h1, h2, ?_⟩
  -- the real bound
  have hjP3 : ((jP - 3 : ℕ) : ℝ) = (jP : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hjPR : (6 : ℝ) ≤ jP := by exact_mod_cast hjP
  have hKcj : (Kc : ℝ) = 7 * jP := by rw [hjP7]; push_cast; ring
  have hKcd : (Kc : ℝ) ^ 2 ≤ 196 * ((jP : ℝ) - 3) ^ 2 := by nlinarith
  have hKfR : (Kf : ℝ) = L * Kc := by rw [hKf]; push_cast; ring
  set Y : ℝ := (L : ℝ) ^ 2 * ((jP : ℝ) - 3) ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  have hKfY : 10 ^ 10 * (Kf : ℝ) ^ 2 ≤ 196 * 10 ^ 10 * Y := by
    rw [hKfR, hY]
    have := mul_le_mul_of_nonneg_left hKcd (by positivity : (0:ℝ) ≤ (L : ℝ) ^ 2)
    nlinarith
  set X : ℝ := ((s / (L ^ 2 * (jP - 3) ^ 2) : ℕ) : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  have hXY : X * Y ≤ s := by
    have := Nat.div_mul_le_self s (L ^ 2 * (jP - 3) ^ 2)
    have h' : ((s / (L ^ 2 * (jP - 3) ^ 2) * (L ^ 2 * (jP - 3) ^ 2) : ℕ) : ℝ) ≤ s := by
      exact_mod_cast this
    push_cast at h'
    rw [hjP3] at h'
    rw [hX, hY]; linarith
  have hXK : X * (10 ^ 10 * (Kf : ℝ) ^ 2) ≤ 196 * 10 ^ 10 * (2 * d₁ * m) := by
    have := mul_le_mul_of_nonneg_left hKfY hX0
    nlinarith
  have hrK : (r : ℝ) * (10 ^ 10 * (Kf : ℝ) ^ 2) ≤ m * Kc := by
    have h3 := mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 10 ^ 10 * (Kf : ℝ) ^ 2)
    have h4 : γ * m * (10 ^ 10 * (Kf : ℝ) ^ 2) = (γ * (10 ^ 7 * (L : ℝ) ^ 2 * Kc)) * (10 ^ 3 * m * Kc) := by
      rw [hKfR]; ring
    have h5 := mul_le_mul_of_nonneg_right hγL (by positivity : (0:ℝ) ≤ 10 ^ 3 * m * Kc)
    have h6 : d₁ * (10 ^ 3 * m * Kc) ≤ m * Kc := by
      have : (0:ℝ) ≤ m * Kc := by positivity
      nlinarith
    linarith
  have hdm : 196 * 10 ^ 10 * (2 * d₁ * m) ≤ m * Kc := by
    have := mul_le_mul_of_nonneg_right hd₁ hm0
    have : (392 : ℝ) * m ≤ Kc * m := mul_le_mul_of_nonneg_right hKcR hm0
    nlinarith
  rw [htc, htp]; push_cast
  rw [← hX]
  nlinarith


set_option maxHeartbeats 8000000 in
/-- **The graph-level numbers** of Steps 2–8 (see the module docstring). -/
theorem p4d_graph_nums {n a D ñ q P r rf rs t E L₂ Kf K₂ L mS T E0 : ℕ} {ε₀ δ ε₁ ε₃ ξ : ℝ}
    (hn2a : 2 * a ≤ n) (hna : (n : ℝ) ≤ 3 * a) (hD1 : n ≤ 2 * D + 2)
    (hD2 : (D : ℝ) ≤ a + 2 * (ε₀ * n))
    (hñ1 : ε₀ * n + 8 ≤ (ñ : ℝ)) (hñ2 : (ñ : ℝ) ≤ 3 * (ε₀ * n)) (hq : q = 2 * ñ + D % 2)
    (hP : (P : ℝ) ≤ a / 10 ^ 10) (hE : (E : ℝ) ≤ ε₀ * n)
    (hε₀ : ε₀ = δ * δ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 10 ^ 16) (hε₁ : 0 ≤ ε₁) (hε₃ : 0 ≤ ε₃)
    (hKf : 1 ≤ Kf) (hK₂ : 1 ≤ K₂)
    (hsmall : (δ + 100 * ε₁ + 100 * ε₃) * (10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) ≤ 1)
    (hbig : 10 ^ 10 * (Kf : ℝ) ^ 4 * (K₂ : ℝ) ^ 4 ≤ ε₀ * n)
    (hrf : (rf : ℝ) ≤ δ * n + 100 * (ε₁ * n) + 1)
    (hrs : (rs : ℝ) ≤ δ * n + 100 * (ε₃ * n) + 1)
    (ht : (t : ℝ) * (10 ^ 10 * (Kf : ℝ) ^ 2) ≤ 2 * a + 2 * (10 ^ 10 * (Kf : ℝ) ^ 2))
    (hDL₂ : D = q + 2 * P + 2 * K₂ ^ 2 * L₂)
    (hmS : Kf * mS = a) (hT : T = 1 + 5 * E0) (hE0 : (E0 : ℝ) ≤ ε₀ * n + 1)
    (hTsmall : 10 ^ 32 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 * δ ≤ ξ ^ 2)
    (hTbig : 10 ^ 32 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 ≤ ξ ^ 2 * (ε₀ * n)) :
    (1 - 20 * ε₀) * n / 2 + q ≤ D ∧ 10 ^ 6 * (Kf : ℝ) ^ 4 ≤ ε₀ * n ∧
    5 * D ≤ 3 * n ∧ 10 ^ 4 * q ≤ n ∧ 10 ^ 4 * Kf ^ 2 * (t + rf) ≤ n ∧ D ≤ 2 * a ∧
    (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T ≤ ξ ^ 2 * mS ∧
    (1 - 1 / 1000 : ℝ) * n / 2 + q + 2 * P ≤ D ∧ 20 * (q + 2 * P) ≤ 9 * D ∧
    10 ^ 6 * (K₂ : ℝ) ^ 4 ≤ ε₀ * n ∧ 10 ^ 4 * (q + 2 * P) ≤ n ∧
    10 ^ 4 * K₂ ^ 2 * (0 + rs) ≤ n ∧ rs ≤ L₂ ∧
    (4/5 : ℝ) * a + 2 * (ε₀ * n) + q + 2 * P ≤ D + 2 * r ∧
    40 * (K₂ * (K₂ * rs)) ≤ a ∧
    δ * n / 2 + E ≤ (1/4000 : ℝ)^4 * a ∧
    ε₀ * n + 1 ≤ ñ ∧ 8 ≤ ñ ∧ 12 * ñ ≤ D ∧ δ * n + 2 * ñ + ε₀ * n + 2 ≤ (D : ℝ) / 2 ∧
    100 * ñ ≤ n ∧ 2 * (ε₀ * n) + 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 6 * (ε₀ * n) + 1 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hδ1 : δ ≤ 1 := hδ.trans (by norm_num)
  have hε₀δ : ε₀ ≤ δ / 10 ^ 16 := by
    rw [hε₀]; have := mul_le_mul_of_nonneg_left hδ hδ0.le; linarith
  have hε₀0 : 0 ≤ ε₀ := by rw [hε₀]; positivity
  have hδn : δ * n ≤ n / 10 ^ 16 := by
    have := mul_le_mul_of_nonneg_right hδ hn0; linarith
  have he1 : ε₀ * n ≤ δ * n / 10 ^ 16 := by
    have := mul_le_mul_of_nonneg_right hε₀δ hn0; linarith
  have hKfR : (1 : ℝ) ≤ Kf := by exact_mod_cast hKf
  have hK₂R : (1 : ℝ) ≤ K₂ := by exact_mod_cast hK₂
  have hKf2 : (1 : ℝ) ≤ (Kf : ℝ) ^ 2 := one_le_pow₀ hKfR
  have hK₂2 : (1 : ℝ) ≤ (K₂ : ℝ) ^ 2 := one_le_pow₀ hK₂R
  have hKf4 : (Kf : ℝ) ^ 2 ≤ (Kf : ℝ) ^ 4 := pow_le_pow_right₀ hKfR (by norm_num)
  have hK₂4 : (K₂ : ℝ) ^ 2 ≤ (K₂ : ℝ) ^ 4 := pow_le_pow_right₀ hK₂R (by norm_num)
  have hKK1 : (Kf : ℝ) ^ 4 ≤ (Kf : ℝ) ^ 4 * (K₂ : ℝ) ^ 4 :=
    le_mul_of_one_le_right (by positivity) (hK₂2.trans hK₂4)
  have hKK2 : (K₂ : ℝ) ^ 4 ≤ (Kf : ℝ) ^ 4 * (K₂ : ℝ) ^ 4 :=
    le_mul_of_one_le_left (by positivity) (hKf2.trans hKf4)
  have hε₀n : (10 : ℝ) ^ 10 ≤ ε₀ * n := by linarith
  have hn1 : (10 : ℝ) ^ 42 ≤ n := by linarith
  have ha2 : (a : ℝ) ≤ n / 2 := by
    have : ((2 * a : ℕ) : ℝ) ≤ n := by exact_mod_cast hn2a
    push_cast at this; linarith
  have hDlo : (n : ℝ) / 2 - 1 ≤ D := by
    have : ((n : ℕ) : ℝ) ≤ ((2 * D + 2 : ℕ) : ℝ) := by exact_mod_cast hD1
    push_cast at this; linarith
  have hqR : (q : ℝ) = 2 * ñ + (D % 2 : ℕ) := by rw [hq]; push_cast; ring
  have hD2' : ((D % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ (Nat.mod_lt D (by norm_num)))
  have hD2'' : (0 : ℝ) ≤ ((D % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq1 : 2 * (ε₀ * n) + 2 ≤ (q : ℝ) := by linarith
  have hq2 : (q : ℝ) ≤ 6 * (ε₀ * n) + 1 := by linarith
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  -- the small products
  have hA1 : (δ + 100 * ε₁) * (Kf : ℝ) ^ 2 * 10 ^ 10 ≤ 1 := by
    have h1 : (δ + 100 * ε₁) * (Kf : ℝ) ^ 2 ≤ (δ + 100 * ε₁) * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hK₂2
    have h2 : 0 ≤ 100 * ε₃ * (10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) := by positivity
    linarith
  have hA2 : (δ + 100 * ε₃) * (K₂ : ℝ) ^ 2 * 10 ^ 10 ≤ 1 := by
    have h1 : (δ + 100 * ε₃) * (K₂ : ℝ) ^ 2 ≤ (δ + 100 * ε₃) * (K₂ : ℝ) ^ 2 * (Kf : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) hKf2
    have h2 : 0 ≤ 100 * ε₁ * (10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) := by positivity
    linarith
  have hrfK : 10 ^ 4 * (Kf : ℝ) ^ 2 * rf ≤ n / 10 ^ 6 + 10 ^ 4 * (Kf : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrf (by positivity : (0:ℝ) ≤ 10 ^ 4 * (Kf : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hA1 hn0
    linarith
  have hrsK : (K₂ : ℝ) ^ 2 * rs ≤ n / 10 ^ 10 + (K₂ : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hrs (by positivity : (0:ℝ) ≤ (K₂ : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hA2 hn0
    linarith
  have hKf2n : 10 ^ 10 * (Kf : ℝ) ^ 2 ≤ ε₀ * n := by linarith
  have hK₂2n : 10 ^ 10 * (K₂ : ℝ) ^ 2 ≤ ε₀ * n := by linarith
  -- first application
  have c1 : (1 - 20 * ε₀) * n / 2 + q ≤ D := by linarith
  have c2 : 10 ^ 6 * (Kf : ℝ) ^ 4 ≤ ε₀ * n := by linarith
  have c3 : 5 * D ≤ 3 * n := by
    exact_mod_cast (show ((5 * D : ℕ) : ℝ) ≤ ((3 * n : ℕ) : ℝ) by push_cast; linarith)
  have c4 : 10 ^ 4 * q ≤ n := by
    exact_mod_cast (show ((10 ^ 4 * q : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have c5 : 10 ^ 4 * Kf ^ 2 * (t + rf) ≤ n := by
    have h1 : (t : ℝ) * (10 ^ 4 * (Kf : ℝ) ^ 2) ≤ 2 * n / 10 ^ 6 := by linarith
    exact_mod_cast (show ((10 ^ 4 * Kf ^ 2 * (t + rf) : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have c6 : D ≤ 2 * a := by
    exact_mod_cast (show ((D : ℕ) : ℝ) ≤ ((2 * a : ℕ) : ℝ) by push_cast; linarith)
  -- `T`
  have c7 : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T ≤ ξ ^ 2 * mS := by
    have hTR : (T : ℝ) ≤ 6 + 5 * (ε₀ * n) := by
      have : (T : ℝ) = 1 + 5 * E0 := by rw [hT]; push_cast; ring
      linarith
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
    have hX0 : (0 : ℝ) ≤ 10 ^ 30 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hTR hX0
    have h2 := mul_le_mul_of_nonneg_left he1 (by positivity : (0:ℝ) ≤ 5 * 10 ^ 30 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2)
    have h3 := mul_le_mul_of_nonneg_right hTsmall hn0
    have hξ0 : (0 : ℝ) ≤ ξ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left (show ε₀ * n ≤ n / 10 ^ 16 by linarith) hξ0
    have h5 := mul_le_mul_of_nonneg_left hna hξ0
    have hmSR : (Kf : ℝ) * mS = a := by exact_mod_cast hmS
    have h6 : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T * Kf ≤ ξ ^ 2 * mS * Kf := by
      have : ξ ^ 2 * mS * Kf = ξ ^ 2 * a := by rw [← hmSR]; ring
      rw [this]
      linarith
    exact le_of_mul_le_mul_right h6 (by linarith)
  -- second application
  have c8 : (1 - 1 / 1000 : ℝ) * n / 2 + q + 2 * P ≤ D := by linarith
  have c9 : 20 * (q + 2 * P) ≤ 9 * D := by
    exact_mod_cast (show ((20 * (q + 2 * P) : ℕ) : ℝ) ≤ ((9 * D : ℕ) : ℝ) by push_cast; linarith)
  have c10 : 10 ^ 6 * (K₂ : ℝ) ^ 4 ≤ ε₀ * n := by linarith
  have c11 : 10 ^ 4 * (q + 2 * P) ≤ n := by
    exact_mod_cast (show ((10 ^ 4 * (q + 2 * P) : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have c12 : 10 ^ 4 * K₂ ^ 2 * (0 + rs) ≤ n := by
    exact_mod_cast (show ((10 ^ 4 * K₂ ^ 2 * (0 + rs) : ℕ) : ℝ) ≤ n by push_cast; linarith)
  have hL₂R : 2 * (K₂ : ℝ) ^ 2 * L₂ = D - q - 2 * P := by
    have : ((D : ℕ) : ℝ) = q + 2 * P + 2 * (K₂ : ℝ) ^ 2 * L₂ := by rw [hDL₂]; push_cast; ring
    linarith
  have c13 : rs ≤ L₂ := by
    have h1 : (rs : ℝ) * (2 * (K₂ : ℝ) ^ 2) ≤ L₂ * (2 * (K₂ : ℝ) ^ 2) := by linarith
    have h2 := le_of_mul_le_mul_right h1 (by positivity)
    exact_mod_cast h2
  have c14 : (4/5 : ℝ) * a + 2 * (ε₀ * n) + q + 2 * P ≤ D + 2 * r := by linarith
  have c15 : 40 * (K₂ * (K₂ * rs)) ≤ a := by
    exact_mod_cast (show ((40 * (K₂ * (K₂ * rs)) : ℕ) : ℝ) ≤ a by push_cast; linarith)
  have c16 : δ * n / 2 + E ≤ (1/4000 : ℝ)^4 * a := by norm_num; linarith
  -- `ñ`
  have hñR : (8 : ℝ) ≤ ñ := by linarith
  have c17 : 8 ≤ ñ := by exact_mod_cast hñR
  have c18 : 12 * ñ ≤ D := by
    exact_mod_cast (show ((12 * ñ : ℕ) : ℝ) ≤ D by push_cast; linarith)
  have c19 : 100 * ñ ≤ n := by
    exact_mod_cast (show ((100 * ñ : ℕ) : ℝ) ≤ n by push_cast; linarith)
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, by linarith, c17,
    c18, by linarith, c19, hq1, hq2⟩

end CKLOT
