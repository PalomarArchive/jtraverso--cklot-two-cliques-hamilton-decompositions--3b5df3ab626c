/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dFirstHalf
public import CKLOTTwoCliques.TwoCliques.P4dConstGrob
public import CKLOTTwoCliques.TwoCliques.P4dConst254
public import CKLOTTwoCliques.TwoCliques.P4dConstGraph
public import CKLOTTwoCliques.TwoCliques.P4dCRT

@[expose] public section

/-!
# P4d: the constants of §2.10 and `Steps2to8`

`p4d_steps2to8`: there are `0 < ε₀ ≤ 10⁻¹⁴` and `K > 0` with `Steps2to8 ε₀ K`. The constants
(`P4D_PLAN.md` §3) are chosen in the order of the quantifiers of `p4d_first_half`:
`d₁ = min(d₁Max, 10⁻¹⁰)`, `g = 802`, `f = 802⌈10¹²/d₁²⌉`, `L = f`, `j = 420·C(g,2)·L`,
`j_P = 60·C(g,2)·L·f`, `K_c = f j` (coarse clusters), `K_f = L K_c` (fine clusters),
`ξ = min(ξMax, 1/(1024L))`, `γ = min(d₃, d₁/(10⁷g²K_c f²))`, `K₂ = 2K' + 1` a prime with
`K' ≥ 10¹³K_f/γ`, `p = 10¹⁰/K₂`, `ε₁ = 10⁻²⁰K_f⁻⁸K₂⁻²`, `ε₃ = 10⁻²⁰K₂⁻⁸`, `δ` the minimum of
the smallness thresholds and `ε₀ = δ²`, `K = 8 K_f K₂`; for each graph: `t = |A|/K`,
`m = 8LK₂t`, `m_S = 8K₂t`, `m₂ = 8K_f t`, `r = ⌊γm⌋`, `ñ` by the Chinese remainder theorem
(`exists_crt_window`), and the numerical hypotheses come from `p4d_grob_nums`,
`p4d_label_nums`, `p4d_graph_nums` and `p4d_254_nums`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

/-- The hierarchy `ε₀ ≪ ε ≪ 1/K` of `exists_scheme` and Lemmas 2.7.3–2.7.5. -/
theorem p4d_eps_hier {K : ℕ} {ε ε₀ δ : ℝ} (hK : 2 ≤ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε₀ : 0 ≤ ε₀) (hε₀δ : ε₀ ≤ δ) (hδε : δ ≤ ε ^ 2 / (32 * (K : ℝ) ^ 5)) :
    ε₀ ≤ ε ∧ 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2 ∧
      4 * ((K : ℝ) + 2) * (K : ℝ) ^ 2 * ε₀ ≤ (ε / (2 * K)) ^ 2 := by
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK5 : (0 : ℝ) < 32 * (K : ℝ) ^ 5 := by positivity
  have h1 : ε₀ * (32 * (K : ℝ) ^ 5) ≤ ε ^ 2 := by
    have := (le_div_iff₀ hK5).mp (hε₀δ.trans hδε); linarith
  have hK1 : (1 : ℝ) ≤ 32 * (K : ℝ) ^ 5 := by
    have : (1 : ℝ) ≤ (K : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : ε₀ ≤ ε₀ * (32 * (K : ℝ) ^ 5) := le_mul_of_one_le_right hε₀ hK1
    linarith
  · have : 8 * (K : ℝ) ^ 4 ≤ 32 * (K : ℝ) ^ 5 := by
      have : (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left this hε₀
    linarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    have e : 4 * ((K : ℝ) + 2) * (K : ℝ) ^ 2 * ε₀ * (2 * K) ^ 2 =
        ε₀ * (16 * ((K : ℝ) + 2) * (K : ℝ) ^ 4) := by ring
    rw [e]
    have : 16 * ((K : ℝ) + 2) * (K : ℝ) ^ 4 ≤ 32 * (K : ℝ) ^ 5 := by
      have : (0 : ℝ) ≤ (K : ℝ) ^ 4 := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left this hε₀
    linarith

/-- Sizes in a framework. -/
theorem p4d_frame_facts {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε₀ : ℝ} {K D : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) (hreg : ∀ v, G.degree v = D) (hε₀ : 0 ≤ ε₀)
    (hε₀1 : ε₀ ≤ 1 / 3) (hn : 1 ≤ Fintype.card V) :
    2 * #A ≤ Fintype.card V ∧ (Fintype.card V : ℝ) ≤ 3 * #A ∧
      (D : ℝ) ≤ #A + 2 * (ε₀ * Fintype.card V) ∧
      (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * Fintype.card V ∧ #A ≤ #(A₀ ∪ A) ∧ #B ≤ #(B₀ ∪ B) := by
  have hexc := hF.card_exceptional
  push_cast at hexc
  have hAB : #A = #B := hF.card_eq
  have h1 : 2 * #A ≤ Fintype.card V := by
    have := card_union_of_disjoint hF.disjoint_A_B
    have := card_le_univ (A ∪ B)
    omega
  have hcover : Fintype.card V ≤ #A + #A₀ + #B + #B₀ := by
    calc Fintype.card V = #(univ : Finset V) := card_univ.symm
      _ ≤ #(A ∪ A₀ ∪ B ∪ B₀) := card_le_card fun v _ => by
          rcases hF.cover v with h | h | h | h <;> simp [h]
      _ ≤ #(A ∪ A₀ ∪ B) + #B₀ := card_union_le _ _
      _ ≤ #(A ∪ A₀) + #B + #B₀ := by gcongr; exact card_union_le _ _
      _ ≤ #A + #A₀ + #B + #B₀ := by gcongr; exact card_union_le _ _
  have hcR : (Fintype.card V : ℝ) ≤ #A + #A₀ + #B + #B₀ := by exact_mod_cast hcover
  have hABR : (#A : ℝ) = #B := by exact_mod_cast hAB
  have hnR : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hεn : ε₀ * Fintype.card V ≤ Fintype.card V / 3 := by
    have := mul_le_mul_of_nonneg_right hε₀1 (by linarith : (0:ℝ) ≤ Fintype.card V); linarith
  have h2 : (Fintype.card V : ℝ) ≤ 3 * #A := by linarith
  have hA0 : 0 < #A := by
    have : (0 : ℝ) < #A := by linarith
    exact_mod_cast this
  obtain ⟨v, hv⟩ : A.Nonempty := card_pos.mp hA0
  have hE : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * Fintype.card V := by
    have : #(A₀ ∪ B₀) ≤ #A₀ + #B₀ := card_union_le _ _
    have : (#(A₀ ∪ B₀) : ℝ) ≤ #A₀ + #B₀ := by exact_mod_cast this
    linarith
  have h3 : (D : ℝ) ≤ #A + 2 * (ε₀ * Fintype.card V) := by
    obtain ⟨hA, -⟩ := p4d_nb_side_bounds hF (le_refl G)
    have := (hA v hv).1
    rw [hreg v] at this
    have : (neighboursIn G A v : ℝ) ≤ #A := by
      exact_mod_cast DenseHamDecomp.neighboursIn_le_card G A v
    linarith
  exact ⟨h1, h2, h3, hE, card_le_card subset_union_right, card_le_card subset_union_right⟩


set_option maxHeartbeats 40000000 in
/-- **Steps 2–8 hold** for suitable constants `ε₀`, `K`. -/
theorem p4d_steps2to8 :
    ∃ ε₀ : ℝ, ∃ K : ℕ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10 ^ 14 ∧ 0 < K ∧ Steps2to8.{u} ε₀ K := by
  obtain ⟨d₁Max, hd₁Max, H1⟩ := p4d_first_half.{u}
  obtain ⟨d₁, hd₁0, hd₁M, hd₁s⟩ : ∃ d₁ : ℝ, 0 < d₁ ∧ d₁ ≤ d₁Max ∧ d₁ ≤ 1 / 10 ^ 10 :=
    ⟨min d₁Max (1 / 10 ^ 10), lt_min hd₁Max (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hd₁1 : d₁ ≤ 1 := hd₁s.trans (by norm_num)
  obtain ⟨ξMax, hξMax, H2⟩ := H1 d₁ hd₁0 hd₁M
  -- `f`, `L`, `j`, `j_P`, `K_c`, `K_f`
  obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ⌈(10:ℝ) ^ 12 / d₁ ^ 2⌉₊ := ⟨_, rfl⟩
  have hFR : (10:ℝ) ^ 12 ≤ d₁ ^ 2 * F := by
    have h := Nat.le_ceil ((10:ℝ) ^ 12 / d₁ ^ 2)
    rw [← hF, div_le_iff₀ (by positivity)] at h
    linarith
  obtain ⟨-, -, hFN⟩ := p4d_f_facts hd₁0 hd₁s hFR
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = 802 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = g.choose 2 := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hC]; exact Nat.choose_pos (by omega)
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = g * F := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = f := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = 420 * C * L := ⟨_, rfl⟩
  obtain ⟨jP, hjP⟩ : ∃ jP : ℕ, jP = 60 * C * L * f := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, Kc = f * j := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℕ, Kf = L * Kc := ⟨_, rfl⟩
  have hf1 : 802 ≤ f := by rw [hf, hg]; omega
  have hf0 : 0 < f := by omega
  have hL1 : 802 ≤ L := by omega
  have hj420 : 420 * L ≤ j := by rw [hj]; exact Nat.mul_le_mul_right L (by omega)
  have hCLf : 0 < C * L * f := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hf0
  have hjP60 : 60 ≤ jP := by
    rw [hjP, show 60 * C * L * f = 60 * (C * L * f) by ring]
    exact Nat.le_mul_of_pos_right 60 hCLf
  have hiP' : f * j = 7 * jP := by rw [hj, hjP, hL]; ring
  have hjKc : j ≤ Kc := by rw [hKc]; exact Nat.le_mul_of_pos_left j hf0
  have hKc392 : 392 ≤ Kc := by omega
  have hKcKf : Kc ≤ Kf := by rw [hKf]; exact Nat.le_mul_of_pos_left Kc (by omega)
  have hKc7 : Kc = 7 * jP := by rw [hKc, hiP']
  have hKf2 : 2 ≤ Kf := by omega
  have hKfR : (2 : ℝ) ≤ Kf := by exact_mod_cast hKf2
  have hKcR : (392 : ℝ) ≤ Kc := by exact_mod_cast hKc392
  have hLR : (802 : ℝ) ≤ L := by exact_mod_cast hL1
  -- `ξ`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, ξ = min ξMax (1 / (1024 * (L : ℝ))) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ]; exact lt_min hξMax (by positivity)
  have hξM : ξ ≤ ξMax := by rw [hξ]; exact min_le_left _ _
  have hξL : ξ ≤ 1 / (1024 * (L : ℝ)) := by rw [hξ]; exact min_le_right _ _
  have hξ1 : ξ ≤ 1 := hξL.trans (by rw [div_le_one (by positivity)]; linarith)
  obtain ⟨d₃, hd₃, H3⟩ := H2 Kc L ξ (by omega) hξ0 hξM hξL
  -- `γ`
  have hX1 : (1 : ℝ) ≤ 10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2 := by
    have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by rw [hg]; norm_num)
    have hf2 : (1 : ℝ) ≤ (f : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ f))
    have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hg2 (by linarith : (1:ℝ) ≤ Kc)) hf2
    linarith
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min d₃ (d₁ / (10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2)) :=
    ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; exact lt_min hd₃ (by positivity)
  have hγd₃ : γ ≤ d₃ := by rw [hγ]; exact min_le_left _ _
  have hγd : γ ≤ d₁ / (10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2) := by
    rw [hγ]; exact min_le_right _ _
  have hγX : γ * (10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2) ≤ d₁ :=
    (le_div_iff₀ (by linarith)).mp hγd
  have hγ1 : γ ≤ 1 := by
    have : d₁ / (10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2) ≤ d₁ := div_le_self hd₁0.le hX1
    linarith
  -- `K₂ = 2K' + 1`
  obtain ⟨K', hK'b, hK'p⟩ := exists_odd_prime_ge (⌈10 ^ 13 * (Kf : ℝ) / γ⌉₊ + Kf + 2)
  have hK'2 : 2 ≤ K' := by omega
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, K₂ = 2 * K' + 1 := ⟨_, rfl⟩
  have hKfK₂ : Kf < K₂ := by omega
  have hK'R : 10 ^ 13 * (Kf : ℝ) / γ ≤ K' := by
    have h1 := Nat.le_ceil (10 ^ 13 * (Kf : ℝ) / γ)
    have h2 : ((⌈10 ^ 13 * (Kf : ℝ) / γ⌉₊ : ℕ) : ℝ) ≤ K' := by exact_mod_cast (by omega : ⌈10 ^ 13 * (Kf : ℝ) / γ⌉₊ ≤ K')
    linarith
  have hK₂R : (K₂ : ℝ) = 2 * (K' : ℝ) + 1 := by rw [hK₂]; push_cast; ring
  have hK'0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
  have hK₂γ' : 10 ^ 13 * (Kf : ℝ) ≤ γ * (K₂ : ℝ) := by
    have := (div_le_iff₀ hγ0).mp hK'R
    have : 0 ≤ γ * K' := by positivity
    rw [hK₂R]; linarith
  have hK₂γ : 10 ^ 13 * (Kc : ℝ) ≤ γ * (K₂ : ℝ) := by
    have : (Kc : ℝ) ≤ Kf := by exact_mod_cast hKcKf
    linarith
  have hK₂big : (10 : ℝ) ^ 13 ≤ (K₂ : ℝ) := by
    have : γ * (K₂ : ℝ) ≤ (K₂ : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) hγ1
    linarith
  have hKfK₂R : (Kf : ℝ) ≤ (K₂ : ℝ) := by exact_mod_cast hKfK₂.le
  -- `p`, `ε₁`, `ε₃`, `δ`, `ε₀`
  have hK₂1 : (1 : ℝ) ≤ (K₂ : ℝ) := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 10 ^ 10 / (K₂ : ℝ) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp16 : p ≤ 1 / 16 := by
    rw [hp, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = 1 / (10 ^ 20 * (Kf : ℝ) ^ 8 * (K₂ : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨ε₃, hε₃⟩ : ∃ ε₃ : ℝ, ε₃ = γ / (10 ^ 30 * (K₂ : ℝ) ^ 8 * Kc) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₃0 : 0 < ε₃ := by rw [hε₃]; positivity
  have hε₁X : ε₁ * (10 ^ 20 * (Kf : ℝ) ^ 8 * (K₂ : ℝ) ^ 2) = 1 := by rw [hε₁]; field_simp
  have hε₃X : ε₃ * (10 ^ 30 * (K₂ : ℝ) ^ 8 * Kc) = γ := by rw [hε₃]; field_simp
  have hKf8 : (1 : ℝ) ≤ (Kf : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  have hK₂8 : (1 : ℝ) ≤ (K₂ : ℝ) ^ 8 := one_le_pow₀ hK₂1
  have hε₁1 : ε₁ ≤ 1 := by
    rw [hε₁, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (K₂ : ℝ) ^ 2 := one_le_pow₀ hK₂1
    have := one_le_mul_of_one_le_of_one_le hKf8 this
    linarith
  have hε₃1 : ε₃ ≤ 1 := by
    rw [hε₃, div_le_one (by positivity)]
    have := one_le_mul_of_one_le_of_one_le hK₂8 (by linarith : (1:ℝ) ≤ Kc)
    linarith
  obtain ⟨cp, hcp⟩ : ∃ cp : ℝ, cp = (p ^ 3 * (1 / 10240) / 32768) ^ 3 := ⟨_, rfl⟩
  have hcp0 : 0 < cp := by rw [hcp]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (1 / 10 ^ 16) (min (ε₁ ^ 2 / (32 * (Kf : ℝ) ^ 5))
      (min (ε₃ ^ 2 / (32 * (K₂ : ℝ) ^ 5)) (min (ξ ^ 2 / (10 ^ 48 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2))
      (min (γ / (10 ^ 22 * (K₂ : ℝ) ^ 4 * Kc)) (min (cp / (2 * (K₂ : ℝ)))
      (1 / (10 ^ 11 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2))))))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    refine lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hδa : δ ≤ 1 / 10 ^ 16 := by rw [hδ]; exact min_le_left _ _
  have hδb : δ ≤ ε₁ ^ 2 / (32 * (Kf : ℝ) ^ 5) := by
    rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ ε₃ ^ 2 / (32 * (K₂ : ℝ) ^ 5) := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd : δ ≤ ξ ^ 2 / (10 ^ 48 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2) := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hδe : δ ≤ γ / (10 ^ 22 * (K₂ : ℝ) ^ 4 * Kc) := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hδf : δ ≤ cp / (2 * (K₂ : ℝ)) := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδg : δ ≤ 1 / (10 ^ 11 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) := by
    rw [hδ]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hδ1 : δ ≤ 1 := hδa.trans (by norm_num)
  obtain ⟨ε₀, hε₀⟩ : ∃ ε₀ : ℝ, ε₀ = δ * δ := ⟨_, rfl⟩
  have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
  have hε₀δ : ε₀ ≤ δ := by rw [hε₀]; exact mul_le_of_le_one_left hδ0.le hδ1
  have hε₀14 : ε₀ ≤ 1 / 10 ^ 14 := by
    rw [hε₀]; have := mul_le_mul hδa hδa hδ0.le (by norm_num); linarith
  have hsq : √ε₀ = δ := by rw [hε₀]; exact Real.sqrt_mul_self hδ0.le
  -- the hierarchies
  obtain ⟨hh1, hh2, hh3⟩ := p4d_eps_hier hKf2 hε₁0 hε₁1 hε₀0.le hε₀δ hδb
  obtain ⟨hk1, hk2, hk3⟩ := p4d_eps_hier (K := K₂) (by omega) hε₃0 hε₃1 hε₀0.le hε₀δ hδc
  have hε₀d : 10 ^ 48 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 * ε₀ ≤ ξ ^ 2 := by
    have := (le_div_iff₀ (by positivity)).mp (hε₀δ.trans hδd); linarith
  have hε₁9 : 10 ^ 9 * (Kf : ℝ) ^ 4 * ε₁ ≤ 1 := by
    have h1 : 10 ^ 9 * (Kf : ℝ) ^ 4 ≤ 10 ^ 20 * (Kf : ℝ) ^ 8 * (K₂ : ℝ) ^ 2 := by
      have : (Kf : ℝ) ^ 4 ≤ (Kf : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have : (1 : ℝ) ≤ (K₂ : ℝ) ^ 2 := one_le_pow₀ hK₂1
      have : (Kf : ℝ) ^ 8 ≤ (Kf : ℝ) ^ 8 * (K₂ : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) this
      linarith
    have := mul_le_mul_of_nonneg_right h1 hε₁0.le
    linarith
  have hε₃9 : 10 ^ 9 * (K₂ : ℝ) ^ 4 * ε₃ ≤ 1 := by
    have h1 : 10 ^ 9 * (K₂ : ℝ) ^ 4 ≤ 10 ^ 30 * (K₂ : ℝ) ^ 8 * Kc := by
      have : (K₂ : ℝ) ^ 4 ≤ (K₂ : ℝ) ^ 8 :=
        pow_le_pow_right₀ hK₂1 (by norm_num)
      have : (K₂ : ℝ) ^ 8 ≤ (K₂ : ℝ) ^ 8 * Kc := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_right h1 hε₃0.le
    linarith
  -- `N`
  obtain ⟨NF, HF⟩ := H3 Kf K' p ε₀ (by omega) hK'2 hp0 hp16 hε₀0
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 10 ^ 10 * (Kf : ℝ) ^ 4 * (K₂ : ℝ) ^ 4 +
      3 * ((Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) + 100 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 10 ^ 32 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = 10 ^ 20 * (K₂ : ℝ) ^ 4 * Kc := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; positivity
  have hc₃0 : 0 ≤ c₃ := by rw [hc₃]; positivity
  obtain ⟨Nc, hNc⟩ : ∃ Nc : ℕ, Nc = ⌈c₁ / ε₀ + c₂ / (ξ ^ 2 * ε₀) + c₃ / (γ * δ)⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 8 * Kf * K₂ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)
  refine ⟨ε₀, K, hε₀0, hε₀14, hK0, Nc + 3 * K * NF + 3 * K, ?_⟩
  intro V _ _ G _ D A A₀ B B₀ w₁ w₂ hN hreg hDn' hF hΔ hw hw₁ hw₂
  -- the size of the graph
  have hnc : c₁ / ε₀ + c₂ / (ξ ^ 2 * ε₀) + c₃ / (γ * δ) ≤ Fintype.card V := by
    have h1 := Nat.le_ceil (c₁ / ε₀ + c₂ / (ξ ^ 2 * ε₀) + c₃ / (γ * δ))
    rw [← hNc] at h1
    have h2 : (Nc : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : Nc ≤ Fintype.card V)
    linarith
  have hq1 : 0 ≤ c₁ / ε₀ := by positivity
  have hq2 : 0 ≤ c₂ / (ξ ^ 2 * ε₀) := by positivity
  have hq3 : 0 ≤ c₃ / (γ * δ) := by positivity
  have hb1 : c₁ ≤ ε₀ * Fintype.card V := by
    have := (div_le_iff₀ hε₀0).mp (show c₁ / ε₀ ≤ Fintype.card V by linarith); linarith
  have hb2 : c₂ ≤ ξ ^ 2 * (ε₀ * Fintype.card V) := by
    have := (div_le_iff₀ (by positivity)).mp (show c₂ / (ξ ^ 2 * ε₀) ≤ Fintype.card V by linarith)
    linarith
  have hb3 : c₃ ≤ γ * (δ * Fintype.card V) := by
    have := (div_le_iff₀ (by positivity)).mp (show c₃ / (γ * δ) ≤ Fintype.card V by linarith)
    linarith
  have hn1 : 1 ≤ Fintype.card V := by
    have : 1 ≤ 3 * K := by omega
    omega
  obtain ⟨h2a, h3a, hDa, hE, hAA, hBB⟩ :=
    p4d_frame_facts hF hreg hε₀0.le (by linarith) hn1
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hA0R : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  -- the cluster sizes
  obtain ⟨t, ht⟩ := hF.dvd
  have h3aN : Fintype.card V ≤ 3 * #A := by exact_mod_cast h3a
  have hNt : NF + 1 ≤ t := by
    have h1 : K * (NF + 1) ≤ K * t := by
      have : 3 * K * NF + 3 * K ≤ 3 * (K * t) := by rw [← ht]; omega
      have e : 3 * K * NF + 3 * K = 3 * (K * (NF + 1)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hK0
  have ht1 : 1 ≤ t := by omega
  obtain ⟨mS, hmS⟩ : ∃ mS : ℕ, mS = 8 * K₂ * t := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L * K₂ * t := ⟨_, rfl⟩
  obtain ⟨mWalk, hmW⟩ : ∃ mWalk : ℕ, mWalk = L * K₂ * t := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℕ, m₂ = 8 * Kf * t := ⟨_, rfl⟩
  have hAmS : #A = Kf * mS := by rw [ht, hK, hmS]; ring
  have hAm₂ : #A = K₂ * m₂ := by rw [ht, hK, hm₂]; ring
  have hmKc : m * Kc = #A := by rw [ht, hK, hm, hKf]; ring
  have hmKcR : (m : ℝ) * Kc = #A := by exact_mod_cast hmKc
  have htm₂ : t ≤ m₂ := by rw [hm₂]; exact Nat.le_mul_of_pos_left t (by positivity)
  have htA : t ≤ #A := by rw [ht]; exact Nat.le_mul_of_pos_left t hK0
  -- `r`, `P`
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊γ * (m : ℝ)⌋₊ := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℕ, r₂ = r * (96 * 2 * g ^ 2 * Kc) := ⟨_, rfl⟩
  obtain ⟨r₃, hr₃⟩ : ∃ r₃ : ℕ, r₃ = r * j := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s : ℕ, s = parityRounds d₁ m r₂ r r₃ (L * f) := ⟨_, rfl⟩
  have hs : s ≤ ⌊d₁ * (m : ℝ)⌋₊ + r₂ + r := by rw [hsd]; unfold parityRounds; exact Nat.sub_le _ _
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = r * (f * Kc) + s * 7 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℕ, E0 = ⌈ε₀ * Fintype.card V⌉₊ := ⟨_, rfl⟩
  have hE0a : ε₀ * Fintype.card V ≤ E0 := by rw [hE0]; exact Nat.le_ceil _
  have hE0b : (E0 : ℝ) ≤ ε₀ * Fintype.card V + 1 := by
    rw [hE0]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 1 + 5 * E0 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = 2 * E0 := ⟨_, rfl⟩
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : ℕ, Δ = 2 * (P * T) / mS + 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = Nat.sqrt (2 * (P * T)) + 1 := ⟨_, rfl⟩
  obtain ⟨eF, heF⟩ : ∃ eF : ℕ, eF = ⌈26 * ε₀ * mS⌉₊ := ⟨_, rfl⟩
  -- `T` is small
  have hTc : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T ≤ ξ ^ 2 * mS := by
    have hTR : (T : ℝ) ≤ 6 + 5 * (ε₀ * Fintype.card V) := by
      have : (T : ℝ) = 1 + 5 * E0 := by rw [hT]; push_cast; ring
      linarith
    have h1 := mul_le_mul_of_nonneg_left hTR (by positivity : (0:ℝ) ≤ 10 ^ 30 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2)
    have h3 := mul_le_mul_of_nonneg_right hε₀d hn0
    have hξ0' : (0 : ℝ) ≤ ξ ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_left (show ε₀ * Fintype.card V ≤ Fintype.card V / 10 ^ 14 by
      have := mul_le_mul_of_nonneg_right hε₀14 hn0; linarith) hξ0'
    have h5 := mul_le_mul_of_nonneg_left h3a hξ0'
    have hmSR : (Kf : ℝ) * mS = #A := by exact_mod_cast hAmS.symm
    have h6 : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * T * Kf ≤ ξ ^ 2 * mS * Kf := by
      have : ξ ^ 2 * mS * Kf = ξ ^ 2 * #A := by rw [← hmSR]; ring
      rw [this]
      have hb2' := hb2
      rw [hc₂] at hb2'
      linarith
    exact le_of_mul_le_mul_right h6 (by linarith)
  have hε₂ : (10:ℝ) ^ 30 * (L:ℝ) ^ 4 * Kf * (26 * ε₀) ≤ ξ ^ 2 := by
    have : (Kf : ℝ) ≤ (Kf : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 10 ^ 30 * (L : ℝ) ^ 4 * ε₀)
    have : (0:ℝ) ≤ ξ ^ 2 := by positivity
    linarith
  -- the numbers of `G^rob`
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19,
    g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38,
    g39, g40, g41⟩ :=
    p4d_grob_nums (N := NF) (K₂ := K₂) (H₀ := mS) hd₁0 hd₁s hg hf hFR hL hC1 hj hjP hKc hKf
      hγ0 hγX hγd₃ hξ0 hξL ht1 (by omega) (by omega) hm hmS hmW hr hr₂ hr₃ hs hP (by omega) hTc hΔd
      rfl hM (by positivity) hε₂ heF
  -- the slot counts of the labels
  obtain ⟨tc, htc⟩ : ∃ tc : ℕ, tc = r + 1 := ⟨_, rfl⟩
  obtain ⟨tp, htp⟩ : ∃ tp : ℕ, tp = s / (L ^ 2 * (jP - 3) ^ 2) + 1 := ⟨_, rfl⟩
  have hγL : γ * (10 ^ 7 * (L : ℝ) ^ 2 * Kc) ≤ d₁ := by
    have hLf : (L : ℝ) = f := by rw [hL]
    have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ (by rw [hg]; norm_num)
    have h1 : 10 ^ 7 * (L : ℝ) ^ 2 * Kc ≤ 10 ^ 7 * (g : ℝ) ^ 2 * Kc * (f : ℝ) ^ 2 := by
      rw [hLf]
      have h2 : (0:ℝ) ≤ 10 ^ 7 * Kc * (f:ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hg1 h2
      linarith
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    linarith
  obtain ⟨lb1, lb2, lb3⟩ := p4d_label_nums (d₁ := d₁) (γ := γ) (L := L) (j := j) (jP := jP)
    (Kc := Kc) (Kf := Kf) (m := m) (r := r) (r₃ := r₃) (s := s) (tc := tc) (tp := tp)
    hd₁0 hd₁s (by omega) hKc7 (by omega) hKf hKc392 hγ0 hγL g40 g41 hr₃ htc htp (by omega)
  -- `ñ` (Chinese remainder theorem)
  have hPa : (P : ℝ) ≤ #A / 10 ^ 10 := by
    have h1 : (m : ℝ) * 392 ≤ #A := by
      rw [← hmKcR]; exact mul_le_mul_of_nonneg_left hKcR (Nat.cast_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hd₁s (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    linarith
  have hb1' := hb1
  rw [hc₁] at hb1'
  have hK44 : (0:ℝ) ≤ 10 ^ 10 * (Kf : ℝ) ^ 4 * (K₂ : ℝ) ^ 4 := by positivity
  have hD2R : ((D : ℝ) - 1) / 2 ≤ ((D / 2 : ℕ) : ℝ) := by
    have h1 := Nat.div_add_mod D 2
    have h3 : ((2 * (D / 2) + D % 2 : ℕ) : ℝ) = D := by exact_mod_cast h1
    have h4 : ((D % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : D % 2 ≤ 1)
    push_cast at h3; linarith
  have hDlo : (Fintype.card V : ℝ) / 2 - 1 ≤ D := by
    have : Fintype.card V ≤ 2 * D + 2 := by omega
    have : ((Fintype.card V : ℕ) : ℝ) ≤ ((2 * D + 2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hε₀n14 : ε₀ * Fintype.card V ≤ Fintype.card V / 10 ^ 14 := by
    have := mul_le_mul_of_nonneg_right hε₀14 hn0; linarith
  have h2aR : 2 * (#A : ℝ) ≤ Fintype.card V := by exact_mod_cast h2a
  have hJ : E0 + 8 + Kf ^ 2 * K₂ ^ 2 + P ≤ D / 2 := by
    have : ((E0 + 8 + Kf ^ 2 * K₂ ^ 2 + P : ℕ) : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hco := coprime_sq_of_prime_gt (a := Kf) (q := K₂) (by omega) ((by rw [hK₂]; exact hK'p)) hKfK₂
  obtain ⟨ñ, hñlo, hñhi, hdvd1, hdvd2⟩ :=
    exists_crt_window (M₁ := Kf ^ 2) (M₂ := K₂ ^ 2) (pow_pos (by omega) 2) (pow_pos (by omega) 2) hco
      (E0 + 8) (D / 2) P hJ
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℕ, L₁ = (D / 2 - ñ - 0) / Kf ^ 2 := ⟨_, rfl⟩
  have hDL₁ : D = 2 * ñ + D % 2 + 2 * Kf ^ 2 * L₁ := by
    have h := degree_split_of_dvd (D := D) (ñ := ñ) (J := 0) (M := Kf ^ 2) (by omega)
      (by rw [Nat.sub_zero]; exact hdvd1)
    rw [mul_zero, add_zero] at h
    rw [hL₁]; exact h
  obtain ⟨L₂, hL₂⟩ : ∃ L₂ : ℕ, L₂ = (D / 2 - ñ - P) / K₂ ^ 2 := ⟨_, rfl⟩
  have hDL₂ : D = 2 * ñ + D % 2 + 2 * P + 2 * K₂ ^ 2 * L₂ := by
    rw [hL₂]; exact degree_split_of_dvd (by omega) hdvd2
  have hñ1 : ε₀ * Fintype.card V + 8 ≤ (ñ : ℝ) := by
    have : ((E0 + 8 : ℕ) : ℝ) ≤ ñ := by exact_mod_cast hñlo
    push_cast at this; linarith
  have hñ2 : (ñ : ℝ) ≤ 3 * (ε₀ * Fintype.card V) := by
    have : ((ñ : ℕ) : ℝ) ≤ ((E0 + 8 + Kf ^ 2 * K₂ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hñhi.le
    push_cast at this; linarith
  -- the remaining counts
  obtain ⟨rf, hrf⟩ : ∃ rf : ℕ, rf = ⌈δ * Fintype.card V + 100 * (ε₁ * Fintype.card V)⌉₊ := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : ℕ, rs = ⌈δ * Fintype.card V + 100 * (ε₃ * Fintype.card V)⌉₊ := ⟨_, rfl⟩
  obtain ⟨Lℓ, hLℓ⟩ : ∃ Lℓ : ℕ, Lℓ = ⌈δ * Fintype.card V⌉₊ := ⟨_, rfl⟩
  have hrf1 : δ * Fintype.card V + 100 * (ε₁ * Fintype.card V) ≤ rf := by rw [hrf]; exact Nat.le_ceil _
  have hrf2 : (rf : ℝ) ≤ δ * Fintype.card V + 100 * (ε₁ * Fintype.card V) + 1 := by
    rw [hrf]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hrs1 : δ * Fintype.card V + 100 * (ε₃ * Fintype.card V) ≤ rs := by rw [hrs]; exact Nat.le_ceil _
  have hrs2 : (rs : ℝ) ≤ δ * Fintype.card V + 100 * (ε₃ * Fintype.card V) + 1 := by
    rw [hrs]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hLℓ1 : δ * Fintype.card V ≤ Lℓ := by rw [hLℓ]; exact Nat.le_ceil _
  have hLℓ2 : (Lℓ : ℝ) ≤ δ * Fintype.card V + 1 := by
    rw [hLℓ]; exact (Nat.ceil_lt_add_one (by positivity)).le
  -- the graph-level numbers
  have hsmall : (δ + 100 * ε₁ + 100 * ε₃) * (10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) ≤ 1 := by
    have hX0 : (0 : ℝ) ≤ 10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 := by positivity
    have h1 : δ * (10 ^ 11 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2) ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp hδg; linarith
    have hKf28 : (Kf : ℝ) ^ 2 ≤ (Kf : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : 10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 ≤ (10 ^ 20 * (Kf : ℝ) ^ 8 * (K₂ : ℝ) ^ 2) / 10 ^ 10 := by
      have : (0 : ℝ) ≤ (K₂ : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hKf28 this
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hε₁0.le
    have hKf2K : (Kf : ℝ) ^ 2 ≤ (K₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hKfK₂R 2
    have hK₂48 : (K₂ : ℝ) ^ 4 ≤ (K₂ : ℝ) ^ 8 := pow_le_pow_right₀ hK₂1 (by norm_num)
    have h4 : 10 ^ 10 * (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 ≤ (10 ^ 30 * (K₂ : ℝ) ^ 8 * Kc) / 10 ^ 20 := by
      have : (Kf : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 ≤ (K₂ : ℝ) ^ 2 * (K₂ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hKf2K (by positivity)
      have : (K₂ : ℝ) ^ 8 ≤ (K₂ : ℝ) ^ 8 * Kc := le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hε₃0.le
    linarith
  have hTsmall : 10 ^ 32 * (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 * δ ≤ ξ ^ 2 := by
    have := (le_div_iff₀ (by positivity)).mp hδd
    have : (0 : ℝ) ≤ (L : ℝ) ^ 4 * (Kf : ℝ) ^ 2 * δ := by positivity
    linarith
  have hb2' := hb2
  rw [hc₂] at hb2'
  have hKK0 : (0:ℝ) ≤ (Kf:ℝ) ^ 2 * (K₂:ℝ) ^ 2 := by positivity
  have hmSa : Kf * mS = #A := hAmS.symm
  have htt : ((tc + tp : ℕ) : ℝ) * (10 ^ 10 * (Kf : ℝ) ^ 2) ≤
      2 * (#A : ℝ) + 2 * (10 ^ 10 * (Kf : ℝ) ^ 2) := by rw [← hmKcR]; exact lb3
  obtain ⟨gr1, gr2, gr3, gr4, gr5, gr6, -, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16,
    gr17, gr18, gr19, gr20, gr21, gr22, gr23⟩ :=
    p4d_graph_nums (n := Fintype.card V) (a := #A) (D := D) (ñ := ñ) (q := 2 * ñ + D % 2)
      (P := P) (r := r) (rf := rf) (rs := rs) (t := tc + tp) (E := #(A₀ ∪ B₀)) (L₂ := L₂)
      (Kf := Kf) (K₂ := K₂) (L := L) (mS := mS) (T := T) (E0 := E0) (ε₀ := ε₀) (δ := δ)
      (ε₁ := ε₁) (ε₃ := ε₃) (ξ := ξ)
      h2a h3a (by omega) hDa hñ1 hñ2 rfl hPa hE hε₀ hδ0 hδa hε₁0.le hε₃0.le (by omega) (by omega)
      hsmall (by linarith) hrf2 hrs2 htt hDL₂ hmSa hT hE0b hTsmall (by linarith)
  -- Lemma 2.5.4 of the second application
  subst hK₂
  obtain ⟨r', hr'⟩ : ∃ r' : ℕ,
      r' = ((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1)) / (m₂ / Lℓ) + 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = γ / (10 * (Kc : ℝ)) := ⟨_, rfl⟩
  obtain ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℝ, μ₀ = 1 - (((D : ℝ) + 2 * r - ((2 * ñ + D % 2 : ℕ) : ℝ) - 2 * P -
      ε₀ * Fintype.card V) / ((2 * K' + 1 : ℕ) : ℝ) -
      ((2 * K' + 1 : ℕ) : ℝ) * (((2 * K' + 1 : ℕ) : ℝ) * rs)) / m₂ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (((2 * K' + 1 : ℕ) : ℝ) * (((2 * K' + 1 : ℕ) : ℝ) * rs) +
      2 * (ε₀ * Fintype.card V) / ((2 * K' + 1 : ℕ) : ℝ)) / m₂ := ⟨_, rfl⟩
  have hr254 : γ * #A / Kc - 1 ≤ (r : ℝ) := by
    have h1 := Nat.lt_floor_add_one (γ * (m : ℝ))
    rw [← hr] at h1
    have hm' : (m : ℝ) = #A / Kc := by rw [← hmKcR]; field_simp
    rw [hm'] at h1
    have : γ * (#A / (Kc : ℝ)) = γ * #A / Kc := by ring
    linarith
  have hrP : r ≤ P := by
    rw [hP]
    have : r ≤ r * (f * Kc) := Nat.le_mul_of_pos_right r (by positivity)
    omega
  have hsmall254 : (δ + 100 * ε₃) * (10 ^ 20 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * Kc) ≤ γ := by
    have h1 := (le_div_iff₀ (by positivity)).mp hδe
    have hK₂48 : ((2 * K' + 1 : ℕ) : ℝ) ^ 4 ≤ ((2 * K' + 1 : ℕ) : ℝ) ^ 8 :=
      pow_le_pow_right₀ hK₂1 (by norm_num)
    have h2 : 10 ^ 20 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * Kc ≤
        10 ^ 30 * ((2 * K' + 1 : ℕ) : ℝ) ^ 8 * Kc / 10 ^ 10 := by
      have := mul_le_mul_of_nonneg_right hK₂48 (by positivity : (0:ℝ) ≤ Kc); linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hε₃0.le
    linarith
  have hbig254 : 10 ^ 20 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * Kc ≤ γ * (δ * Fintype.card V) := by
    rw [hc₃] at hb3; exact hb3
  have hcp254 : δ * (2 * ((2 * K' + 1 : ℕ) : ℝ)) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 := by
    rw [← hcp]; exact (le_div_iff₀ (by positivity)).mp hδf
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14⟩ :=
    p4d_254_nums (K' := K') (L₂ := L₂) (rs := rs) (Lℓ := Lℓ) (r' := r') (m₂ := m₂) (a := #A)
      (n := Fintype.card V) (D := D) (q := 2 * ñ + D % 2) (P := P) (r := r) (E := #(A₀ ∪ B₀))
      (ε₀ := ε₀) (δ := δ) (ε₃ := ε₃) (γ := γ) (Kc := (Kc : ℝ)) (ρ := ρ) (p := p) (θ := θ)
      (μ₀ := μ₀)
      hK'2 hAm₂.symm h2a h3a (by omega) hDa hDL₂ gr22 gr23 hrP hPa hr254 hE hε₀0.le hsq hδ0
      (hδa.trans (by norm_num)) hε₃0.le hrs2 hLℓ1 hLℓ2 hr' (by linarith) hγ0 hγ1 hρ hp hK₂γ
      hsmall254 hbig254 hcp254 hμ₀ hθ
  -- the remaining hypotheses
  have hKfq : Kf = L * f / f * (f * j) := by rw [Nat.mul_div_cancel L hf0, hKf, hKc]
  have hKfK : Kf ∣ K := ⟨8 * (2 * K' + 1), by rw [hK]; ring⟩
  have hK₂K : (2 * K' + 1) ∣ K := ⟨8 * Kf, by rw [hK]; ring⟩
  have hEN : #(A₀ ∪ B₀) ≤ E0 := by exact_mod_cast hE.trans hE0a
  have hTR : 1 + #(A₀ ∪ B₀) + 2 * R ≤ T := by omega
  have hRε : 2 * (ε₀ * Fintype.card V) ≤ R := by
    have : (R : ℝ) = 2 * E0 := by rw [hR]; push_cast; ring
    linarith
  have hAB := hF.card_eq
  refine ⟨ñ, gr17, gr18, gr19, by rw [hsq]; exact gr20, gr21, ?_⟩
  intro G₀ hG₀ hG₀q hi hii1 hii2 hiv1 hiv2 hv
  exact HF G G₀ D (2 * ñ + D % 2) K Kc f j jP g (L * f) m mWalk mS r₂ r₃ r R Δ mS eF M P L₁ rf
    (tc + tp) tc tp m₂ L₂ rs r' Lℓ T ε₁ (20 * ε₀) (26 * ε₀) ε₃ (1 / 1000) (1 / 1000 + 6 * ε₀) θ ρ μ₀
    A A₀ B B₀ w₁ w₂ hiP' (by omega) (by omega)
    (by omega) (by omega) (by omega) hreg hDn' hF hΔ hw hw₁ hw₂ hG₀ hG₀q hi hii1 hii2 hiv1 hiv2 hv
    hKfq hKfK hAmS (by linarith) hε₁0 hh1 hh3 (by linarith) gr1 hDL₁ hKf2 hh2 hε₁9 gr2 (by omega)
    gr3 gr4 (by rw [hsq]; exact hrf1) gr5 (by omega) (by omega) (by omega) (by omega) lb1
    (by rw [← hsd]; exact lb2) le_rfl hKc hKc7 g1 g2 g3 g4 g5 rfl g6 g7 g8 g9
    (by rw [← hC]; exact g10) g11 g12 le_rfl g13 g14 g15 g16 g17 g18 hr₂ g19 g20 g21 g22 g23 g24
    g25 g26 (by rw [hP, hsd]) hTR hRε g27 g28 (by positivity) g29 g30 g31 g32 g33 g34 g35 g36 g37
    g38 hK₂K hAm₂ hε₃0 hk1 hk3 (by linarith) gr8 hDL₂ gr9 hk2 hε₃9 gr10 gr11
    (by rw [hsq]; exact hrs1) gr12 gr13 gr14 gr15 (by rw [hsq]; exact gr16)
    n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14

/-- **Theorem 1.3.3** of Csaba–Kühn–Lo–Osthus–Treglown. -/
theorem theorem133 : Theorem133.{u} := theorem133_of_steps p4d_steps2to8

end CKLOT
