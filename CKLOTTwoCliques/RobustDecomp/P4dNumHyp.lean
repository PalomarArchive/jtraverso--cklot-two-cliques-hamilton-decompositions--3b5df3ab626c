/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.P4dComplete

@[expose] public section

/-!
# The numerical hypotheses of Corollary 2.9.5 with concrete constants (gap G4d)

`robustNumHyp_concrete`: `RobustNumHyp` with the constants of `P4D_PLAN.md` §3:
`d = 1/4`, `δ = 1/256`, `ε = 1/128`, `η = 1/8`, `a = 1/1024`, profile tolerance
`ε₀' = 1/(1024 L)` (`L = q/f` the number of styles), complete reduced digraphs, caps
`endpointCap = 2T`, `routeCap = 64T + 1`, `eC = ⌊mStyle/8⌋`, `eP = ⌊m/8⌋`. The remaining
hypotheses are the structural ones (divisibility, `g`, `f`, `L`, cluster numbers) and a few simple
inequalities between `T`, `mStyle`, `r₁ = ⌊d₁ m⌋`, `r₂`, `r₃`, `r` (all satisfiable along the
memoir's hierarchy: `T = O(ε₀ n)`, `r = γ m`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion

theorem nat_div_eight_cast (x : ℕ) : (x : ℝ) * (1/8) ≤ ((x / 8 : ℕ) : ℝ) + 1 := by
  have h : x < 8 * (x / 8 + 1) := by omega
  have h' : (x : ℝ) < 8 * (((x / 8 : ℕ) : ℝ) + 1) := by exact_mod_cast h
  linarith

set_option maxHeartbeats 4000000 in
/-- **`RobustNumHyp` with concrete constants.** -/
theorem robustNumHyp_concrete {d₁ d₃ ξ : ℝ} {Jn N T n f j jP g q m mWalk mStyle r₂ r₃ r L : ℕ}
    (hξ : ξ ≤ 1 / (1024 * (L : ℝ)))
    (hg : 802 ≤ g) (hgf : g ∣ f) (hfine : 4*2*390*(8*g^2) ≤ f)
    (hfoot : (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ)) (hscaleF : (16:ℝ) ≤ (d₁/128)^2*(f:ℝ))
    (hq : q = L * f) (hfL : f ≤ L) (hLn : L ∣ n) (hi : n = f * j) (hiP : n = 7 * jP)
    (hj : 11 ≤ j) (hjP : 11 ≤ jP)
    (hdivs : ∃ b d' : ℕ, f*n = b*10 ∧ f*n = d'*3*g.choose 2)
    (hn14 : 14 ∣ n) (hn210 : 210 ≤ n) (hnJ : n ≤ Jn)
    (hmW : m = 4*2*mWalk) (hmS : m = L * mStyle) (hfm : f ≤ m)
    (hS : 20000 * T + 2000 ≤ mStyle) (hNS : N + 70 * T + 3 ≤ mStyle) (hNW : N ≤ mWalk)
    (hr₂ : r₂ = r*(96*2*g^2*n)) (hr₃ : r * n = L * r₃)
    (hqr : q*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊) (hspace : r*n*f^2 ≤ m)
    (hr₂r₁ : r₂ + r ≤ ⌊d₁*(m:ℝ)⌋₊) (hr₃r₁ : r₃ ≤ ⌊d₁*(m:ℝ)⌋₊)
    (hpayC : 262144 * r₃ ≤ mStyle)
    (hpayP : 262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) ≤ m)
    (hrd₃ : r ≤ ⌊d₃*(m:ℝ)⌋₊) :
    RobustNumHyp (1/4) d₁ d₃ ξ (1/256) (1/128) Jn N (T := T) (n := n) (g := g) (q := q) (m := m)
      (mWalk := mWalk) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r)
      (fun _ : Fin f => completeDigraph j) (fun _ : Fin 7 => completeDigraph jP)
      (mStyle / 8) (m / 8) (2 * T) (64 * T + 1) (1 / (1024 * (L : ℝ))) (1/1024) (1/8) := by
  have hg2 : 0 < 8 * g ^ 2 := by positivity
  have hf300 : 300 ≤ f := by omega
  have hf0 : 0 < f := by omega
  have hL0 : 0 < L := lt_of_lt_of_le hf0 hfL
  have hqf : q / f = L := by rw [hq, Nat.mul_div_cancel _ hf0]
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hLR2 : (2 : ℝ) ≤ L := by
    have : 2 ≤ L := by omega
    exact_mod_cast this
  have hε₀' : 1 / (1024 * (L : ℝ)) ≤ 1 / 1024 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have hε₀'0 : 0 < 1 / (1024 * (L : ℝ)) := by positivity
  have hmSm : mStyle ≤ m := by rw [hmS]; exact Nat.le_mul_of_pos_left _ hL0
  have hloss : 2 * T + (64 * T + 1 + 2) + 2 * (2 * T) = 70 * T + 3 := by ring
  have hlossR : ((2 * T + (64 * T + 1 + 2) + 2 * (2 * T) : ℕ) : ℝ) = 70 * (T : ℝ) + 3 := by
    rw [hloss]; push_cast; ring
  -- `hallC`-type and `payC`-type inequalities for any size `x ≥ mStyle`
  have hhall : ∀ x : ℕ, mStyle ≤ x →
      1/128*(x:ℝ)+1 ≤ (1/4-2*(1/128))*((x-(2*T+(64*T+1+2)+2*(2*T)):ℕ):ℝ) := by
    intro x hx
    rw [Nat.cast_sub (by omega), hlossR]
    have : (20000 * (T:ℝ) + 2000) ≤ x := by exact_mod_cast (hS.trans hx)
    nlinarith
  have hpay : ∀ x : ℕ, mStyle ≤ x →
      (x:ℝ)*(1/256)+((2*T+(64*T+1+2)+2*(2*T):ℕ):ℝ) ≤
        ((x-(2*T+(64*T+1+2)+2*(2*T)):ℕ):ℝ)*(1/128) := by
    intro x hx
    rw [Nat.cast_sub (by omega), hlossR]
    have : (20000 * (T:ℝ) + 2000) ≤ x := by exact_mod_cast (hS.trans hx)
    nlinarith
  have hr₁ : (⌊d₁*(m:ℝ)⌋₊ : ℝ) ≥ 0 := Nat.cast_nonneg _
  have hs : parityRounds d₁ m r₂ r r₃ q ≤ ⌊d₁*(m:ℝ)⌋₊ + r₂ + r := by
    unfold parityRounds; omega
  refine
    { rcLoop := fun _ i => completeDigraph_loop j i
      rpLoop := fun _ i => completeDigraph_loop jP i
      rcRob := fun _ => completeDigraph_rob (by omega) (route_of_routeCap hj le_rfl)
      rpRob := fun _ => completeDigraph_rob (by omega) (route_of_routeCap hjP le_rfl)
      capT := le_rfl
      roomC := by omega
      roomP := by omega
      lossC := by omega
      NC := by omega
      lossP := by omega
      NP := by omega
      hallC := hhall mStyle le_rfl
      payC := hpay mStyle le_rfl
      hallP := hhall m hmSm
      payP := hpay m hmSm
      ξε₀ := hξ
      a0 := by norm_num
      η0 := by norm_num
      η1 := by norm_num
      scale := ?_
      ctol := by linarith
      gap := by linarith
      cutC := by have := nat_div_eight_cast mStyle; linarith
      cutP := by have := nat_div_eight_cast m; linarith
      δ0 := by norm_num
      δ1 := by norm_num
      floor := by linarith
      stol := ?_
      payCη := ?_
      payCδ := ?_
      payPη := ?_
      payPδ := ?_
      g802 := hg
      gf := hgf
      mWalk0 := by omega
      f300 := hf300
      fine := hfine
      fm := hfm
      large := by
        have : 3 ≤ g ^ 2 := by nlinarith
        nlinarith
      foot := hfoot
      scaleF := hscaleF
      mW := hmW
      style := by rw [hqf]; exact hmS
      ratio := by rw [hqf]; exact hfL
      qf := by rw [hqf, hq]
      div := by
        obtain ⟨c, hc⟩ := hLn
        exact ⟨c, by rw [hq, hc]; ring⟩
      divs := hdivs
      bank := hr₂
      chordEq := by
        rw [hq]
        calc r * (f * n) = f * (r * n) := by ring
          _ = f * (L * r₃) := by rw [hr₃]
          _ = L * f * r₃ := by ring
      qr := hqr
      space := hspace
      r₂r₁ := by omega
      r₃r₁ := hr₃r₁
      s3 := by omega
      rd₃ := hrd₃
      n210 := hn210
      nJ := hnJ
      n14 := hn14
      NW := hNW
      Nm := by omega }
  · rw [hqf]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [hqf]
    have hmax : max 2 ((L : ℕ) : ℝ) = (L : ℝ) := max_eq_right hLR2
    rw [hmax]
    have : (L : ℝ) * (1 / (1024 * (L : ℝ))) = 1 / 1024 := by field_simp
    rw [this]; norm_num
  · have h : (262144 * r₃ : ℝ) ≤ mStyle := by exact_mod_cast hpayC
    nlinarith
  · have h : (262144 * r₃ : ℝ) ≤ mStyle := by exact_mod_cast hpayC
    nlinarith
  · have h : (262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) : ℕ) ≤ m := hpayP
    have h2 : parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃) ≤
        2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃ := by omega
    have h3 : (262144 * (parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃)) : ℕ) ≤ m := by
      omega
    have h4 : (262144 : ℝ) * ((parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃) : ℕ) : ℝ)
        ≤ m := by exact_mod_cast h3
    nlinarith
  · have h : (262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) : ℕ) ≤ m := hpayP
    have h2 : parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃) ≤
        2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃ := by omega
    have h3 : (262144 * (parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃)) : ℕ) ≤ m := by
      omega
    have h4 : (262144 : ℝ) * ((parityRounds d₁ m r₂ r r₃ q + (⌊d₁*(m:ℝ)⌋₊ + r₂ + r₃) : ℕ) : ℝ)
        ≤ m := by exact_mod_cast h3
    nlinarith

end CKLOT
