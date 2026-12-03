/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSecondHalf
public import CKLOTTwoCliques.TwoCliques.P4dGrob
public import CKLOTTwoCliques.TwoCliques.P4dGrobDeg
public import CKLOTTwoCliques.TwoCliques.P4dJsys

@[expose] public section

/-!
# P4d, Steps 2–8: from Lemma 2.6.3's `G₀` to the decomposition of `G − G₀`

`p4d_first_half`: Step 2 (`exists_scheme` with `K_f = L·K_c` fine clusters on `G₁ = G − G₀`),
Step 3 (the first application of Lemmas 2.7.3–2.7.5, `exists_full_systems lemma_2_7_3_b1`, and
the systems of the piece labels, `exists_label_systems`), Step 4 (`G^rob`, `exists_grob`, and its
degree identity, `grob_side_degree`), then Steps 5–8 (`p4d_second_half`). The quantifier
structure is the one of `exists_grob` (`d₁ → ξ → d₃`) followed by the constants of the other
lemmas (`K_f`, `K'`, `p`, `ε₀`) and `N`; all numerical hypotheses are left explicit (they are
those of the lemmas used, with `ι` = the piece labels and `P = #ι`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in

/-- Degree of `G − G₀`. -/
theorem p4d_degree_sdiff_add (G G₀ : SimpleGraph V) [DecidableRel G.Adj] (hle : G₀ ≤ G) (v : V) :
    (G \ G₀).degree v + #(univ.filter (G₀.Adj v ·)) = G.degree v := by
  rw [p4d_degree_eq_card_filter, p4d_degree_eq_card_filter]
  have h1 : univ.filter ((G \ G₀).Adj v) = (univ.filter (G.Adj v)).filter (fun u => ¬ G₀.Adj v u) := by
    ext u; simp [SimpleGraph.sdiff_adj]
  have h2 : univ.filter (G₀.Adj v ·) = (univ.filter (G.Adj v)).filter (fun u => G₀.Adj v u) := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hle h, h⟩, fun h => h.2⟩
  rw [h1, h2, add_comm]
  exact card_filter_add_card_filter_not _

/-- In `G* = crossGraph (G − G₀) A B`, side vertices have degree `≤ 2 ε₀ n` (framework). -/
theorem p4d_crossGraph_degree_le {G G₀ : SimpleGraph V} [DecidableRel G.Adj] {ε₀ : ℝ} {K : ℕ}
    {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀) :
    ∀ v ∈ A ∪ B, ((crossGraph (G \ G₀) A B).degree v : ℝ) ≤ 2 * (ε₀ * Fintype.card V) := by
  have hexc := hF.card_exceptional
  push_cast at hexc
  have hA₀ : (#A₀ : ℝ) ≤ ε₀ * Fintype.card V := by
    linarith [(Nat.cast_nonneg #B₀ : (0:ℝ) ≤ _)]
  have hB₀ : (#B₀ : ℝ) ≤ ε₀ * Fintype.card V := by
    linarith [(Nat.cast_nonneg #A₀ : (0:ℝ) ≤ _)]
  intro v hv
  rw [p4d_degree_eq_card_filter]
  rcases mem_union.mp hv with hv | hv
  · have hsub : univ.filter ((crossGraph (G \ G₀) A B).Adj v) ⊆
        (B₀ ∪ B).filter (G.Adj v) ∪ A₀ := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and, crossGraph_adj, SimpleGraph.sdiff_adj] at hu
      simp only [mem_union, mem_filter]
      rcases hF.cover u with h | h | h | h
      · exact absurd (Or.inl ⟨hv, h⟩) hu.2
      · exact Or.inr h
      · exact Or.inl ⟨Or.inr h, hu.1.1⟩
      · exact Or.inl ⟨Or.inl h, hu.1.1⟩
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hF.few_A v hv
    rw [p4d_neighboursIn_eq_card_filter] at h2
    have h1' : (#(univ.filter ((crossGraph (G \ G₀) A B).Adj v)) : ℝ) ≤
        #((B₀ ∪ B).filter (G.Adj v)) + #A₀ := by exact_mod_cast h1
    linarith
  · have hsub : univ.filter ((crossGraph (G \ G₀) A B).Adj v) ⊆
        (A₀ ∪ A).filter (G.Adj v) ∪ B₀ := by
      intro u hu
      simp only [mem_filter, mem_univ, true_and, crossGraph_adj, SimpleGraph.sdiff_adj] at hu
      simp only [mem_union, mem_filter]
      rcases hF.cover u with h | h | h | h
      · exact Or.inl ⟨Or.inr h, hu.1.1⟩
      · exact Or.inl ⟨Or.inl h, hu.1.1⟩
      · exact absurd (Or.inr ⟨hv, h⟩) hu.2
      · exact Or.inr h
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := hF.few_B v hv
    rw [p4d_neighboursIn_eq_card_filter] at h2
    have h1' : (#(univ.filter ((crossGraph (G \ G₀) A B).Adj v)) : ℝ) ≤
        #((A₀ ∪ A).filter (G.Adj v)) + #B₀ := by exact_mod_cast h1
    linarith

end Helpers

set_option maxHeartbeats 16000000 in
/-- **Steps 2–8** (see the module docstring). -/
theorem p4d_first_half :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (Jn L : ℕ) (ξ : ℝ), 0 < Jn → 0 < ξ → ξ ≤ ξMax →
      ξ ≤ 1 / (1024 * (L : ℝ)) →
    ∃ d₃ : ℝ, 0 < d₃ ∧ ∀ (Kf K' : ℕ) (p ε₀ : ℝ), 0 < Kf → 2 ≤ K' → 0 < p → p ≤ 1 / 16 →
      0 < ε₀ →
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (G₀ : SimpleGraph V)
      (D q K Kc f j jP g qL m mWalk mS r₂ r₃ r R Δ H₀ eF M P L₁ rf t tc tp m₂ L₂ rs r' Lℓ T : ℕ)
      (ε₁ μ₁ ε₂ ε μ ε₂' θ ρ μ₀ : ℝ) (A A₀ B B₀ : Finset V) (w₁ w₂ : V)
      (hiP' : f * j = 7 * jP) (hj : 0 < j) (hjP : 0 < jP),
      N ≤ Fintype.card V → N ≤ m₂ → N ≤ #A → (∀ v, G.degree v = D) →
      Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
      IsFramework G ε₀ K A A₀ B B₀ →
      (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) → w₁ ≠ w₂ →
      (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
      (∀ v, v ≠ w₁ →
        edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
      -- `G₀` (Lemma 2.6.3)
      G₀ ≤ G → (∀ v, #(univ.filter (G₀.Adj v ·)) = q) →
      (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v) →
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) ≤ q →
      Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₁ ≤ (D - q) / 2 →
      (D = Fintype.card V / 2 - 1 →
        edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₂ ≤
          (D - q) / 2) →
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
        (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) v ≤
          #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2)) ∧
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) ≤ D - q) →
      -- numbers: the first scheme (Lemma 2.4.2, `K_f` fine clusters of size `mS`)
      Kf = qL / f * (f * j) → Kf ∣ K → #A = Kf * mS →
      ε₀ ≤ 1 / 2 → 0 < ε₁ → ε₀ ≤ ε₁ →
      4 * ((Kf : ℝ) + 2) * (Kf : ℝ) ^ 2 * ε₀ ≤ (ε₁ / (2 * Kf)) ^ 2 →
      μ₁ / 2 + 3 * ε₀ ≤ ε₂ / 2 → (1 - μ₁) * Fintype.card V / 2 + q ≤ D →
      -- the first application (Lemmas 2.7.3–2.7.5)
      D = q + 2 * Kf ^ 2 * L₁ → 2 ≤ Kf → 8 * (Kf : ℝ) ^ 4 * ε₀ ≤ ε₁ ^ 2 →
      10 ^ 9 * (Kf : ℝ) ^ 4 * ε₁ ≤ 1 → 10 ^ 6 * (Kf : ℝ) ^ 4 ≤ ε₀ * Fintype.card V →
      Fintype.card V ≤ 2 * D + 2 → 5 * D ≤ 3 * Fintype.card V → 10 ^ 4 * q ≤ Fintype.card V →
      √ε₀ * Fintype.card V + 100 * (ε₁ * Fintype.card V) ≤ rf →
      10 ^ 4 * Kf ^ 2 * (t + rf) ≤ Fintype.card V →
      D ≤ 2 * #(A₀ ∪ A) → D ≤ 2 * #(B₀ ∪ B) →
      -- the systems of the piece labels
      3 ≤ j → 3 ≤ jP → r₃ ≤ (j - 3) ^ 2 * tc →
      parityRounds d₁ m r₂ r r₃ qL ≤ L ^ 2 * (jP - 3) ^ 2 * tp → tc + tp ≤ t →
      -- `G^rob` (Corollary 2.9.5, `exists_grob`)
      Kc = f * j → Kc = 7 * jP →
      802 ≤ g → g ∣ f → 4*2*390*(8*g^2) ≤ f →
      (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ) → (16:ℝ) ≤ (d₁/128)^2*(f:ℝ) →
      qL = L * f → f ≤ L → L ∣ Kc → 11 ≤ j → 11 ≤ jP →
      (∃ b d' : ℕ, f*Kc = b*10 ∧ f*Kc = d'*3*g.choose 2) → 14 ∣ Kc → 210 ≤ Kc → Kc ≤ Jn →
      m = 4*2*mWalk → m = L * mS → f ≤ m → 20000 * T + 2000 ≤ mS →
      N + 70 * T + 3 ≤ mS → N ≤ mWalk → r₂ = r*(96*2*g^2*Kc) → r * Kc = L * r₃ →
      qL*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ → r*Kc*f^2 ≤ m → r₂ + r ≤ ⌊d₁*(m:ℝ)⌋₊ → r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ →
      262144 * r₃ ≤ mS → 262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) ≤ m →
      r ≤ ⌊d₃*(m:ℝ)⌋₊ →
      P = r*(f*Kc) + parityRounds d₁ m r₂ r r₃ qL * 7 →
      1 + #(A₀ ∪ B₀) + 2 * R ≤ T → 2 * (ε₀ * Fintype.card V) ≤ R → 0 < Δ →
      2 * (P * T) ≤ Δ * H₀ →
      0 ≤ ε₂ → ε₂ ≤ ξ^2/16 → ε₂ ≤ 1 / (1024 * (L : ℝ)) / 8 → ε₂ * mS ≤ eF →
      4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (j - 3) * mS →
      4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (jP - 3) * L * mS →
      2 * (P * T) < M * M →
      1/4*(m:ℝ) + Δ ≤ (1/2 - ξ/2)*m → 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m →
      2*(Δ:ℝ) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m →
      (Δ:ℝ)*(1 / (1024 * (L : ℝ))/2+(L:ℝ)) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m →
      -- numbers: the second scheme (Lemma 2.4.2, `2K' + 1` clusters of size `m₂`)
      (2 * K' + 1) ∣ K → #A = (2 * K' + 1) * m₂ → 0 < ε → ε₀ ≤ ε →
      4 * (((2 * K' + 1 : ℕ) : ℝ) + 2) * ((2 * K' + 1 : ℕ) : ℝ) ^ 2 * ε₀ ≤
        (ε / (2 * ((2 * K' + 1 : ℕ) : ℝ))) ^ 2 →
      μ / 2 + 3 * ε₀ ≤ ε₂' / 2 →
      (1 - μ) * Fintype.card V / 2 + q + 2 * P ≤ D →
      -- the second application (Lemmas 2.7.3–2.7.5)
      D = q + 2 * P + 2 * (2 * K' + 1) ^ 2 * L₂ →
      20 * (q + 2 * P) ≤ 9 * D →
      8 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * ε₀ ≤ ε ^ 2 →
      10 ^ 9 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * ε ≤ 1 →
      10 ^ 6 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 ≤ ε₀ * Fintype.card V →
      10 ^ 4 * (q + 2 * P) ≤ Fintype.card V →
      √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ rs →
      10 ^ 4 * (2 * K' + 1) ^ 2 * (0 + rs) ≤ Fintype.card V → rs ≤ L₂ →
      -- Lemma 2.6.2
      (4/5 : ℝ) * #A + 2 * (ε₀ * Fintype.card V) + q + 2 * P ≤ D + 2 * r →
      40 * ((2 * K' + 1) * ((2 * K' + 1) * rs)) ≤ #A →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #A →
      -- Lemma 2.5.4
      (1 - μ₀ - θ) * m₂ + 2 * ((2 * K' + 1) * ((2 * K' + 1) * rs)) ≤
        ((D : ℝ) + 2 * r - q - 2 * P - 3 * (ε₀ * Fintype.card V)) /
          ((2 * K' + 1 : ℕ) : ℝ) →
      ((D : ℝ) + 2 * r - q - 2 * P + ε₀ * Fintype.card V) /
          ((2 * K' + 1 : ℕ) : ℝ) ≤ (1 - μ₀ + θ) * m₂ →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ Lℓ →
      (2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) ≤ r' * (m₂ / Lℓ) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m₂ ≤ (1 / 10240) ^ 2 / 4 →
      (((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) ≤
        (1 / 10240) ^ 2 * p * m₂ / 4 →
      ((2 * Lℓ : ℕ) : ℝ) ≤ m₂ / 16 →
      θ + 2 * p + (2 * (((2 * K' + 1) * (L₂ - rs) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) + 2) / m₂ ≤
        ρ / 8 →
      ρ ≤ 1 / 8 →
      (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - rs) / K' + 2) : ℕ) : ℝ) ≤
        (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ →
      256 / p ^ 2 ≤ m₂ →
      √ε₀ * Fintype.card V / 2 ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m₂ →
      ∃ (a b : ℕ) (T : Fin a → List V) (TA TB : Fin b → List V),
        (∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ 3 ≤ (T i).length) ∧
        (∀ i, (TA i).Nodup ∧ (∀ v, v ∈ TA i ↔ v ∈ A₀ ∪ A) ∧ 3 ≤ (TA i).length ∧
          Even (TA i).length) ∧
        (∀ i, (TB i).Nodup ∧ (∀ v, v ∈ TB i ↔ v ∉ A₀ ∪ A) ∧ 3 ≤ (TB i).length ∧
          Even (TB i).length) ∧
        (∀ u v, (G.Adj u v ∧ ¬ G₀.Adj u v) ↔
          ∃ c, pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c u v) ∧
        (∀ c c' u v, c ≠ c' → pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c u v →
          ¬ pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c' u v) ∧
        (D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → b = 0) ∧
        (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → ∀ i,
          #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => CycAdj (T i) p.1 p.2) ≤ 2) := by
  obtain ⟨d₁Max, hd₁Max, hG1⟩ := exists_grob.{u}
  refine ⟨d₁Max, hd₁Max, fun d₁ hd₁ hd₁M => ?_⟩
  obtain ⟨ξMax, hξMax, hG2⟩ := hG1 d₁ hd₁ hd₁M
  refine ⟨ξMax, hξMax, fun Jn L ξ hJn hξ hξM hξL => ?_⟩
  obtain ⟨d₃, hd₃, NG, hG⟩ := hG2 Jn L ξ hJn hξ hξM hξL
  refine ⟨d₃, hd₃, fun Kf K' p ε₀ hKf hK' hp hp1 hε₀ => ?_⟩
  obtain ⟨Ns, hNs⟩ := exists_scheme.{u} Kf hKf ε₀ hε₀
  obtain ⟨Nd, hNd⟩ := grob_side_degree.{u}
  obtain ⟨N2, hN2⟩ := p4d_second_half.{u} lemma_2_7_3_b1 K' hK' p hp hp1 ε₀ hε₀
  refine ⟨max (max NG Ns) (max Nd N2), ?_⟩
  intro V _ _ G _ G₀ D q K Kc f j jP g qL m mWalk mS r₂ r₃ r R Δ H₀ eF M P L₁ rf t tc tp m₂ L₂ rs
    r' Lℓ T ε₁ μ₁ ε₂ ε μ ε₂' θ ρ μ₀ A A₀ B B₀ w₁ w₂ hiP' hj hjP hNn hNm hNA hreg hDn' hF hΔ hw hw₁
    hw₂ hG₀ hG₀q hi hii1 hii2 hiv1 hiv2 hv
    hKfdef hKfK hAmS hε₀2 hε₁ hε₀ε₁ hhier₁ hμ₁ hdeg₁
    hDL₁ hKf2 hε₀ε₁' hε₁1 hn₁ hDn hD5 hqn hrf htr hSA hSB
    hj3 hjP3 hcapC hcapP htt
    hi' hiP hg hgf hfine hfoot hscaleF hqL hfL hLn hj11 hjP11 hdivs hn14 hn210 hnJ hmW hmS hfm hTS
    hNS hNW hr₂ hr₃ hqr hspace hr₂r₁ hr₃r₁ hpayC hpayP hrd₃ hPdef hTR hRε hΔ0 hH
    hε₂0 hε₂ξ hε₂ε hε₂e hroomC hroomP hM hd hξc hεc hpc
    hdvd₂ hAm₂ hε hε₀ε hhier hμ hμn hDL hpD hε₀ε' hε1 hn hpn hr₂' htr' hrL hdens hqA hsA hlo hhi
    hLℓ hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm hlen
  set n := Fintype.card V with hn_def
  have hNG : NG ≤ max (max NG Ns) (max Nd N2) := (le_max_left _ _).trans (le_max_left _ _)
  have hNs' : Ns ≤ max (max NG Ns) (max Nd N2) := (le_max_right _ _).trans (le_max_left _ _)
  have hNd' : Nd ≤ max (max NG Ns) (max Nd N2) := (le_max_left _ _).trans (le_max_right _ _)
  have hN2' : N2 ≤ max (max NG Ns) (max Nd N2) := (le_max_right _ _).trans (le_max_right _ _)
  -- Step 2: the scheme of `G₁ = G - G₀`
  have hdegG₁ : ∀ v, (1 - μ₁) * n / 2 ≤ ((G \ G₀).degree v : ℝ) := by
    intro v
    have h := p4d_degree_sdiff_add G G₀ hG₀ v
    rw [hG₀q v, hreg v] at h
    have h' : ((G \ G₀).degree v : ℝ) + q = D := by exact_mod_cast h
    linarith
  have hF₁ : IsFramework (G \ G₀) ε₀ Kf A A₀ B B₀ := (hF.mono sdiff_le).of_dvd hKfK
  obtain ⟨Acl, Bcl, hAcl, hBcl, hKM, hSch, hES, -, -⟩ :=
    hNs (G \ G₀) A A₀ B B₀ mS μ₁ ε₁ ε₂ (hNs'.trans hNn) hε₀2 hε₁ hε₀ε₁ hhier₁ hμ₁ hdegG₁ hF₁ hAmS
  -- Step 3: the first application of Lemmas 2.7.3–2.7.5
  have hG₀reg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = q := fun v _ => by
    rw [p4d_degree_eq_card_filter]; exact hG₀q v
  obtain ⟨J, hJ⟩ := exists_full_systems lemma_2_7_3_b1 hreg hDn' hSA hSB hΔ hw hw₁ hw₂ hG₀
    hG₀reg hi hii1 hii2 (fun _ _ => hiv1) (fun _ _ => hiv2) hv hAcl hBcl hES hDL₁ hKf2 hε₀ hε₁
    hε₀ε₁' hε₁1 hn₁ hDn hD5 hqn hF.cross hrf htr
  have hg0 : 0 < 4*2*390*(8*g^2) := by positivity
  have hf0 : 0 < f := by omega
  have hqf : qL / f = L := by rw [hqL, Nat.mul_div_cancel _ hf0]
  let e : Fin (qL / f) × Fin (f * j) ≃ Fin Kf := finProdFinEquiv.trans (finCongr hKfdef.symm)
  obtain ⟨Jsys, -, hJs, hlink, hdisj, hlocC, hlocP, idx, hinj, hidx⟩ :=
    exists_label_systems (Lst := qL / f) (s := parityRounds d₁ m r₂ r r₃ qL) hJ.toFirst e hj hj3
      hiP' hjP hjP3 hcapC (by rw [hqf]; exact hcapP) htt
  subst hAcl hBcl
  -- Step 4: `G^rob`
  have hRdeg : ∀ a ∈ clusterUnion Acl ∪ clusterUnion Bcl,
      (crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)).degree a ≤ R := by
    intro a ha
    have h1 := p4d_crossGraph_degree_le (G₀ := G₀) hF a ha
    have : ((crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)).degree a : ℝ) ≤ R :=
      h1.trans hRε
    exact_mod_cast this
  obtain ⟨Grob, hGrob, hGside, hspA, hspB, h40A, h40B, hH⟩ :=
    hG (G \ G₀) (crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)) A₀ B₀ Acl Bcl e hi'
      hiP hiP' hj hjP Jsys hg hgf hfine hfoot hscaleF hqL hfL hLn hj11 hjP11 hdivs hn14 hn210 hnJ
      hmW hmS hfm hTS (by omega) (by omega) hr₂ hr₃ hqr hspace hr₂r₁ hr₃r₁ hpayC hpayP hrd₃ hPdef
      hTR hΔ0 hH hε₂0 hε₂ξ hε₂ε hε₂e hroomC hroomP hM hd hξc hεc hpc hSch (fun u v h => h.1)
      (fun a ha => hRdeg a (mem_union_left _ ha)) (fun a ha => hRdeg a (mem_union_right _ ha))
      hJs hlink hdisj hlocC hlocP
  -- the degree identity of `G^rob`
  obtain ⟨hAB, hA0, hB0, -⟩ := p4d_partition_disjoint hKM
  have hA3 : 3 ≤ #(clusterUnion Acl) := by
    rw [hAmS]
    have : mS ≤ Kf * mS := Nat.le_mul_of_pos_left _ hKf
    omega
  have hB3 : 3 ≤ #(clusterUnion Bcl) := hF.card_eq ▸ hA3
  have hside := hNd (G \ G₀) (crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)) Grob
    (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Jsys r (hNd'.trans hNA)
    (hNd'.trans (hF.card_eq ▸ hNA)) h40A h40B hA3 hB3 hAB hA0 hB0
    (fun u v h => not_or.mp h.2) hlink
    (fun c => (hJs c).elim (fun h => Or.inl h.2) (fun h => Or.inr h.no_ab)) hGside hspA hspB hH
  -- the number of labels
  have hcard : Fintype.card (PieceLabel r₃ qL f (parityRounds d₁ m r₂ r r₃ qL)) = P := by
    rw [hPdef]
    simp only [PieceLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hqf]
    have : r * (f * Kc) = r₃ * (L * f) := by
      rw [show r * (f * Kc) = f * (r * Kc) by ring, hr₃]; ring
    rw [this]
  have hcard' : Fintype.card ((Fin r₃ × (Fin (qL / f) × Fin f)) ⊕
      (Fin (parityRounds d₁ m r₂ r r₃ qL) × (Fin 1 × Fin 7))) = P := hcard
  -- Steps 5–8
  exact hN2 (ι := PieceLabel r₃ qL f (parityRounds d₁ m r₂ r r₃ qL)) G G₀ Grob D q K Kf L₁ rf t
    m₂ L₂ rs r Lℓ r' ε ε₂' μ θ ρ μ₀ (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Acl Bcl w₁ w₂ J
    Jsys idx (hN2'.trans hNn) (hN2'.trans hNm) hreg hDn' hF hdvd₂ hAm₂ hΔ hw hw₁ hw₂ hG₀ hG₀q hi
    hii1 hii2 hiv1 hiv2 hJ hDL₁ hinj hidx hGrob hGside hH
    (fun v hv => by have := hside v hv; rw [hcard'] at this; rw [hcard]; convert this) hε₀2 hε hε₀ε hhier hμ
    (by rw [hcard]; exact hμn) (by rw [hcard]; exact hDL) (by rw [hcard]; exact hpD) hε₀ε' hε1 hn
    hDn hD5 (by rw [hcard]; exact hpn) hr₂' htr' hSA hSB hrL (by rw [hcard]; exact hdens) hqA hsA
    (by rw [hcard]; exact hlo) (by rw [hcard]; exact hhi) hLℓ hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm
    hlen

end CKLOT
