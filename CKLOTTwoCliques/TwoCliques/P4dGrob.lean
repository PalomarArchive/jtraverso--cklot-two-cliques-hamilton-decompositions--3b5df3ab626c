/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dCells
public import CKLOTTwoCliques.RobustDecomp.BridgeCor295Exact
public import CKLOTTwoCliques.RobustDecomp.P4dNumHyp

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the graph `G^rob` (item 1e of `P4D_PLAN.md` §8)

`exists_grob`: Corollary 2.9.5 (`corollary_2_9_5_mixed_exact`) with the concrete constants
`d = 1/4`, `δ = 1/256`, `ε = 1/128`, `ν = 1/400`, `τ₀ = 1/80`, `γ = 1/5`, profile tolerance
`ε₀' = 1/(1024 L)` (degree form `corollary_2_9_5_mixed_exact_deg`), the numerical hypotheses `RobustNumHyp` from `robustNumHyp_concrete`, and the
two oriented sides with their rows from `exists_side_package` (`S = A` with the fictive pairs
`J*_A`, `S = B` with `J*_B`), instantiated on a scheme of `G₁` (cells `Acl (e x)`, `Bcl (e x)`,
`e : Fin (q/f) × Fin (f*j) ≃ Fin K`) and the exceptional systems of the piece labels as produced by
`exists_label_systems`.  The remaining hypotheses are numerical (the side packages' room, load and
deletion conditions, and those of `robustNumHyp_concrete`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

theorem p4d_card_clusterUnion {V : Type*} [Fintype V] [DecidableEq V] {K m : ℕ} {ε₀ : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    #(clusterUnion Acl) = K * m ∧ #(clusterUnion Bcl) = K * m := by
  constructor
  · unfold clusterUnion
    rw [card_biUnion (fun i _ i' _ hii' => hP.disj_A hii')]
    simp [hP.card_A]
  · unfold clusterUnion
    rw [card_biUnion (fun i _ i' _ hii' => hP.disj_B hii')]
    simp [hP.card_B]

theorem p4d_partition_disjoint {V : Type*} [Fintype V] [DecidableEq V] {K m : ℕ} {ε₀ : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) :
    Disjoint (clusterUnion Acl) (clusterUnion Bcl) ∧ Disjoint (clusterUnion Acl) (A₀ ∪ B₀) ∧
      Disjoint (clusterUnion Bcl) (A₀ ∪ B₀) ∧ Disjoint A₀ B₀ := by
  refine ⟨?_, ?_, ?_, hP.disj_exc⟩
  · rw [disjoint_left]
    intro v hA hB
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp hA
    obtain ⟨i', hi'⟩ := mem_clusterUnion.mp hB
    exact disjoint_left.mp (hP.disj_AB i i') hi hi'
  · rw [disjoint_left]
    intro v hA h0
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp hA
    exact disjoint_left.mp (hP.disj_A_exc i) hi h0
  · rw [disjoint_left]
    intro v hB h0
    obtain ⟨i, hi⟩ := mem_clusterUnion.mp hB
    exact disjoint_left.mp (hP.disj_B_exc i) hi h0

set_option maxHeartbeats 4000000 in
/-- **The graph `G^rob`** (Corollary 2.9.5 on the scheme of `G₁` with the systems of the piece
labels). -/
theorem exists_grob :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (Jn L : ℕ) (ξ : ℝ), 0 < Jn → 0 < ξ → ξ ≤ ξMax →
      ξ ≤ 1 / (1024 * (L : ℝ)) →
    ∃ d₃ : ℝ, 0 < d₃ ∧ ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G₁ Rg : SimpleGraph V) [DecidableRel G₁.Adj] [DecidableRel Rg.Adj]
      {K T n f j jP g q m mWalk mStyle r₂ r₃ r R Δ H₀ eF M P : ℕ} {ε₀ ε₂ : ℝ}
      (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) (e : Fin (q/f) × Fin (f*j) ≃ Fin K)
      (hi : n = f*j) (hiP : n = 7*jP) (hiP' : f*j = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (Jsys : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → ExcSys V),
      -- the numbers of Corollary 2.9.5 (`robustNumHyp_concrete`)
      802 ≤ g → g ∣ f → 4*2*390*(8*g^2) ≤ f →
      (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ) → (16:ℝ) ≤ (d₁/128)^2*(f:ℝ) →
      q = L * f → f ≤ L → L ∣ n → 11 ≤ j → 11 ≤ jP →
      (∃ b d' : ℕ, f*n = b*10 ∧ f*n = d'*3*g.choose 2) → 14 ∣ n → 210 ≤ n → n ≤ Jn →
      m = 4*2*mWalk → m = L * mStyle → f ≤ m → 20000 * T + 2000 ≤ mStyle →
      N + 70 * T + 3 ≤ mStyle → N ≤ mWalk → r₂ = r*(96*2*g^2*n) → r * n = L * r₃ →
      q*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ → r*n*f^2 ≤ m → r₂ + r ≤ ⌊d₁*(m:ℝ)⌋₊ → r₃ ≤ ⌊d₁*(m:ℝ)⌋₊ →
      262144 * r₃ ≤ mStyle → 262144 * (2 * ⌊d₁*(m:ℝ)⌋₊ + 2 * r₂ + r + r₃) ≤ m →
      r ≤ ⌊d₃*(m:ℝ)⌋₊ →
      -- the numbers of the two side packages (`P` = number of piece labels)
      P = r*(f*n) + parityRounds d₁ m r₂ r r₃ q * 7 →
      1 + #(A₀ ∪ B₀) + 2 * R ≤ T → 0 < Δ → 2 * (P * T) ≤ Δ * H₀ →
      0 ≤ ε₂ → ε₂ ≤ ξ^2/16 → ε₂ ≤ 1 / (1024 * (L : ℝ)) / 8 → ε₂ * mStyle ≤ eF →
      4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (j - 3) * mStyle →
      4 * T + 4 * P + H₀ + ((jP - 3) * L * eF + (j - 3) * eF) + M ≤ (jP - 3) * L * mStyle →
      2 * (P * T) < M * M →
      1/4*(m:ℝ) + Δ ≤ (1/2 - ξ/2)*m → 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m →
      2*(Δ:ℝ) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m →
      (Δ:ℝ)*(1 / (1024 * (L : ℝ))/2+(L:ℝ)) ≤ (1 / (1024 * (L : ℝ))/2)*(1 / (1024 * (L : ℝ)))*m →
      -- the scheme of `G₁` and the systems of the piece labels
      IsScheme (sideGraph G₁ (clusterUnion Acl) (clusterUnion Bcl)) K mStyle ε₀ ε₂ A₀ B₀ Acl Bcl →
      (∀ u v, Rg.Adj u v → G₁.Adj u v) →
      (∀ a ∈ clusterUnion Acl, Rg.degree a ≤ R) → (∀ a ∈ clusterUnion Bcl, Rg.degree a ≤ R) →
      (∀ c, (IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (Jsys c) ∧ (Jsys c).ℓ = 1) ∨
        IsMES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (Jsys c)) →
      (∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt) →
      (∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c') →
      (∀ b, ∃ t₁ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
          (Jsys (Sum.inl b)).IsLocalized A₀ B₀ (Acl (e (b.2.1, intervalPosition b.2.2 t₁)))
            (Bcl (e (b.2.1, intervalPosition b.2.2 t₂)))) →
      (∀ b, ∃ h₁ h₂ : Fin (q/f), ∃ t₁ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
        ∃ t₂ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
          (Jsys (Sum.inr b)).IsLocalized A₀ B₀
            (Acl (e (h₁, finCongr hiP'.symm (intervalPosition b.2.2 t₁))))
            (Bcl (e (h₂, finCongr hiP'.symm (intervalPosition b.2.2 t₂))))) →
      ∃ Grob : SimpleGraph V, Grob ≤ G₁ ∧
        (∀ u v, Grob.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∨
          (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl)) ∧
        -- `G^rob` is sparse (Corollary 2.9.5 (i), (ii)(a)), and room for the witnesses
        (∀ v ∈ clusterUnion Acl,
          5 * (#((univ : Finset V).filter (Grob.Adj v)) + 1) ≤ #(clusterUnion Acl)) ∧
        (∀ v ∈ clusterUnion Bcl,
          5 * (#((univ : Finset V).filter (Grob.Adj v)) + 1) ≤ #(clusterUnion Bcl)) ∧
        40 * r ≤ #(clusterUnion Acl) ∧ 40 * r ≤ #(clusterUnion Bcl) ∧
        ∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∨
            (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl)) →
          (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
          (∀ v ∈ clusterUnion Acl ∪ clusterUnion Bcl, #((univ : Finset V).filter (H.Adj v)) = 2*r) →
          ∃ (Tc TA TB : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → List V)
            (E : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → V → V → Prop),
            (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧
              (∀ v, v ∈ Tc c ↔ v ∈ clusterUnion Acl ∪ clusterUnion Bcl ∪ (A₀ ∪ B₀)) ∧
              CycChain (E c) (Tc c)) ∧
            (∀ c, (Jsys c).ℓ = 0 →
              (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ clusterUnion Acl ∪ A₀) ∧ CycChain (E c) (TA c) ∧
              (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ clusterUnion Bcl ∪ B₀) ∧
              CycChain (E c) (TB c)) ∧
            (∀ c u v, E c u v → E c v u) ∧
            (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
            (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨
              (G₁.Adj u v ∧ s(u,v) ∈ (Jsys c).edges)) ∧
            (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
            (∀ c u v, G₁.Adj u v → s(u,v) ∈ (Jsys c).edges → E c u v) ∧
            (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
            (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v) := by
  obtain ⟨d₁Max, hd₁Max, hC1⟩ := corollary_2_9_5_mixed_exact_deg.{u} (1/4) (by norm_num) (by norm_num)
  refine ⟨min d₁Max (1/8), lt_min hd₁Max (by norm_num), ?_⟩
  intro d₁ hd₁ hd₁M
  have hd₁8 : d₁ ≤ 1/8 := hd₁M.trans (min_le_right _ _)
  obtain ⟨ξMax, hξMax, hC2⟩ := hC1 d₁ hd₁ (hd₁M.trans (min_le_left _ _)) (by linarith)
  refine ⟨ξMax, hξMax, ?_⟩
  intro Jn L ξ hJn hξ hξM hξL
  have hLpos : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hξL; linarith
    · exact h
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
  have hε₀'1 : 1 / (1024 * (L : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  obtain ⟨d₃, hd₃, hC3⟩ := hC2 Jn ξ hJn hξ hξM
  obtain ⟨Nc, hC4⟩ := hC3 (1/256) (1/128) (1/400) (1/80) (1/5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨Np, hPk⟩ := exists_side_package.{u} ξ (1 / (1024 * (L : ℝ))) hξ hξL hε₀'1
  refine ⟨d₃, hd₃, max Nc Np, ?_⟩
  intro V _ _ G₁ Rg _ _ K T n f j jP g q m mWalk mStyle r₂ r₃ r R Δ H₀ eF M P ε₀ ε₂ A₀ B₀ Acl Bcl
    e hi hiP hiP' hj hjP Jsys hg hgf hfine hfoot hscaleF hq hfL hLn hj11 hjP11 hdivs hn14 hn210
    hnJ hmW hmS hfm hTS hNS hNW hr₂ hr₃ hqr hspace hr₂r₁ hr₃r₁ hpayC hpayP hrd₃ hPdef hTR hΔ hH
    hε₂0 hε₂ξ hε₂ε hε₂e hroomC hroomP hM hd hξc hεc hpc hS hRgG hRA hRB hJ hlink hdisj hlocC
    hlocP
  have hNc := le_max_left Nc Np
  have hNp := le_max_right Nc Np
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hfine
  have hqf : q / f = L := by rw [hq, Nat.mul_div_cancel _ hf0]
  -- the numerical hypotheses of the corollary
  have hN := robustNumHyp_concrete (d₁ := d₁) (d₃ := d₃) (ξ := ξ) (Jn := Jn) (N := Nc)
    hξL hg hgf hfine hfoot hscaleF hq hfL hLn hi hiP hj11 hjP11 hdivs hn14 hn210 hnJ hmW hmS hfm
    hTS (by omega) (by omega) hr₂ hr₃ hqr hspace hr₂r₁ hr₃r₁ hpayC hpayP hrd₃
  -- the number of labels
  have hce : r * (f * n) = r₃ * (L * f) := by
    rw [show r * (f * n) = f * (r * n) by ring, hr₃]; ring
  have hcard : Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) = P := by
    rw [hPdef]
    simp only [PieceLabel, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hqf, hce]
  -- the partition
  have hP := hS.partition
  obtain ⟨hsubA, hdisA, hsizeA, hcovA, hsubB, hdisB, hsizeB, hcovB⟩ := cells_of_partition hP e
  obtain ⟨hmissA, hmissB⟩ := cells_miss hS
  obtain ⟨hAB, hA0, hB0, h0⟩ := p4d_partition_disjoint hP
  have hcover : ∀ c, IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (Jsys c) :=
    fun c => (hJ c).elim (fun h => h.1) (fun h => h.toIsExcCover)
  have hℓ : ∀ c, (Jsys c).ℓ ≤ 1 := fun c =>
    (hJ c).elim (fun h => h.2.le) (fun h => by rw [h.no_ab]; omega)
  have hK : (q/f) * (f*j) = K := by
    have := Fintype.card_congr e
    simpa using this
  have hmS' : mStyle ≤ m := by rw [hmS]; exact Nat.le_mul_of_pos_left _ hLpos
  have hcardA : #(clusterUnion Acl) = n * m := by
    rw [(p4d_card_clusterUnion hP).1, ← hK, hqf, ← hi, hmS]; ring
  have hcardB : #(clusterUnion Bcl) = n * m := by
    rw [(p4d_card_clusterUnion hP).2, ← hK, hqf, ← hi, hmS]; ring
  have hTm : T ≤ n * m :=
    calc T ≤ mStyle := by omega
      _ ≤ m := hmS'
      _ ≤ n * m := Nat.le_mul_of_pos_left _ (by omega)
  have hqf0 : 0 < q / f := by rw [hqf]; exact hLpos
  have hm : m = (q/f) * mStyle := by rw [hqf]; exact hmS
  have hT0 : 0 < T := by omega
  -- side `A`
  obtain ⟨rowsA, DA, hSA, hDAG, hDAanti, hfA, hpA, hpuA⟩ :=
    hPk G₁ Rg (clusterUnion Acl) (d := 1/4) (d₁ := d₁) (μ := ε₂) (T := T) (n := n) (f := f)
      (j := j) (jP := jP) (q := q) (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r)
      (Δ := Δ) (R := R) (H₀ := H₀) (eF := eF) (M := M)
      (fun x => Acl (e x)) hi hiP hj hjP Jsys (fun c => (Jsys c).ℓ + (Jsys c).na)
      (fun c => (Jsys c).starA)
      (fun c => ExcSys.starA_sep_ell (Jsys c) (hcover c).nodup)
      (fun c i => starA_endpoint (Jsys c) i) hlink hdisj hRA
      (fun b i => starA_regC hP e hj (hcover _) b (hlocC b) i)
      (fun b i => starA_regP hP e hi hiP hiP' hjP (hcover _) b (hlocP b) i)
      hqf0 (by omega) (by omega) (by omega) hε₂0 hε₂ξ hε₂ε (by omega) hsubA hdisA hsizeA hcovA
      (fun x v hv => hmissA (e x) v hv) hcardA hm (by rw [hcardA]; exact hTm)
      (fun c => by have := (hcover c).na_le; have := hℓ c; omega) hT0 hΔ
      (by rw [hcard]; exact hH) hε₂e (by rw [hcard, hqf]; exact hroomC)
      (by rw [hcard, hqf]; exact hroomP) (by rw [hcard]; exact hM) hd hξc hεc (by rw [hqf]; exact hpc)
  -- side `B`
  obtain ⟨rowsB, DB, hSB, hDBG, hDBanti, hfB, hpB, hpuB⟩ :=
    hPk G₁ Rg (clusterUnion Bcl) (d := 1/4) (d₁ := d₁) (μ := ε₂) (T := T) (n := n) (f := f)
      (j := j) (jP := jP) (q := q) (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r)
      (Δ := Δ) (R := R) (H₀ := H₀) (eF := eF) (M := M)
      (fun x => Bcl (e x)) hi hiP hj hjP Jsys (fun c => (Jsys c).ℓ + (Jsys c).nb)
      (fun c => (Jsys c).starB)
      (fun c => ExcSys.starB_sep_ell (Jsys c) (hcover c).nodup)
      (fun c i => starB_endpoint (Jsys c) i) hlink hdisj hRB
      (fun b i => starB_regC hP e hj (hcover _) b (hlocC b) i)
      (fun b i => starB_regP hP e hi hiP hiP' hjP (hcover _) b (hlocP b) i)
      hqf0 (by omega) (by omega) (by omega) hε₂0 hε₂ξ hε₂ε (by omega) hsubB hdisB hsizeB hcovB
      (fun x v hv => hmissB (e x) v hv) hcardB hm (by rw [hcardB]; exact hTm)
      (fun c => by have := (hcover c).nb_le; have := hℓ c; omega) hT0 hΔ
      (by rw [hcard]; exact hH) hε₂e (by rw [hcard, hqf]; exact hroomC)
      (by rw [hcard, hqf]; exact hroomP) (by rw [hcard]; exact hM) hd hξc hεc (by rw [hqf]; exact hpc)
  -- Corollary 2.9.5
  obtain ⟨Grob, hG1, hG2, hG3, hG4⟩ := hC4 G₁ (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ Jsys DA DB _ _ _ _
    (fun _ : Fin f => completeDigraph j) (fun _ : Fin 7 => completeDigraph jP) hi hiP hj hjP
    (mStyle / 8) (m / 8) (2 * T) (64 * T + 1) (1 / (1024 * (L : ℝ))) (1/1024) (1/8) rowsA rowsB
    hN hSA hSB hAB hA0 hB0 h0 hJ
    (fun c p hp => Link.mono (fun a b h => hRgG a b h) (hlink c p hp)) hdisj
    hDAG hDAanti hDBG hDBanti hfA hfB hpA hpB hpuA hpuB
  have hs : parityRounds d₁ m r₂ r r₃ q ≤ ⌊d₁*(m:ℝ)⌋₊ + r₂ + r := by
    unfold parityRounds; omega
  have hqr' : r * (f * n) ≤ ⌊d₁*(m:ℝ)⌋₊ := by
    rw [hce, show r₃ * (L * f) = q * r₃ by rw [hq]; ring]; exact hqr
  have hnm : m ≤ n * m := Nat.le_mul_of_pos_left _ (by omega)
  have hsp : ∀ v, 5 * (#((univ : Finset V).filter (Grob.Adj v)) + 1) ≤ n * m := by
    intro v
    have h3 := hG3 v
    rw [hcard] at h3
    omega
  refine ⟨Grob, hG1, hG2, fun v _ => by rw [hcardA]; exact hsp v,
    fun v _ => by rw [hcardB]; exact hsp v, by rw [hcardA]; omega, by rw [hcardB]; omega, hG4⟩

end CKLOT
