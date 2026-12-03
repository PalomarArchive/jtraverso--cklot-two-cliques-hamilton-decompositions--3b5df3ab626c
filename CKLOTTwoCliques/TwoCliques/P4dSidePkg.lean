/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dRowsJ
public import CKLOTTwoCliques.TwoCliques.P4dSubtype
public import CKLOTTwoCliques.RobustDecomp.P4dSideDigraph

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: one side of Corollary 2.9.5, packaged

`exists_side_package`: for a side `S` with fine clusters `Cl x ⊆ S` (cells `(h, a)`, size
`mStyle`, every vertex of `S` with at least `(1 - μ) mStyle` neighbours in every cell) and the
fictive pairs `star c` of edge-disjoint systems (a loop-free matching in `S`, in the eligible region
of the label), there are rows (fictive pairs first, padding edges of `G₁[S]` inside the eligible
region, `exists_rows_star`) and an oriented side `DA ⊆ G₁[S]` without the padding
(`exists_side_digraph`) satisfying `RobustSideHyp d d₁ ξ ε₀'` and the row hypotheses `hfA`,
`hpA`, `hpuA` of `corollary_2_9_5_mixed_exact`.
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
  OverfullWork.DirectedRegularPairs
open scoped Classical

universe u

/-- A region `Q.biUnion Cell` of cells of `↥S` in which `v` misses few vertices. -/
theorem region_deg {V : Type*} [Fintype V] [DecidableEq V] (G₁ : SimpleGraph V)
    [DecidableRel G₁.Adj] (S : Finset V) {κ : Type*} [DecidableEq κ] (Q : Finset κ)
    (Cl : κ → Finset V) {mF : ℕ} {eF : ℕ} {μ : ℝ} (hsub : ∀ x, Cl x ⊆ S)
    (hdis : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Disjoint (Cl x) (Cl y)) (hsize : ∀ x ∈ Q, #(Cl x) = mF)
    (hmiss : ∀ x, ∀ v ∈ S, (1 - μ) * mF ≤ (neighboursIn G₁ (Cl x) v : ℝ))
    (hμe : μ * mF ≤ eF) (v : S) :
    #(Q.biUnion fun x => liftF S (Cl x)) ≤
      #((Q.biUnion fun x => liftF S (Cl x)).filter ((subG G₁ S).Adj v)) + #Q * eF := by
  refine card_region_le (mF := mF) _ Q _ (fun x hx y hy hxy => ?_) (fun x hx => ?_) v (fun x hx => ?_)
  · rw [disjoint_left]
    intro z hz hz'
    rw [mem_liftF] at hz hz'
    exact disjoint_left.mp (hdis x hx y hy hxy) hz hz'
  · rw [card_liftF (hsub x), hsize x hx]
  · rw [card_filter_liftF G₁ (hsub x) v]
    have h := hmiss x v v.2
    have h2 : (mF : ℝ) ≤ neighboursIn G₁ (Cl x) v + eF := by linarith
    exact_mod_cast h2

/-- The eligible region of a chord label (`V`-level). -/
noncomputable def regC {V : Type*} {f j q : ℕ} (Cl : Fin (q/f) × Fin (f*j) → Finset V)
    [DecidableEq V] (hj : 0 < j) {r₃ : ℕ} (b : Fin r₃ × (Fin (q/f) × Fin f)) : Finset V :=
  (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
    fun t => Cl (b.2.1, intervalPosition b.2.2 t)

/-- The eligible region of a parity label (`V`-level). -/
noncomputable def regP {V : Type*} [Fintype V] [DecidableEq V] {n f j jP q : ℕ}
    (Cl : Fin (q/f) × Fin (f*j) → Finset V) (hi : n = f*j) (hiP : n = 7*jP) (hjP : 0 < jP)
    {s : ℕ} (b : Fin s × (Fin 1 × Fin 7)) : Finset V :=
  (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
    fun t => coarseCl Cl (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t)))

set_option maxHeartbeats 4000000 in
/-- **One side of Corollary 2.9.5.** -/
theorem exists_side_package (ξ ε₀' : ℝ) (hξ : 0 < ξ) (hξε : ξ ≤ ε₀') (hε₀1 : ε₀' ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G₁ Rg : SimpleGraph V)
      [DecidableRel G₁.Adj] [DecidableRel Rg.Adj] (S : Finset V) {d d₁ μ : ℝ}
      {T n f j jP q m mStyle r₂ r₃ r Δ R H₀ eF M : ℕ}
      (Cl : Fin (q/f) × Fin (f*j) → Finset V)
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (Jsys : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → ExcSys V)
      (k : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → ℕ)
      (star : (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) → Fin (k c) → V × V),
      -- the systems and their fictive pairs
      (∀ c, (∀ i i', i ≠ i' → (star c i).1 ≠ (star c i').1 ∧ (star c i).1 ≠ (star c i').2 ∧
        (star c i).2 ≠ (star c i').1 ∧ (star c i).2 ≠ (star c i').2) ∧
        (∀ i, (star c i).1 ≠ (star c i).2)) →
      (∀ c i, (∃ p ∈ (Jsys c).paths, p.src = (star c i).1 ∨ p.tgt = (star c i).1) ∧
        ∃ p ∈ (Jsys c).paths, p.src = (star c i).2 ∨ p.tgt = (star c i).2) →
      (∀ c, ∀ p ∈ (Jsys c).paths, Link Rg.Adj p.src p.inner p.tgt) →
      (∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c') →
      (∀ a ∈ S, Rg.degree a ≤ R) →
      (∀ b i, (star (Sum.inl b) i).1 ∈ regC Cl hj b ∧ (star (Sum.inl b) i).2 ∈ regC Cl hj b) →
      (∀ b i, (star (Sum.inr b) i).1 ∈ regP Cl hi hiP hjP b ∧
        (star (Sum.inr b) i).2 ∈ regP Cl hi hiP hjP b) →
      -- the cells
      0 < q/f → 3 ≤ j → 3 ≤ jP → 0 < mStyle → 0 ≤ μ → μ ≤ ξ^2/16 → μ ≤ ε₀'/8 → N ≤ mStyle →
      (∀ x, Cl x ⊆ S) → (∀ x y, x ≠ y → Disjoint (Cl x) (Cl y)) → (∀ x, #(Cl x) = mStyle) →
      (∀ v ∈ S, ∃ x, v ∈ Cl x) →
      (∀ x, ∀ v ∈ S, (1 - μ) * mStyle ≤ (neighboursIn G₁ (Cl x) v : ℝ)) →
      #S = n*m → m = (q/f)*mStyle → T ≤ #S →
      -- the numbers
      (∀ c, k c + 2 * R ≤ T) → 0 < T → 0 < Δ →
      2 * (Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) * T) ≤ Δ * H₀ →
      μ * mStyle ≤ eF →
      4 * T + 4 * Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) + H₀ +
        ((jP - 3) * (q/f) * eF + (j - 3) * eF) + M ≤ (j - 3) * mStyle →
      4 * T + 4 * Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) + H₀ +
        ((jP - 3) * (q/f) * eF + (j - 3) * eF) + M ≤ (jP - 3) * (q/f) * mStyle →
      2 * (Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) * T) < M * M →
      d*m + Δ ≤ (1/2 - ξ/2)*m → 2*(Δ:ℝ) ≤ (ξ/2)*ξ*m → 2*(Δ:ℝ) ≤ (ε₀'/2)*ε₀'*m →
      (Δ:ℝ)*(ε₀'/2+((q/f : ℕ):ℝ)) ≤ (ε₀'/2)*ε₀'*m →
      ∃ (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → S × S)
        (DA : Digraph S),
        RobustSideHyp d d₁ ξ ε₀' (T := T) (n := n) (f := f) (j := j) (jP := jP) (q := q)
          (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) DA
          (fun i => coarseCl (fun x => liftF S (Cl x)) (finCongr hi i)) (fun x => liftF S (Cl x))
          hi hiP hj hjP rows ∧
        (∀ x y, DA.Adj x y → G₁.Adj x y) ∧ (∀ x y, ¬ (DA.Adj x y ∧ DA.Adj y x)) ∧
        (∀ c i, ∃ k, ((rows c k).1 : V) = (star c i).1 ∧ ((rows c k).2 : V) = (star c i).2) ∧
        (∀ c k, (¬ ∃ i, (star c i).1 = (rows c k).1) →
          G₁.Adj (rows c k).1 (rows c k).2 ∧
          ¬ DA.Adj (rows c k).1 (rows c k).2 ∧ ¬ DA.Adj (rows c k).2 (rows c k).1) ∧
        (∀ c k c' k', (¬ ∃ i, (star c i).1 = (rows c k).1) →
          (¬ ∃ i, (star c' i).1 = (rows c' k').1) →
          s((rows c k).1, (rows c k).2) = s((rows c' k').1, (rows c' k').2) → c = c' ∧ k = k') := by
  obtain ⟨N, hN⟩ := exists_side_digraph.{u} ξ ε₀' hξ hξε hε₀1
  refine ⟨N, ?_⟩
  intro V _ _ G₁ Rg _ _ S d d₁ μ T n f j jP q m mStyle r₂ r₃ r Δ R H₀ eF M Cl hi hiP hj hjP Jsys
    k star hsep hend hlink hdisj hRdeg hstC hstP hq hj3 hjP3 hmS hμ0 hμξ hμε hNm hsub hdis hsize
    hcov hmiss hcard hm hTle hT hT0 hΔ hH hμe hroomC hroomP hM hd hξc hεc hpc
  set C : Fin (q/f) × Fin (f*j) → Finset S := fun x => liftF S (Cl x) with hC
  set Gs := subG G₁ S with hGs
  have hcardS : Fintype.card S = #S := Fintype.card_coe S
  have hdisC : ∀ x y, x ≠ y → Disjoint (C x) (C y) := by
    intro x y hxy
    rw [disjoint_left]
    intro z hz hz'
    rw [hC, mem_liftF] at hz hz'
    exact disjoint_left.mp (hdis x y hxy) hz hz'
  have hsizeC : ∀ x, #(C x) = mStyle := fun x => by rw [hC, card_liftF (hsub x), hsize x]
  -- the cells of the eligible region of a label
  let gC : Fin (q/f) × Fin f → Fin j → Fin (q/f) × Fin (f*j) :=
    fun b t => (b.1, intervalPosition b.2 t)
  let gP : Fin 7 → Fin jP × Fin (q/f) → Fin (q/f) × Fin (f*j) :=
    fun b p => (p.2, finCongr hi (finCongr hiP.symm (intervalPosition b p.1)))
  have hgC : ∀ b, Function.Injective (gC b) := by
    intro b t t' h
    exact (intervalPosition b.2).injective (congrArg Prod.snd h)
  have hgP : ∀ b, Function.Injective (gP b) := by
    intro b p p' h
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    simp only [gP] at h1 h2
    have h3 := (intervalPosition b).injective
      ((finCongr hiP.symm).injective ((finCongr hi).injective h2))
    exact Prod.ext h3 h1
  let cells : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) →
      Finset (Fin (q/f) × Fin (f*j)) := Sum.elim
    (fun b => (windingEndpointPositions (⟨0,hj⟩ : Fin j)).image (gC b.2))
    (fun b => ((windingEndpointPositions (⟨0,hjP⟩ : Fin jP)) ×ˢ
      (univ : Finset (Fin (q/f)))).image (gP b.2.2))
  let Reg : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Finset S :=
    fun c => (cells c).biUnion C
  have hmemC : ∀ b (x : S), x ∈ Reg (Sum.inl b) ↔
      ∃ t ∈ windingEndpointPositions (⟨0,hj⟩ : Fin j),
        (x : V) ∈ Cl (b.2.1, intervalPosition b.2.2 t) := by
    intro b x
    simp only [Reg, cells, Sum.elim_inl, image_biUnion, mem_biUnion, hC, mem_liftF, gC]
  have hmemP : ∀ b (x : S), x ∈ Reg (Sum.inr b) ↔
      ∃ t ∈ windingEndpointPositions (⟨0,hjP⟩ : Fin jP), ∃ h,
        (x : V) ∈ Cl (h, finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t))) := by
    intro b x
    simp only [Reg, cells, Sum.elim_inr, image_biUnion, mem_biUnion, mem_product, mem_univ,
      and_true, hC, mem_liftF, gP, Prod.exists]
    constructor
    · rintro ⟨t, h, ht, hx⟩; exact ⟨t, ht, h, hx⟩
    · rintro ⟨t, ht, h, hx⟩; exact ⟨t, h, ht, hx⟩
  have hcells : ∀ c, #(cells c) = j - 3 ∨ #(cells c) = (jP - 3) * (q/f) := by
    intro c
    rcases c with b | b
    · left
      simp only [cells, Sum.elim_inl]
      rw [card_image_of_injective _ (hgC b.2), card_windingEndpointPositions hj3]
    · right
      simp only [cells, Sum.elim_inr]
      rw [card_image_of_injective _ (hgP b.2.2), card_product,
        card_windingEndpointPositions hjP3, card_univ, Fintype.card_fin]
  have hRegCard : ∀ c, #(Reg c) = #(cells c) * mStyle := by
    intro c
    simp only [Reg]
    rw [card_biUnion (fun x _ y _ hxy => hdisC x y hxy)]
    simp [hsizeC]
  have hdeg : ∀ c, ∀ v ∈ Reg c, #(Reg c) ≤ #((Reg c).filter (Gs.Adj v)) +
      ((jP - 3) * (q/f) * eF + (j - 3) * eF) := by
    intro c v _
    have h := region_deg G₁ S (cells c) Cl hsub (fun x _ y _ hxy => hdis x y hxy)
      (fun x _ => hsize x) hmiss hμe v
    have h2 : #(cells c) * eF ≤ (jP - 3) * (q/f) * eF + (j - 3) * eF := by
      rcases hcells c with e | e <;> rw [e]
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _
    exact h.trans (Nat.add_le_add_left h2 _)
  have hroom : ∀ c, 4 * T + 4 * Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) +
      H₀ + ((jP - 3) * (q/f) * eF + (j - 3) * eF) + M ≤ #(Reg c) := by
    intro c
    rw [hRegCard]
    rcases hcells c with e | e <;> rw [e]
    · exact hroomC
    · exact hroomP
  have hmem : ∀ c i, (star c i).1 ∈ S ∧ (star c i).2 ∈ S := by
    intro c i
    rcases c with b | b
    · obtain ⟨h1, h2⟩ := hstC b i
      unfold regC at h1 h2
      obtain ⟨t, -, ht⟩ := mem_biUnion.mp h1
      obtain ⟨t', -, ht'⟩ := mem_biUnion.mp h2
      exact ⟨hsub _ ht, hsub _ ht'⟩
    · obtain ⟨h1, h2⟩ := hstP b i
      unfold regP at h1 h2
      obtain ⟨t, -, ht⟩ := mem_biUnion.mp h1
      obtain ⟨t', -, ht'⟩ := mem_biUnion.mp h2
      obtain ⟨h, hh⟩ := mem_coarseCl.mp ht
      obtain ⟨h', hh'⟩ := mem_coarseCl.mp ht'
      exact ⟨hsub _ hh, hsub _ hh'⟩
  have hReg : ∀ c i, ∀ x : S, ((x : V) = (star c i).1 ∨ (x : V) = (star c i).2) →
      x ∈ Reg c := by
    intro c i x hx
    rcases c with b | b
    · rw [hmemC]
      obtain ⟨h1, h2⟩ := hstC b i
      unfold regC at h1 h2
      rcases hx with hx | hx
      · obtain ⟨t, ht, h⟩ := mem_biUnion.mp h1; exact ⟨t, ht, hx ▸ h⟩
      · obtain ⟨t, ht, h⟩ := mem_biUnion.mp h2; exact ⟨t, ht, hx ▸ h⟩
    · rw [hmemP]
      obtain ⟨h1, h2⟩ := hstP b i
      unfold regP at h1 h2
      rcases hx with hx | hx
      · obtain ⟨t, ht, h⟩ := mem_biUnion.mp h1
        obtain ⟨hh, h'⟩ := mem_coarseCl.mp h
        exact ⟨t, ht, hh, hx ▸ h'⟩
      · obtain ⟨t, ht, h⟩ := mem_biUnion.mp h2
        obtain ⟨hh, h'⟩ := mem_coarseCl.mp h
        exact ⟨t, ht, hh, hx ▸ h'⟩
  obtain ⟨rows, Pad, hfA, hpad, hPadAdj, hload, hRegRows, hdiff, hends, hslot, huniq⟩ :=
    exists_rows_star Jsys S k star Rg hsep hmem hend hlink hdisj Reg Gs hRdeg hT hT0 hΔ hH hdeg
      hroom hM hReg
  have heligC : ∀ b k',
      (rows (Sum.inl b) k').1 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => C (b.2.1, intervalPosition b.2.2 t)) ∧
      (rows (Sum.inl b) k').2 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => C (b.2.1, intervalPosition b.2.2 t)) := by
    intro b k'
    obtain ⟨h1, h2⟩ := hRegRows (Sum.inl b) k'
    obtain ⟨t, ht, hx⟩ := (hmemC b _).mp h1
    obtain ⟨t', ht', hx'⟩ := (hmemC b _).mp h2
    exact ⟨mem_biUnion.mpr ⟨t, ht, by rw [hC, mem_liftF]; exact hx⟩,
      mem_biUnion.mpr ⟨t', ht', by rw [hC, mem_liftF]; exact hx'⟩⟩
  have heligP : ∀ b k',
      (rows (Sum.inr b) k').1 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t)))) ∧
      (rows (Sum.inr b) k').2 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => coarseCl C (finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t)))) := by
    intro b k'
    obtain ⟨h1, h2⟩ := hRegRows (Sum.inr b) k'
    obtain ⟨t, ht, hh, hx⟩ := (hmemP b _).mp h1
    obtain ⟨t', ht', hh', hx'⟩ := (hmemP b _).mp h2
    exact ⟨mem_biUnion.mpr ⟨t, ht, mem_coarseCl.mpr ⟨hh, by rw [hC, mem_liftF]; exact hx⟩⟩,
      mem_biUnion.mpr ⟨t', ht', mem_coarseCl.mpr ⟨hh', by rw [hC, mem_liftF]; exact hx'⟩⟩⟩
  have hmissC : ∀ x y, x ≠ y → ∀ v ∈ C y,
      (1 - μ) * mStyle ≤ (neighboursIn Gs (C x) v : ℝ) := by
    intro x _ _ v _
    rw [p4d_neighboursIn_eq_card_filter, hC, hGs, card_filter_liftF G₁ (hsub x) v]
    exact hmiss x v v.2
  have hcovC : ∀ v : S, ∃ x, v ∈ C x := by
    intro v
    obtain ⟨x, hx⟩ := hcov v v.2
    exact ⟨x, by rw [hC, mem_liftF]; exact hx⟩
  obtain ⟨DA, hS, hArc, hAnti, hPadD⟩ := hN Gs C μ hi hiP hj hjP rows Pad hq hmS hμ0 hμξ hμε hNm
    hdisC hsizeC hcovC hmissC (by rw [hcardS]; exact hcard) hm (by rw [hcardS]; exact hTle)
    hslot hdiff hends heligC heligP hload hd hξc hεc hpc
  refine ⟨rows, DA, hS, fun x y h => hArc x y h, hAnti, hfA, fun c k' hk => ?_, huniq⟩
  have hP := hpad c k' hk
  exact ⟨hPadAdj _ hP, (hPadD _ hP).1, (hPadD _ hP).2⟩

end CKLOT
