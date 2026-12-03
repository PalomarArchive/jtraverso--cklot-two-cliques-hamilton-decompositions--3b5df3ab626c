/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma261Aux

/-!
# Lemma 2.6.1: construction of `J₀` and of the systems `J_s`

`lemma261_systems` carries out the construction of the proof of Lemma 2.6.1: `J₀`
(`exists_J0`), `G' = G - J₀`, the matchings `M_s` of `G'[A₀] + G'[B₀]` (`Match261`), the edges
`f_s, f'_s` (`Choice261`; in Case 2 the choice is shifted by `λ` and run with `D* = e(H') + 1`),
and the systems (`Seq261`): `J_s` is a matching exceptional system for `s < λ` and a Hamilton
exceptional system with `ℓ = 1` for `λ ≤ s < ñ`, whose `A'B'`-edges are exactly `f_s, f'_s`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G'[A₀] + G'[B₀]`. -/
def sideGraph261 (G : SimpleGraph V) (A₀ B₀ : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

omit [Fintype V] [DecidableEq V] in
theorem sideGraph261_adj (G : SimpleGraph V) (A₀ B₀ : Finset V) {u v : V} :
    (sideGraph261 G A₀ B₀).Adj u v ↔ G.Adj u v ∧ ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) :=
  Iff.rfl

theorem maxDegree_sideGraph261_le (G : SimpleGraph V) (A₀ B₀ : Finset V) {c : ℕ}
    (hc : #A₀ + #B₀ ≤ c) : (sideGraph261 G A₀ B₀).maxDegree ≤ c := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (sideGraph261 G A₀ B₀).neighborFinset v ⊆ A₀ ∪ B₀ := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    rcases hw.2 with h | h
    · exact mem_union_left _ h.2
    · exact mem_union_right _ h.2
  exact (card_le_card hsub).trans ((card_union_le _ _).trans hc)

/-- Numerical consequences of the hypotheses, with `c = ⌈ε₀ n⌉`. -/
theorem numerics261 {ε₀ : ℝ} {n ñ : ℕ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64)
    (hñ : ε₀ * n + 1 ≤ ñ) (h8 : 8 ≤ ñ) :
    ⌈ε₀ * n⌉₊ ≤ n / 64 + 1 ∧ ⌈ε₀ * n⌉₊ + 1 ≤ ñ ∧ (⌈ε₀ * n⌉₊ : ℝ) < ε₀ * n + 1 := by
  have hεn : 0 ≤ ε₀ * n := mul_nonneg hε₀ (Nat.cast_nonneg _)
  refine ⟨Nat.ceil_le.mpr ?_, ?_, Nat.ceil_lt_add_one hεn⟩
  · have hdm : ((64 * (n / 64) + n % 64 : ℕ) : ℝ) = n := by exact_mod_cast Nat.div_add_mod n 64
    have hm : ((n % 64 : ℕ) : ℝ) < 64 := by exact_mod_cast Nat.mod_lt n (by norm_num)
    have h1 : ε₀ * n ≤ (1 / 64) * n := mul_le_mul_of_nonneg_right hε₀' (Nat.cast_nonneg _)
    push_cast at hdm ⊢
    linarith
  · have : ⌈ε₀ * n⌉₊ ≤ ñ - 1 := Nat.ceil_le.mpr (by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
    omega

/-- In a framework, `A'ᶜ = B'`. -/
theorem IsFramework.compl_eq {G : SimpleGraph V} [DecidableRel G.Adj] {ε₀ : ℝ} {K : ℕ}
    {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀) : (A₀ ∪ A)ᶜ = B₀ ∪ B := by
  ext v
  simp only [mem_compl, mem_union, not_or]
  constructor
  · rintro ⟨h1, h2⟩
    rcases hF.cover v with h | h | h | h
    · exact absurd h h2
    · exact absurd h h1
    · exact .inr h
    · exact .inl h
  · rintro (h | h)
    · exact ⟨fun h' => disjoint_left.mp hF.disjoint_A₀_B₀ h' h,
        fun h' => disjoint_left.mp hF.disjoint_A_B₀ h' h⟩
    · exact ⟨fun h' => disjoint_left.mp hF.disjoint_A₀_B h' h,
        fun h' => disjoint_left.mp hF.disjoint_A_B h' h⟩

/-- The structural facts of the setting of Lemma 2.6.1 in integers (`c = ⌈ε₀ n⌉`). -/
theorem frame261 (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀)
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D)
    {ñ : ℕ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) (hn : 256 ≤ Fintype.card V)
    (hñ : ε₀ * Fintype.card V + 1 ≤ ñ) (h8 : 8 ≤ ñ) :
    #A₀ + #B₀ ≤ ⌈ε₀ * Fintype.card V⌉₊ ∧
      33 * ⌈ε₀ * Fintype.card V⌉₊ + 38 ≤ Fintype.card V ∧
      ⌈ε₀ * Fintype.card V⌉₊ + 1 ≤ ñ ∧
      D ≤ 2 * #(A₀ ∪ A) ∧ D ≤ 2 * #(B₀ ∪ B) ∧
      #(A₀ ∪ A) + #(B₀ ∪ B) = Fintype.card V ∧ 1 ≤ #A ∧
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → Fintype.card V % 4 = 0 ∧
        D = Fintype.card V / 2 - 1 ∧ #(A₀ ∪ A) = Fintype.card V / 2) := by
  set n := Fintype.card V with hn_def
  set c := ⌈ε₀ * n⌉₊ with hc_def
  obtain ⟨hc64, hcñ, -⟩ := numerics261 hε₀ hε₀' hñ h8
  have hcompl := hF.compl_eq
  have hAB' : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by rw [← hcompl]; exact disjoint_compl_right
  have hV0c : #A₀ + #B₀ ≤ c := Nat.cast_le.mp (hF.card_exceptional.trans (Nat.le_ceil _))
  have hcardAB : #(A₀ ∪ A) + #(B₀ ∪ B) = n := by rw [← hcompl]; exact card_add_card_compl _
  have hcA : #(A₀ ∪ A) = #A₀ + #A := card_union_of_disjoint (disjoint_comm.mp hF.disjoint_A_A₀)
  have hcB : #(B₀ ∪ B) = #B₀ + #B := card_union_of_disjoint (disjoint_comm.mp hF.disjoint_B_B₀)
  have hAB := hF.card_eq
  have hA1 : 1 ≤ #A := by omega
  -- `D ≤ 2 |S|` for both sides, from `Δ(G[A', B']) ≤ D/2`
  have hside : ∀ S T : Finset V, Sᶜ = T → Disjoint S T → (∀ v ∈ S, edeg (pairs G (A₀ ∪ A)
      (B₀ ∪ B)) v = neighboursIn G T v) → S.Nonempty → D ≤ 2 * #S := by
    intro S T hST hd hed ⟨v, hv⟩
    have h1 := degree_eq_add G S v
    rw [hreg v, hST] at h1
    have h2 := neighboursIn_le_card_sub_one G hv
    have h3 := hΔ v
    rw [hed v hv] at h3
    omega
  have hAne : (A₀ ∪ A).Nonempty := card_pos.mp (by omega)
  have hBne : (B₀ ∪ B).Nonempty := card_pos.mp (by omega)
  refine ⟨hV0c, by omega, hcñ,
    hside _ _ hcompl hAB' (fun v hv => edeg_pairs_left G hAB' hv) hAne,
    hside _ _ (by rw [← hcompl, compl_compl]) (disjoint_comm.mp hAB')
      (fun v hv => edeg_pairs_right G hAB' hv) hBne, hcardAB, hA1, fun hlt => ?_⟩
  have hBc : (A₀ ∪ A)ᶜ.Nonempty := by rw [hcompl]; exact hBne
  rcases le_card_pairs_compl G (fun v => (hreg v).ge) hD (A₀ ∪ A) hAne hBc with h | h
  · rw [hcompl] at h; omega
  · exact h

/-- **The construction of Lemma 2.6.1**: `J₀`, the matchings `M_s` (`mate`), the edges `f_s, f'_s`
(`f`, shifted by `λ`) and the systems `J_s`. -/
theorem lemma261_systems (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀)
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D)
    {w₁ w₂ : V} (hw : w₁ ≠ w₂)
    (hw₁ : ∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁)
    (hw₂ : ∀ v, v ≠ w₁ →
      edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂)
    (ñ : ℕ) (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) (hn : 256 ≤ Fintype.card V)
    (hsq : 4 ≤ √ε₀ * Fintype.card V) (hñ : ε₀ * Fintype.card V + 1 ≤ ñ) (h8 : 8 ≤ ñ)
    (h12 : 12 * ñ ≤ D)
    (hdeg : √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2) :
    ∃ (j₀ : V → V) (mate : ℕ → V → V) (f : ℕ → (V × V) × (V × V)) (J : ℕ → ExcSys V),
      (∀ v, j₀ (j₀ v) = v) ∧ (Even D → ∀ v, j₀ v = v) ∧
      (Odd D → ∀ v, j₀ v ≠ v ∧ G.Adj v (j₀ v)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => j₀ p.1 = p.2) =
        (if Odd D ∧ Odd #(A₀ ∪ A) then 1 else 0) ∧
      (∀ p ∈ pairs G (A₀ ∪ A) (B₀ ∪ B), j₀ p.1 = p.2 →
        p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) ∧
      (Odd D → G.Adj w₁ w₂ → ((w₁ ∈ A₀ ∪ A ∧ w₂ ∈ A₀ ∪ A) ∨ (w₁ ∈ B₀ ∪ B ∧ w₂ ∈ B₀ ∪ B)) →
        j₀ w₁ = w₂) ∧
      (∀ s < ñ - (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2,
        GoodChoice (pairs (remJ0 G j₀) (A₀ ∪ A) (B₀ ∪ B))
          (fun t => mate (t + (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2)) w₁ w₂ ñ f s) ∧
      (Odd D → ∀ s, mate s w₁ ≠ w₂) ∧
      (∀ s < ñ, IsExcCover A A₀ B B₀ (J s) ∧
        ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) ∧
      (∀ s < ñ, ∀ t < ñ, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges) ∧
      (∀ s < ñ, ∀ u v, s(u, v) ∈ (J s).edges → j₀ u ≠ v) ∧
      (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) →
        j₀ u = v ∨ ∃ s < ñ, s(u, v) ∈ (J s).edges) ∧
      (∀ s < ñ, s < (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2 → IsMES A A₀ B B₀ (J s)) ∧
      (∀ s < ñ, (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2 ≤ s →
        IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J s) ∧ (J s).ℓ = 1) ∧
      (∀ s < ñ, ∀ p ∈ pairs G (A₀ ∪ A) (B₀ ∪ B), s(p.1, p.2) ∈ (J s).edges ↔
        ((D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2 ≤ s ∧
          (p = (f (s - (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2)).1 ∨
            p = (f (s - (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2)).2))) := by
  obtain ⟨hV0c, hn33, hcñ, hDA, hDB, hcardAB, hA1, hc2⟩ :=
    frame261 G hreg hD hF hΔ hε₀ hε₀' hn hñ h8
  obtain ⟨-, -, hclt⟩ := numerics261 hε₀ hε₀' hñ h8
  set n := Fintype.card V with hn_def
  set A' := A₀ ∪ A with hA'
  set B' := B₀ ∪ B with hB'
  set P := pairs G A' B' with hP
  set lam := (D - #P) / 2 with hlam
  set c := ⌈ε₀ * n⌉₊ with hc_def
  have hcompl : A'ᶜ = B' := hF.compl_eq
  have hAB' : Disjoint A' B' := by rw [← hcompl]; exact disjoint_compl_right
  have hsides : ∀ v, v ∈ A' ∨ v ∈ B' := fun v => by
    by_cases h : v ∈ A'
    · exact .inl h
    · exact .inr (by rw [← hcompl]; exact mem_compl.mpr h)
  have hfewA : ∀ v ∈ A, neighboursIn G B' v < c := fun v hv =>
    Nat.cast_lt.mp ((hF.few_A v hv).trans_le (Nat.le_ceil _))
  have hfewB : ∀ v ∈ B, neighboursIn G A' v < c := fun v hv =>
    Nat.cast_lt.mp ((hF.few_B v hv).trans_le (Nat.le_ceil _))
  obtain ⟨j₀, hinv, hjeven, hjodd, hjcount, hjW, hjw⟩ := exists_J0 G hreg hD
    (disjoint_comm.mp hF.disjoint_A_A₀) (disjoint_comm.mp hF.disjoint_B_B₀) hcompl hF.card_eq c
    hV0c hfewA hfewB hΔ hw hn33 (by omega)
  set G' := remJ0 G j₀ with hG'
  set E := pairs G' A' B' with hE
  have hEf : E = P.filter fun p => j₀ p.1 ≠ p.2 := pairs_remJ0 G j₀ hinv A' B'
  have hEP : E ⊆ P := by rw [hEf]; exact filter_subset _ _
  have hEcard : #E + (if Odd D ∧ Odd #A' then 1 else 0) = #P := by
    rw [← hjcount, hEf, add_comm]
    convert card_filter_add_card_filter_not (s := P) (fun q : V × V => j₀ q.1 = q.2)
  have hEW : ∀ w, (w = w₁ ∨ w = w₂) → edeg E w = edeg P w := by
    intro w hw'
    rw [edeg, edeg, hEf, filter_filter]
    congr 1
    refine filter_congr fun p hp => ?_
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun hj => ?_, h⟩
      obtain ⟨a1, a2, a3, a4⟩ := hjW p hp hj
      rcases hw' with rfl | rfl
      · rcases h with h | h
        · exact a1 h
        · exact a3 h
      · rcases h with h | h
        · exact a2 h
        · exact a4 h
  have hEle : ∀ v, edeg E v ≤ edeg P v := edeg_mono hEP
  -- the matchings `M_s` of `G'[A₀] + G'[B₀]`
  obtain ⟨mate, hmi, hmadj, hmcov, hmdisj, -, hm0⟩ := exists_matching_decomposition_261
    (sideGraph261 G' A₀ B₀) ñ (by have := maxDegree_sideGraph261_le G' A₀ B₀ hV0c; omega) w₁ w₂
  have hexc : ∀ s, 0 < s → mate s w₁ ≠ w₂ := by
    intro s hs h
    have hne : mate s w₁ ≠ w₁ := by rw [h]; exact hw.symm
    have hadj := hmadj s w₁ hne
    rw [h] at hadj
    exact hmdisj s 0 w₁ (by omega) hne ((hm0 hadj).trans h.symm)
  have hmodd : Odd D → ∀ s, mate s w₁ ≠ w₂ := by
    intro hDo s h
    have hne : mate s w₁ ≠ w₁ := by rw [h]; exact hw.symm
    have hadj := hmadj s w₁ hne
    rw [h] at hadj
    obtain ⟨hG, hsd⟩ := hadj
    have hsides' : (w₁ ∈ A' ∧ w₂ ∈ A') ∨ (w₁ ∈ B' ∧ w₂ ∈ B') :=
      hsd.imp (fun h => ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩)
        (fun h => ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩)
    exact hG.2.1 (hjw hDo hG.1 hsides')
  -- an `A'B'`-edge avoiding `w₁, w₂` (Proposition 2.2.3), used if `w₁w₂ ∈ M_0`
  have hW0P : Even D → ∃ p ∈ P, ¬ Touches p w₁ ∧ ¬ Touches p w₂ := by
    intro hDe
    have hU : #({w₁, w₂} : Finset V) ≤ 3 := card_le_two.trans (by norm_num)
    have hA'c : #A'ᶜ = #B' := by rw [hcompl]
    have hSA : ∀ v ∈ A', 2 * neighboursIn G A'ᶜ v ≤ D := fun v hv => by
      rw [hcompl, ← edeg_pairs_left G hAB' hv]; exact hΔ v
    have hSB : ∀ v ∈ A'ᶜ, 2 * neighboursIn G A' v ≤ D := fun v hv => by
      rw [hcompl] at hv; rw [← edeg_pairs_right G hAB' hv]; exact hΔ v
    have hpos : 0 < #(pairs G (A' \ {w₁, w₂}) (A'ᶜ \ {w₁, w₂})) := by
      obtain ⟨k, hk⟩ := hDe
      rcases (show n ≤ 2 * D ∨ 2 * D + 1 = n by omega) with h | h
      · have := le_card_pairs_sdiff_add G hreg h A' hDA (by rw [hA'c]; exact hDB) hSA hSB _ hU
        omega
      · have := le_two_mul_card_pairs_sdiff_add G hreg h A' hDA (by rw [hA'c]; exact hDB) hSA
          hSB _ hU
        omega
    obtain ⟨p, hp⟩ := card_pos.mp hpos
    rw [mem_pairs_iff] at hp
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hp
    refine ⟨p, ?_, ?_, ?_⟩
    · rw [hP, mem_pairs_iff]
      exact ⟨hp.1.1, by rw [← hcompl]; exact hp.2.1.1, hp.2.2⟩
    · rintro (h | h)
      · exact hp.1.2.1 h
      · exact hp.2.1.2.1 h
    · rintro (h | h)
      · exact hp.1.2.2 h
      · exact hp.2.1.2.2 h
  -- the edges `f_s, f'_s` (`Choice261`)
  have hmax₁ : ∀ v, edeg E v ≤ edeg E w₁ := fun v =>
    (hEle v).trans ((hw₁ v).trans (hEW w₁ (.inl rfl)).ge)
  have hmax₂ : ∀ v, v ≠ w₁ → edeg E v ≤ edeg E w₂ := fun v hv =>
    (hEle v).trans ((hw₂ v hv).trans (hEW w₂ (.inr rfl)).ge)
  obtain ⟨f, hf⟩ : ∃ f : ℕ → (V × V) × (V × V), lam < ñ →
      ∀ s < ñ, GoodChoice E (fun t => mate (t + lam)) w₁ w₂ ñ f s := by
    by_cases hl : lam < ñ
    · obtain ⟨Ds, h1, h2, h3⟩ : ∃ Ds, 10 * ñ ≤ Ds ∧ Ds ≤ #E + 1 ∧ ∀ v, 2 * edeg E v ≤ Ds := by
        by_cases hc : D ≤ #P
        · have : (if Odd D ∧ Odd #A' then 1 else 0) ≤ 1 := by split_ifs <;> omega
          exact ⟨D, by omega, by omega,
            fun v => (Nat.mul_le_mul_left 2 (hEle v)).trans (hΔ v)⟩
        · obtain ⟨h4, hD2, hA2⟩ := hc2 (by omega)
          have hAe : ¬ Odd #A' := by rw [hA2]; rintro ⟨k, hk⟩; omega
          rw [if_neg (fun h => hAe h.2)] at hEcard
          have hΔ' := two_mul_neighboursIn_le_card_pairs G hreg h4 hD2 A' hA2
          rw [hcompl, ← hP] at hΔ'
          refine ⟨#P + 1, by omega, by omega, fun v => ?_⟩
          have hv' := hEle v
          rcases hsides v with hv | hv
          · have := hΔ'.1 v hv
            rw [← edeg_pairs_left G hAB' hv, ← hP] at this
            omega
          · have := hΔ'.2 v hv
            rw [← edeg_pairs_right G hAB' hv, ← hP] at this
            omega
      obtain ⟨f, hf⟩ := exists_good_choices (E := E) (mate := fun t => mate (t + lam))
        (fun s v => hmi _ _) hw h8 h1 h2 h3 hmax₁ hmax₂ (fun s hs => hexc _ (by omega))
        (fun h => by
          have h' : mate lam w₁ = w₂ := by simpa using h
          have hl0 : lam = 0 := by
            by_contra hne
            exact hexc lam (by omega) h'
          have hDe : Even D := by
            by_contra hDo'
            exact hmodd (Nat.not_even_iff_odd.mp hDo') lam h'
          obtain ⟨p, hp, hp1, hp2⟩ := hW0P hDe
          refine ⟨p, ?_, hp1, hp2⟩
          rw [hEf, mem_filter, hjeven hDe]
          refine ⟨hp, fun h => ?_⟩
          rw [hP, mem_pairs_iff, h] at hp
          exact G.irrefl hp.2.2)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => ((w₁, w₁), (w₁, w₁)), fun h => absurd h hl⟩
  have hgM : ∀ s < ñ - lam, GoodChoice E (fun t => mate (t + lam)) w₁ w₂ ñ f s :=
    fun s hs => hf (by omega) s (by omega)
  have hsel_mem : ∀ s < ñ - lam, ∀ b, sel (f s) b ∈ E := fun s hs b =>
    ((hgM s hs).sel_mem b).1
  -- the systems (`Seq261`)
  set fo : ℕ → Option ((V × V) × (V × V)) :=
    fun s => if s < lam then none else some (f (s - lam)) with hfo
  have hfo_ge : ∀ s, lam ≤ s → fo s = some (f (s - lam)) := fun s h => by
    simp only [hfo, if_neg (show ¬ s < lam by omega)]
  have hfo_lt : ∀ s, s < lam → fo s = none := fun s h => by
    simp only [hfo, if_pos h]
  have hfo_some : ∀ s, ∀ x, fo s = some x → lam ≤ s ∧ x = f (s - lam) := by
    intro s x h
    by_cases h1 : s < lam
    · rw [hfo_lt s h1] at h
      exact absurd h (by simp)
    · rw [hfo_ge s (by omega)] at h
      exact ⟨by omega, (Option.some.inj h).symm⟩
  have hcrossE : ∀ s, ∀ e ∈ crossPair (fo s),
      lam ≤ s ∧ ∃ b, e = s((sel (f (s - lam)) b).1, (sel (f (s - lam)) b).2) := by
    intro s e he
    rcases hfs : fo s with _ | x
    · rw [hfs] at he; simp [crossPair] at he
    · rw [hfs] at he
      obtain ⟨hls, rfl⟩ := hfo_some s x hfs
      refine ⟨hls, ?_⟩
      rcases mem_crossPair_some.mp he with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
  have hfseq : ∀ s < ñ, ∀ a b a' b', fo s = some ((a, b), (a', b')) →
      a ∈ A ∪ A₀ ∧ b ∈ B ∪ B₀ ∧ a' ∈ A ∪ A₀ ∧ b' ∈ B ∪ B₀ ∧ G'.Adj a b ∧ G'.Adj a' b' ∧
        a' ∉ ({a, b, mate s a, mate s b} : Finset V) ∧
        b' ∉ ({a, b, mate s a, mate s b} : Finset V) := by
    intro s hs a b a' b' h
    obtain ⟨hls, hx⟩ := hfo_some s _ h
    have hg := hgM (s - lam) (by omega)
    have hsl : s - lam + lam = s := by omega
    have h1 := hg.mem₁.1
    have h2 := hg.mem₂.1
    have h3 := hg.sep₁
    have h4 := hg.sep₂
    rw [← hx] at h1 h2 h3 h4
    simp only [hsl, comp] at h3 h4
    rw [hE, mem_pairs_iff] at h1 h2
    rw [union_comm A, union_comm B]
    exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2, h3, h4⟩
  have hfdisj : ∀ s < ñ, ∀ t < ñ, s ≠ t → ∀ e ∈ crossPair (fo s), e ∉ crossPair (fo t) := by
    intro s hs t ht hst e he he'
    obtain ⟨hls, b, rfl⟩ := hcrossE s e he
    obtain ⟨hlt, b', hb'⟩ := hcrossE t _ he'
    have m1 := hsel_mem (s - lam) (by omega) b
    have m2 := hsel_mem (t - lam) (by omega) b'
    rw [hE, mem_pairs_iff] at m1 m2
    have heq := pair_eq_of_sym2 hAB' m1.1 m1.2.1 m2.1 hb'
    have hm1 : ((s - lam, b) : ℕ × Bool) ∈
        (↑(range (ñ - lam) ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, coe_univ, Set.mem_univ, and_true]
      omega
    have hm2 : ((t - lam, b') : ℕ × Bool) ∈
        (↑(range (ñ - lam) ×ˢ (univ : Finset Bool)) : Set (ℕ × Bool)) := by
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range, coe_univ, Set.mem_univ, and_true]
      omega
    have hinj := sel_injOn hgM hm1 hm2 heq
    have := congrArg Prod.fst hinj
    simp only at this
    omega
  have hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * n :=
    le_trans (by exact_mod_cast card_union_le A₀ B₀) hF.card_exceptional
  have hdA : ∀ v ∈ A₀, √ε₀ * n + 2 * ñ ≤ (neighboursIn G' A v : ℝ) := by
    intro v hv
    have h1 : neighboursIn G A v ≤ neighboursIn G' A v + 1 := neighboursIn_remJ0 G j₀ hinv A v
    have h2 := degree_eq_add G A' v
    rw [hreg v, hcompl] at h2
    have h3 := neighboursIn_union_of_disjoint G (disjoint_comm.mp hF.disjoint_A_A₀) v
    rw [← hA'] at h3
    have h4 := DenseHamDecomp.neighboursIn_le_card G A₀ v
    have h5 := hΔ v
    rw [edeg_pairs_left G hAB' (mem_union_left _ hv)] at h5
    have hk : D ≤ 2 * neighboursIn G' A v + 2 * c + 2 := by omega
    have hk' : (D : ℝ) ≤ 2 * neighboursIn G' A v + 2 * c + 2 := by exact_mod_cast hk
    linarith
  have hdB : ∀ v ∈ B₀, √ε₀ * n + 2 * ñ ≤ (neighboursIn G' B v : ℝ) := by
    intro v hv
    have h1 : neighboursIn G B v ≤ neighboursIn G' B v + 1 := neighboursIn_remJ0 G j₀ hinv B v
    have h2 := degree_eq_add G B' v
    rw [hreg v, show B'ᶜ = A' by rw [← hcompl, compl_compl]] at h2
    have h3 := neighboursIn_union_of_disjoint G (disjoint_comm.mp hF.disjoint_B_B₀) v
    rw [← hB'] at h3
    have h4 := DenseHamDecomp.neighboursIn_le_card G B₀ v
    have h5 := hΔ v
    rw [edeg_pairs_right G hAB' (mem_union_left _ hv)] at h5
    have hk : D ≤ 2 * neighboursIn G' B v + 2 * c + 2 := by omega
    have hk' : (D : ℝ) ≤ 2 * neighboursIn G' B v + 2 * c + 2 := by exact_mod_cast hk
    linarith
  obtain ⟨J, hJ⟩ := exists_system_sequence G' hε₀ hε₀' hF.disjoint_A_A₀ hF.disjoint_A_B
    hF.disjoint_A_B₀ hF.disjoint_A₀_B hF.disjoint_A₀_B₀ hF.disjoint_B_B₀ hV₀ hsq ñ mate fo
    (fun s _ v => hmi s v) (fun s _ v hv => hmadj s v hv)
    (fun s _ t _ hst v hv => hmdisj s t v hst hv) hfseq hfdisj hdA hdB
  refine ⟨j₀, mate, f, J, hinv, hjeven, hjodd, hjcount, hjW, hjw, hgM, hmodd, fun s hs => ?_,
    fun s hs t ht hst => (hJ s hs).2.2.2.2.2.2.2 t ht hst, fun s hs u v he => ?_, ?_,
    fun s hs hsl => (hJ s hs).2.1 (hfo_lt s hsl),
    fun s hs hsl => (hJ s hs).2.2.1 (by rw [hfo_ge s hsl]; simp), fun s hs p hp => ?_⟩
  · refine ⟨(hJ s hs).1, fun q hq => ?_⟩
    have h := (hJ s hs).2.2.2.1 q hq
    unfold Link at h ⊢
    exact h.imp fun a b h => h.1
  · obtain ⟨x, y, hxy, hexy⟩ := exists_adj_of_mem_edges (hJ s hs).2.2.2.1 he
    exact (adj_of_sym2_eq hexy hxy).2.1
  · intro u v huv hsd
    by_cases h : j₀ u = v
    · exact .inl h
    · right
      have hG' : G'.Adj u v := (remJ0_adj G j₀).mpr ⟨huv, h, fun h' => h (by rw [← h', hinv])⟩
      obtain ⟨s, hs', hm⟩ := hmcov u v ((sideGraph261_adj G' A₀ B₀).mpr ⟨hG', hsd⟩)
      have hne : mate s u ≠ u := by rw [hm]; exact (G.ne_of_adj huv).symm
      have := (hJ s hs').2.2.2.2.2.1 u hne
      rw [hm] at this
      exact ⟨s, hs', this⟩
  · rw [hP, mem_pairs_iff] at hp
    constructor
    · intro he
      rcases (hJ s hs).2.2.2.2.1 _ he with ⟨v, hv, hev⟩ | hc | ⟨u, v, hN, hev⟩
      · exfalso
        have hsd := (hmadj s v hv).2
        exact sym2_eq_cross_false hAB' (hsd.imp
          (fun h => ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩)
          (fun h => ⟨mem_union_left _ h.1, mem_union_left _ h.2⟩)) hp.1 hp.2.1 hev.symm
      · obtain ⟨hls, b, hb⟩ := hcrossE s _ hc
        have mb := hsel_mem (s - lam) (by omega) b
        rw [hE, mem_pairs_iff] at mb
        have heq := pair_eq_of_sym2 hAB' hp.1 hp.2.1 mb.1 hb
        refine ⟨hls, ?_⟩
        cases b
        · exact .inl heq
        · exact .inr heq
      · exfalso
        have hsd := hN.sides
        rw [union_comm A, union_comm B] at hsd
        exact sym2_eq_cross_false hAB' hsd hp.1 hp.2.1 hev.symm
    · rintro ⟨hls, hpf⟩
      refine (hJ s hs).2.2.2.2.2.2.1 _ ?_
      rw [hfo_ge s hls, mem_crossPair_some]
      rcases hpf with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

end CKLOT
