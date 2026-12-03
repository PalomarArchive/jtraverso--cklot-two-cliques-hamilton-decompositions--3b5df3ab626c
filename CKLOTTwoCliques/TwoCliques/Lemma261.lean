/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma261Sys

/-!
# Lemma 2.6.1 of CKLOT: eliminating the edges inside `A₀` and `B₀`

Let `G` be `D`-regular on `n` vertices with `D ≥ n - 2⌊n/4⌋ - 1`, `(G, A, A₀, B, B₀)` an
`(ε₀, K)`-framework with `Δ(G[A', B']) ≤ D/2` (`A' = A₀ ∪ A`, `B' = B₀ ∪ B`; degrees in
`G[A', B']` are counted on the ordered pairs `pairs G A' B'` by `edeg`), `w₁`, `w₂` vertices of
largest degree in `G[A', B']`, `λ = max{0, ⌊(D - e_G(A', B'))/2⌋}` (`(D - e) / 2` in `ℕ`) and
`n̂ = 2ñ + 1` if `D` is odd, `2ñ` if `D` is even (`2ñ + D % 2`). `lemma_2_6_1` gives `J₀` (an
involution: the identity, or a perfect matching of `G` if `D` is odd) and exceptional systems
`J_s` (`s < ñ`, indexed from `0`) with properties (i)–(vi) of the memoir:

* (i), (i'): `e_{J₀}(A', B') = 1` iff `D` and `|A'|` are odd (else `0`), and `w₁w₂ ∈ J₀` if `D` is
  odd and `w₁w₂ ∈ G[A'] + G[B']`;
* the `J_s` are exceptional covers whose paths follow `G`, pairwise edge-disjoint and
  edge-disjoint from `J₀`, and `J₀, J_0, …` cover `G[A₀] + G[B₀]`;
* (ii) `J_s` is a matching exceptional system for `s < min(λ, ñ)`;
* (iii) `J_s` is a Hamilton exceptional system with `ℓ = 1` and `e_{J_s}(A', B') = 2` for
  `λ ≤ s < ñ`;
* (iv) with `H = G[A', B'] - J` (`leftover261`): `e_J(A', B') = e_{J₀}(A', B') + 2 (ñ - λ) ≤ n̂`,
  `d_J(v) = n̂` for `v ∈ V₀` and `e(H)` is even;
* (v) `d_H(w₁) ≤ (D - n̂)/2`, and `d_H(w₂) ≤ (D - n̂)/2` if `D = ⌊n/2⌋ - 1`;
* (vi) if `e_G(A', B') < D` then `e(H) ≤ D - n̂` and `Δ(H) ≤ e(H)/2`.

The inequalities in (v) and (vi) are upper bounds (the text extraction of the memoir loses the
relation symbols; the proof and the use in Lemma 2.6.3(v) fix their direction), and `λ` uses the
floor (in Case 2 of the proof `λ = (D - e(H') - 1)/2` with `D` odd and `e(H')` even).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `A'B'`-pairs of `G` not used by `J₀, J_0, …, J_{N-1}`: the graph `H` of
Lemma 2.6.1(iv). -/
def leftover261 (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (j₀ : V → V)
    (J : ℕ → ExcSys V) (N : ℕ) : Finset (V × V) :=
  (pairs G S T).filter fun p => j₀ p.1 ≠ p.2 ∧ ∀ s < N, s(p.1, p.2) ∉ (J s).edges

/-- The neighbours of `v` in `J = J₀ + J_0 + ⋯ + J_{N-1}`. -/
def sysNbrs261 (j₀ : V → V) (J : ℕ → ExcSys V) (N : ℕ) (v : V) : Finset V :=
  univ.filter fun w => (w ≠ v ∧ j₀ v = w) ∨ ∃ s < N, s(v, w) ∈ (J s).edges

/-- **Lemma 2.6.1** (CKLOT). -/
theorem lemma_2_6_1 (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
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
    ∃ (j₀ : V → V) (J : ℕ → ExcSys V),
      -- (i), (i')
      ((∀ v, j₀ (j₀ v) = v) ∧ (Even D → ∀ v, j₀ v = v) ∧
        (Odd D → ∀ v, j₀ v ≠ v ∧ G.Adj v (j₀ v)) ∧
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => j₀ p.1 = p.2) =
          (if Odd D ∧ Odd #(A₀ ∪ A) then 1 else 0) ∧
        (Odd D → G.Adj w₁ w₂ →
          ((w₁ ∈ A₀ ∪ A ∧ w₂ ∈ A₀ ∪ A) ∨ (w₁ ∈ B₀ ∪ B ∧ w₂ ∈ B₀ ∪ B)) → j₀ w₁ = w₂)) ∧
      -- the systems: edge-disjoint exceptional covers along `G`, covering `G[A₀] + G[B₀]`
      ((∀ s < ñ, IsExcCover A A₀ B B₀ (J s) ∧
          ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) ∧
        (∀ s < ñ, ∀ t < ñ, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges) ∧
        (∀ s < ñ, ∀ u v, s(u, v) ∈ (J s).edges → j₀ u ≠ v) ∧
        (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) →
          j₀ u = v ∨ ∃ s < ñ, s(u, v) ∈ (J s).edges)) ∧
      -- (ii)
      (∀ s < min ((D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2) ñ, IsMES A A₀ B B₀ (J s)) ∧
      -- (iii)
      (∀ s, (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2 ≤ s → s < ñ →
        IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J s) ∧ (J s).ℓ = 1 ∧
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => s(p.1, p.2) ∈ (J s).edges) = 2) ∧
      -- (iv)
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B) \ leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) =
          (if Odd D ∧ Odd #(A₀ ∪ A) then 1 else 0) +
            2 * (ñ - (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2) ∧
        #(pairs G (A₀ ∪ A) (B₀ ∪ B) \ leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) ≤
          2 * ñ + D % 2 ∧
        (∀ v ∈ A₀ ∪ B₀, #(sysNbrs261 j₀ J ñ v) = 2 * ñ + D % 2) ∧
        Even #(leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ)) ∧
      -- (v)
      (edeg (leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) w₁ ≤ (D - (2 * ñ + D % 2)) / 2 ∧
        (D = Fintype.card V / 2 - 1 →
          edeg (leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) w₂ ≤ (D - (2 * ñ + D % 2)) / 2)) ∧
      -- (vi)
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
        #(leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) ≤ D - (2 * ñ + D % 2) ∧
        ∀ v, 2 * edeg (leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ) v ≤
          #(leftover261 G (A₀ ∪ A) (B₀ ∪ B) j₀ J ñ)) := by
  obtain ⟨j₀, mate, f, J, hinv, hjeven, hjodd, hjcount, -, hjw, hgM, hmodd, hcov, hdisj, hj0J,
    hcover, hmes, hhes, hcross⟩ :=
    lemma261_systems G hreg hD hF hΔ hw hw₁ hw₂ ñ hε₀ hε₀' hn hsq hñ h8 h12 hdeg
  obtain ⟨-, -, -, -, -, -, -, hc2⟩ := frame261 G hreg hD hF hΔ hε₀ hε₀' hn hñ h8
  set n := Fintype.card V with hn_def
  set A' := A₀ ∪ A with hA'
  set B' := B₀ ∪ B with hB'
  set P := pairs G A' B' with hP
  set lam := (D - #P) / 2 with hlam
  set E := pairs (remJ0 G j₀) A' B' with hE
  set U := chosen f (ñ - lam) with hU
  set Hl := leftover261 G A' B' j₀ J ñ with hHl_def
  have hcompl : A'ᶜ = B' := hF.compl_eq
  have hAB' : Disjoint A' B' := by rw [← hcompl]; exact disjoint_compl_right
  have hsides : ∀ v, v ∈ A' ∨ v ∈ B' := fun v => by
    by_cases h : v ∈ A'
    · exact .inl h
    · exact .inr (by rw [← hcompl]; exact mem_compl.mpr h)
  have hEf : E = P.filter fun p => j₀ p.1 ≠ p.2 := pairs_remJ0 G j₀ hinv A' B'
  have hEP : E ⊆ P := by rw [hEf]; exact filter_subset _ _
  have hEcard : #E + (if Odd D ∧ Odd #A' then 1 else 0) = #P := by
    rw [← hjcount, hEf, add_comm]
    convert card_filter_add_card_filter_not (s := P) (fun q : V × V => j₀ q.1 = q.2)
  have hUE : U ⊆ E := chosen_subset hgM
  have hUcard : #U = 2 * (ñ - lam) := card_chosen hgM
  have hUEc := card_le_card hUE
  have hmemU : ∀ p ∈ P, (∃ s < ñ, s(p.1, p.2) ∈ (J s).edges) ↔ p ∈ U := by
    intro p hp
    constructor
    · rintro ⟨s, hs, he⟩
      obtain ⟨hls, h⟩ := (hcross s hs p hp).mp he
      exact mem_chosen.mpr ⟨s - lam, by omega, h⟩
    · intro hpU
      obtain ⟨s', hs', h⟩ := mem_chosen.mp hpU
      refine ⟨s' + lam, by omega, (hcross _ (by omega) p hp).mpr ⟨by omega, ?_⟩⟩
      rw [Nat.add_sub_cancel]
      exact h
  have hHl : Hl = E \ U := by
    ext p
    simp only [hHl_def, leftover261, mem_filter, mem_sdiff, hEf]
    constructor
    · rintro ⟨hp, hj, hall⟩
      refine ⟨⟨hp, hj⟩, fun hpU => ?_⟩
      obtain ⟨s, hs, he⟩ := (hmemU p hp).mpr hpU
      exact hall s hs he
    · rintro ⟨⟨hp, hj⟩, hpU⟩
      exact ⟨hp, hj, fun s hs he => hpU ((hmemU p hp).mp ⟨s, hs, he⟩)⟩
  have hHlcard : #Hl + #U = #E := by
    rw [hHl, card_sdiff_of_subset hUE]
    have := card_le_card hUE
    omega
  have hHlP : Hl ⊆ P := filter_subset _ _
  have hsplit : ∀ v, edeg Hl v + edeg U v = edeg E v := fun v => by
    rw [hHl]; exact edeg_sdiff_add hUE v
  have hEle : ∀ v, edeg E v ≤ edeg P v := edeg_mono hEP
  have hpar := odd_card_pairs_compl_iff G hreg A'
  rw [hcompl, ← hP] at hpar
  -- (vi)
  have hvi : #P < D → #Hl ≤ D - (2 * ñ + D % 2) ∧ ∀ v, 2 * edeg Hl v ≤ #Hl := by
    intro hlt
    obtain ⟨h4, hD2, hA2⟩ := hc2 hlt
    have hDo : D % 2 = 1 := by omega
    have hAe : ¬ Odd #A' := by rw [hA2]; rintro ⟨k, hk⟩; omega
    rw [if_neg (fun h => hAe h.2)] at hEcard
    have hEeq : E = P := eq_of_subset_of_card_le hEP (by omega)
    have hPe : ¬ Odd #P := fun h => hAe (hpar.mp h).1
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hPe
    have hΔ' := two_mul_neighboursIn_le_card_pairs G hreg h4 hD2 A' hA2
    rw [hcompl, ← hP] at hΔ'
    have hΔP : ∀ v, 2 * edeg P v ≤ #P := by
      intro v
      rcases hsides v with hv | hv
      · have := hΔ'.1 v hv
        rwa [← edeg_pairs_left G hAB' hv, ← hP] at this
      · have := hΔ'.2 v hv
        rwa [← edeg_pairs_right G hAB' hv, ← hP] at this
    have hEPv : ∀ v, edeg E v = edeg P v := fun v => by rw [hEeq]
    have hcardHl : #Hl ≤ D - (2 * ñ + D % 2) := by omega
    refine ⟨hcardHl, fun v => ?_⟩
    by_cases hl : lam < ñ
    · have hHl' : #Hl + 2 * ñ + 1 = D := by omega
      have key : ∀ w, (w = w₁ ∨ w = w₂) → 2 * edeg Hl w ≤ #Hl := by
        intro w hw'
        have h1 := hsplit w
        have h2 := hΔP w
        have h3 := hEPv w
        by_cases hbig : 2 * ñ ≤ edeg E w
        · have hU' : ñ - lam ≤ edeg U w := by
            rcases hw' with rfl | rfl
            · exact le_edeg_chosen_w₁ hgM hbig
            · exact le_edeg_chosen_w₂ hgM hbig (by simpa using hmodd ⟨D / 2, by omega⟩ lam)
          omega
        · omega
      by_cases hv1 : v = w₁
      · exact key v (.inl hv1)
      by_cases hv2 : v = w₂
      · exact key v (.inr hv2)
      have h3 := edeg_three_le E hw (Ne.symm hv1) (Ne.symm hv2)
      have h5 := hw₂ v hv1
      have h6 := hw₁ w₂
      have h7 := hsplit v
      rw [hEPv w₁, hEPv w₂, hEPv v] at h3
      rw [hEPv v] at h7
      have h8' : #E = #P := by rw [hEeq]
      omega
    · have h0 : edeg U v = 0 := by
        have := card_le_card (filter_subset (fun p => Touches p v) U)
        rw [hUcard] at this
        unfold edeg
        omega
      have h1 := hsplit v
      have h2 := hΔP v
      have h3 := hEPv v
      omega
  -- (v)
  have hv : ∀ w, (w = w₁ ∨ (w = w₂ ∧ Odd D)) → edeg Hl w ≤ (D - (2 * ñ + D % 2)) / 2 := by
    intro w hw'
    by_cases hlt : #P < D
    · obtain ⟨h1, h2⟩ := hvi hlt
      have := h2 w
      omega
    · have hl0 : lam = 0 := by omega
      have h1 := hsplit w
      have h2 := hEle w
      have h3 := hΔ w
      by_cases hbig : 2 * ñ ≤ edeg E w
      · have hU' : ñ - lam ≤ edeg U w := by
          rcases hw' with rfl | ⟨rfl, hDo⟩
          · exact le_edeg_chosen_w₁ hgM hbig
          · exact le_edeg_chosen_w₂ hgM hbig (by simpa using hmodd hDo lam)
        omega
      · omega
  refine ⟨j₀, J, ⟨hinv, hjeven, hjodd, hjcount, hjw⟩, ⟨hcov, hdisj, hj0J, hcover⟩,
    fun s hs => hmes s (lt_of_lt_of_le hs (min_le_right _ _))
      (lt_of_lt_of_le hs (min_le_left _ _)), fun s hsl hs => ?_, ⟨?_, ?_, ?_, ?_⟩,
    ⟨hv w₁ (.inl rfl), fun hD2 => hv w₂ (.inr ⟨rfl, ⟨D / 2, by omega⟩⟩)⟩, hvi⟩
  · -- (iii)
    refine ⟨(hhes s hs hsl).1, (hhes s hs hsl).2, ?_⟩
    have hg := hgM (s - lam) (by omega)
    rw [card_eq_two]
    refine ⟨(f (s - lam)).1, (f (s - lam)).2, hg.fst_ne_snd, ?_⟩
    ext p
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hp, he⟩
      exact ((hcross s hs p hp).mp he).2
    · intro h
      have hpP : p ∈ P := by
        rcases h with rfl | rfl
        · exact hEP hg.mem₁.1
        · exact hEP hg.mem₂.1
      exact ⟨hpP, (hcross s hs p hpP).mpr ⟨hsl, h⟩⟩
  · -- (iv): `e_J(A', B')`
    rw [card_sdiff_of_subset hHlP]
    have := card_le_card hUE
    have := card_le_card hHlP
    omega
  · rw [card_sdiff_of_subset hHlP]
    have := card_le_card hUE
    have := card_le_card hHlP
    have hj : (if Odd D ∧ Odd #A' then 1 else 0) ≤ D % 2 := by
      split_ifs with h
      · obtain ⟨k, hk⟩ := h.1; omega
      · omega
    omega
  · -- (iv): `d_J(v) = n̂` on `V₀`
    intro v hv0
    have hsp : sysNbrs261 j₀ J ñ v = (univ.filter fun w => w ≠ v ∧ j₀ v = w) ∪
        (range ñ).biUnion (fun s => univ.filter fun w => s(v, w) ∈ (J s).edges) := by
      ext w
      simp only [sysNbrs261, mem_filter, mem_univ, true_and, mem_union, mem_biUnion, mem_range]
    have hdj : Disjoint (univ.filter fun w => w ≠ v ∧ j₀ v = w)
        ((range ñ).biUnion (fun s => univ.filter fun w => s(v, w) ∈ (J s).edges)) := by
      rw [disjoint_left]
      intro w hw1 hw2
      simp only [mem_filter, mem_univ, true_and] at hw1
      obtain ⟨s, hs, hw2⟩ := mem_biUnion.mp hw2
      simp only [mem_filter, mem_univ, true_and] at hw2
      exact hj0J s (mem_range.mp hs) v w hw2 hw1.2
    rw [hsp, card_union_of_disjoint hdj, card_biUnion (fun s hs t ht hst => by
      rw [Function.onFun, disjoint_left]
      intro w hw1 hw2
      simp only [mem_filter, mem_univ, true_and] at hw1 hw2
      exact hdisj s (mem_range.mp hs) t (mem_range.mp ht) hst _ hw1 hw2)]
    rw [sum_congr rfl fun s hs => card_nbrs_inner (hcov s (mem_range.mp hs)).1 hv0, sum_const,
      card_range, smul_eq_mul]
    rcases Nat.even_or_odd D with hDe | hDo
    · have h0 : (univ.filter fun w => w ≠ v ∧ j₀ v = w) = ∅ := by
        rw [filter_eq_empty_iff]
        intro w _ h
        rw [hjeven hDe] at h
        exact h.1 h.2.symm
      rw [h0, card_empty]
      obtain ⟨k, hk⟩ := hDe
      omega
    · have h1 : (univ.filter fun w => w ≠ v ∧ j₀ v = w) = {j₀ v} := by
        ext w
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨-, h⟩; exact h.symm
        · rintro rfl; exact ⟨(hjodd hDo v).1, rfl⟩
      rw [h1, card_singleton]
      obtain ⟨k, hk⟩ := hDo
      omega
  · -- (iv): `e(H)` is even
    show Even #Hl
    by_cases h : Odd D ∧ Odd #A'
    · rw [if_pos h] at hEcard
      obtain ⟨k, hk⟩ := hpar.mpr ⟨h.2, h.1⟩
      exact ⟨k - (ñ - lam), by omega⟩
    · rw [if_neg h] at hEcard
      have : ¬ Odd #P := fun h' => h ⟨(hpar.mp h').2, (hpar.mp h').1⟩
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp this
      exact ⟨k - (ñ - lam), by omega⟩

end CKLOT
