/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Combine
public import CKLOTTwoCliques.TwoCliques.Lemma263Final
public import CKLOTTwoCliques.TwoCliques.Framework

@[expose] public section

/-!
# Theorem 1.3.3 from Steps 2–8

`theorem133_of_steps`: Theorem 1.3.3 (`Theorem133`) holds as soon as Steps 2–8 of the memoir's
proof (§2.10) are available in the form `Steps2to8 ε₀ K` for some `0 < ε₀ ≤ 10⁻¹⁴` and `K > 0`.
This file does Step 1 (the framework of Proposition 2.2.5, the vertices `w₁, w₂`, Lemma 2.6.3)
and the end of Step 8 (the union of all pieces, `hamMatchDecomp_combine`, and the count of
Hamilton cycles via the minimum cut, `HamMatchDecomp.minCut_count`).

`Steps2to8 ε₀ K`: for every `D`-regular `G` (`n ≥ N`, `D ≥ n - 2⌊n/4⌋ - 1`) with an
`(ε₀, K)`-framework `A, A₀, B, B₀`, `Δ(G[A', B']) ≤ D/2` and `w₁, w₂` of largest degree in
`G[A', B']`, there is a parameter `ñ` of Lemma 2.6.3 such that for every graph `G₀` with the
properties (i), (ii), (iv), (v) of Lemma 2.6.3 (`n̂ = 2ñ + D%2`-regular, …) the rest `G - G₀`
decomposes into Hamilton cycles `T i` and pairs of even cycles `TA i` on `A'`, `TB i` on `B'`
(from matching exceptional systems), with no pairs if `e(A', B') ≥ D`, and with every Hamilton
cycle crossing `(A', B')` at most twice if `e(A', B') < D`. This is what Steps 2–8 produce
(`P4D_PLAN.md`): `G^rob` from Lemmas 2.7.3/2.7.4/2.7.5 and Corollary 2.9.5, the second
application of Lemmas 2.7.3–2.7.5, Lemma 2.6.2, Lemma 2.5.4 and the decomposition of the leftover
by Corollary 2.9.5.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

/-- **Steps 2–8 of the proof of Theorem 1.3.3** (see the module docstring). -/
def Steps2to8 (ε₀ : ℝ) (K : ℕ) : Prop :=
  ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (A A₀ B B₀ : Finset V) (w₁ w₂ : V),
    N ≤ Fintype.card V → (∀ v, G.degree v = D) →
    Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
    IsFramework G ε₀ K A A₀ B B₀ →
    (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) → w₁ ≠ w₂ →
    (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
    (∀ v, v ≠ w₁ →
      edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
    ∃ ñ : ℕ, ε₀ * Fintype.card V + 1 ≤ ñ ∧ 8 ≤ ñ ∧ 12 * ñ ≤ D ∧
      √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2 ∧
      100 * ñ ≤ Fintype.card V ∧
      ∀ G₀ : SimpleGraph V, G₀ ≤ G → (∀ v, #(univ.filter (G₀.Adj v ·)) = 2 * ñ + D % 2) →
      -- (i)
      (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v) →
      -- (ii)
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) ≤ 2 * ñ + D % 2 →
      Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) →
      -- (iv)
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₁ ≤
        (D - (2 * ñ + D % 2)) / 2 →
      (D = Fintype.card V / 2 - 1 →
        edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₂ ≤
          (D - (2 * ñ + D % 2)) / 2) →
      -- (v)
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
        (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) v ≤
          #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2)) ∧
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) ≤
          D - (2 * ñ + D % 2)) →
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
          #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => CycAdj (T i) p.1 p.2) ≤ 2)

/-- In a framework, `A' = A₀ ∪ A` and `B' = B₀ ∪ B` are complementary. -/
theorem IsFramework.compl_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) : (A₀ ∪ A)ᶜ = B₀ ∪ B := by
  ext v
  simp only [mem_compl, mem_union]
  constructor
  · intro h
    rcases hF.cover v with h' | h' | h' | h'
    · exact absurd (Or.inr h') h
    · exact absurd (Or.inl h') h
    · exact Or.inr h'
    · exact Or.inl h'
  · rintro (h | h) (h' | h')
    · exact disjoint_left.mp hF.disjoint_A₀_B₀ h' h
    · exact disjoint_left.mp hF.disjoint_A_B₀ h' h
    · exact disjoint_left.mp hF.disjoint_A₀_B h' h
    · exact disjoint_left.mp hF.disjoint_A_B h' h

/-- `Δ(G[A', B']) ≤ D/2` from the side conditions of Proposition 2.2.5. -/
theorem two_edeg_le_of_framework {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ε₀ : ℝ} {K D : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) (hreg : ∀ v, G.degree v = D)
    (hsA : ∀ v ∈ A₀ ∪ A, neighboursIn G (B₀ ∪ B) v ≤ neighboursIn G (A₀ ∪ A) v)
    (hsB : ∀ v ∈ B₀ ∪ B, neighboursIn G (A₀ ∪ A) v ≤ neighboursIn G (B₀ ∪ B) v) (v : V) :
    2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D := by
  have hc := hF.compl_side
  have hdisj : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by
    rw [← hc]; exact disjoint_compl_right
  have hdeg := degree_eq_add G (A₀ ∪ A) v
  rw [hc, hreg v] at hdeg
  by_cases hv : v ∈ A₀ ∪ A
  · rw [edeg_pairs_left G hdisj hv]
    have := hsA v hv
    omega
  · have hv' : v ∈ B₀ ∪ B := by rw [← hc]; exact mem_compl.mpr hv
    rw [edeg_pairs_right G hdisj hv']
    have := hsB v hv'
    omega

/-- **Theorem 1.3.3 from Steps 2–8.** -/
theorem theorem133_of_steps
    (hS : ∃ ε₀ : ℝ, ∃ K : ℕ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10 ^ 14 ∧ 0 < K ∧ Steps2to8.{u} ε₀ K) :
    Theorem133.{u} := by
  obtain ⟨ε₀, K, hε₀, hε₀s, hK, N, hN⟩ := hS
  have hε₀1 : ε₀ ≤ 1 := hε₀s.trans (by norm_num)
  obtain ⟨εex, hεex, Nfw, hfw⟩ := exists_framework.{u} ε₀ hε₀ hε₀1 K hK
  obtain ⟨N263, h263⟩ := lemma_2_6_3.{u}
  refine ⟨εex, hεex, max N (max Nfw (max N263 (⌈4 / ε₀⌉₊ + 10 ^ 14))), ?_⟩
  intro V _ _ G _ D F hn hreg hD hclose hF
  set n := Fintype.card V with hn_def
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnfw : Nfw ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn263 : N263 ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hnbig : ⌈4 / ε₀⌉₊ + 10 ^ 14 ≤ n :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn14 : (10 : ℝ) ^ 14 ≤ n := by
    have : 10 ^ 14 ≤ n := by omega
    exact_mod_cast this
  have hn4 : 4 / ε₀ ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (4 / ε₀)
    have h2 : ((⌈4 / ε₀⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈4 / ε₀⌉₊ ≤ n)
    linarith
  have hn3 : 3 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by positivity
  haveI : Nonempty V := by rw [← Fintype.card_pos_iff]; omega
  -- Step 1: the framework
  obtain ⟨A, A₀, B, B₀, hfr, hsA, hsB⟩ := hfw G hnfw (fun v => by rw [hreg v]; exact hD) hclose
  have hΔ := two_edeg_le_of_framework hfr hreg hsA hsB
  obtain ⟨w₁, w₂, hw, hw₁, hw₂⟩ := exists_two_max (edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)))
    (by omega : 2 ≤ Fintype.card V)
  obtain ⟨ñ, hñ1, hñ8, hñD, hñD2, hñn, hrest⟩ :=
    hN G D A A₀ B B₀ w₁ w₂ hnN hreg hD hfr hΔ hw hw₁ hw₂
  -- Lemma 2.6.3
  have hsq : 4 ≤ √ε₀ * n := by
    have h1 : ε₀ ≤ √ε₀ := by
      rw [Real.le_sqrt hε₀.le hε₀.le]; nlinarith
    have h2 : 4 ≤ ε₀ * n := by
      rw [div_le_iff₀ hε₀] at hn4; linarith
    nlinarith
  have hsmall : ε₀ * n + 1 ≤ (1 / 1000 : ℝ) ^ 4 * (n / 4) := by
    have h1 : ε₀ * n ≤ 1 / 10 ^ 14 * n := mul_le_mul_of_nonneg_right hε₀s hnR.le
    norm_num at h1 ⊢
    nlinarith
  obtain ⟨G₀, h, m, T, E, M, hG₀, hreg₀, hi, hii1, hii2, hh, hm, hT, hEs, hM, hG₀adj, hEdisj,
    hMdisj, hEM, hcase1, hiv1, hiv2, hv⟩ :=
    h263 G ñ hn263 hreg hD hfr hΔ hw hw₁ hw₂ hε₀.le (by linarith) (by omega) hsq hñ1 hñ8 hñD
      hñD2 hñn hsmall
  -- Steps 2–8
  obtain ⟨a, b, T', TA, TB, hT', hTA, hTB, hiff, hdisj, hb0, hcross⟩ :=
    hrest G₀ hG₀ hreg₀ hi hii1 hii2 hiv1 hiv2 hv
  -- Step 8: the union of all pieces
  have hdec := hamMatchDecomp_combine G G₀ (A₀ ∪ A) T E M hn3 hG₀ hT hEs hM hG₀adj hEdisj
    hMdisj hEM T' TA TB hT' hTA hTB hiff hdisj
  -- the count
  have hc := hfr.compl_side
  set Ecross := pairs G (A₀ ∪ A) (B₀ ∪ B) with hEcross
  have hcase : h + a = D / 2 ∨ ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧
      #(pairs G S Sᶜ) ≤ 2 * (h + a) := by
    by_cases hDe : D ≤ #Ecross
    · left
      obtain ⟨hh', hm'⟩ := hcase1 hDe
      have hb := hb0 hDe
      obtain ⟨v⟩ := ‹Nonempty V›
      have hdeg := hdec.degree_eq v
      rw [hreg v] at hdeg
      subst hb
      omega
    · right
      push Not at hDe
      -- both sides are nonempty
      have hAne : (A₀ ∪ A).Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hA0 : A₀ = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro x hx
          rw [eq_empty_iff_forall_notMem] at h0; exact h0 x (mem_union_left _ hx)
        have hA : A = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro x hx
          rw [eq_empty_iff_forall_notMem] at h0; exact h0 x (mem_union_right _ hx)
        have hB : B = ∅ := by
          rw [← card_eq_zero, ← hfr.card_eq, hA, card_empty]
        have hB0 : B₀ = ∅ := by
          rw [← card_eq_zero]; have := hfr.card_exceptional_le; rw [hA0, card_empty] at this
          omega
        obtain ⟨v⟩ := ‹Nonempty V›
        rcases hfr.cover v with h1 | h1 | h1 | h1
        · rw [hA] at h1; simp at h1
        · rw [hA0] at h1; simp at h1
        · rw [hB] at h1; simp at h1
        · rw [hB0] at h1; simp at h1
      have hBne : (A₀ ∪ A)ᶜ.Nonempty := by
        rw [hc]
        by_contra h0
        rw [not_nonempty_iff_eq_empty] at h0
        have hB0 : B₀ = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro x hx
          rw [eq_empty_iff_forall_notMem] at h0; exact h0 x (mem_union_left _ hx)
        have hB : B = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro x hx
          rw [eq_empty_iff_forall_notMem] at h0; exact h0 x (mem_union_right _ hx)
        have hA : A = ∅ := by
          rw [← card_eq_zero, hfr.card_eq, hB, card_empty]
        have hA0 : A₀ = univ := by
          rw [eq_univ_iff_forall]; intro v
          rcases hfr.cover v with h1 | h1 | h1 | h1
          · rw [hA] at h1; simp at h1
          · exact h1
          · rw [hB] at h1; simp at h1
          · rw [hB0] at h1; simp at h1
        have hcard := hfr.card_exceptional
        rw [hA0, hB0, card_univ, card_empty, add_zero] at hcard
        have : ε₀ * n < n := by
          have : ε₀ < 1 := lt_of_le_of_lt hε₀s (by norm_num)
          nlinarith
        linarith
      refine ⟨A₀ ∪ A, hAne, hBne, ?_⟩
      rw [hc]
      -- the cross pairs of `G₀` and of the rest
      have hsplit : #(Ecross.filter fun p => G₀.Adj p.1 p.2) +
          #(Ecross.filter fun p => ¬ G₀.Adj p.1 p.2) = #Ecross :=
        card_filter_add_card_filter_not _
      have heven : Even #Ecross := by
        have := even_card_of_cut_lt G hreg hD hAne hBne (by rw [hc]; exact hDe)
        rwa [hc] at this
      have hG₀even : #(Ecross.filter fun p => G₀.Adj p.1 p.2) = 2 * h := by
        rw [hh]
        have h1 : Even #(Ecross.filter fun p => G₀.Adj p.1 p.2) := by
          have h2 := hii2
          rw [← hsplit] at heven
          exact (Nat.even_add.mp heven).mpr h2
        obtain ⟨k, hk⟩ := h1
        omega
      have hrestle : #(Ecross.filter fun p => ¬ G₀.Adj p.1 p.2) ≤ 2 * a := by
        have hsub : (Ecross.filter fun p => ¬ G₀.Adj p.1 p.2) ⊆
            univ.biUnion fun i => Ecross.filter fun p => CycAdj (T' i) p.1 p.2 := by
          intro p hp
          rw [mem_filter] at hp
          have hpE := hp.1
          rw [hEcross, mem_pairs_iff] at hpE
          obtain ⟨c, hcr⟩ := (hiff p.1 p.2).mp ⟨hpE.2.2, hp.2⟩
          rcases c with i | i | t
          · exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp.1, hcr⟩⟩
          · exfalso
            rcases hcr with hcr | hcr
            · have h2 := cycAdj_mem_left_list hcr.symm
              have h2' := ((hTA i).2.1 p.2).mp h2
              have : p.2 ∈ (A₀ ∪ A)ᶜ := by rw [hc]; exact hpE.2.1
              exact (mem_compl.mp this) h2'
            · have h1 := cycAdj_mem_left_list hcr
              have h1' := ((hTB i).2.1 p.1).mp h1
              exact h1' hpE.1
          · exact t.elim0
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ i, #(Ecross.filter fun p => CycAdj (T' i) p.1 p.2) ≤ ∑ _i : Fin a, 2 :=
              sum_le_sum fun i _ => hcross hDe i
          _ = 2 * a := by simp [mul_comm]
      change #Ecross ≤ 2 * (h + a)
      linarith [hsplit, hG₀even, hrestle]
  obtain ⟨e1, e2⟩ := hdec.minCut_count hreg hF hcase
  have e3 : D - 2 * (min D F / 2) = b * 2 + m := by omega
  rw [e3, ← e1]
  exact hdec

end CKLOT
