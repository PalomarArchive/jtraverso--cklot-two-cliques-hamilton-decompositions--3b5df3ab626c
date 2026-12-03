/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma263Match

/-!
# Lemma 2.6.3 of CKLOT: covering `G[A₀] + G[B₀]` by Hamilton cycles and perfect matchings

Setting of Lemma 2.6.1 (`G` `D`-regular on `n` vertices, `(ε₀, K)`-framework with
`Δ(G[A', B']) ≤ D/2`, `A' = A₀ ∪ A`, `B' = B₀ ∪ B`, `w₁`, `w₂` of largest degree in `G[A', B']`,
`n̂ = 2ñ + D % 2`). `Concl263` is the conclusion of Lemma 2.6.3: an `n̂`-regular spanning subgraph
`G₀ ≤ G` with

* (i) `G[A₀] + G[B₀] ⊆ G₀`;
* (ii) `e_{G₀}(A', B') ≤ n̂` and `e_{G - G₀}(A', B')` even;
* (iii) `G₀` is the edge-disjoint union of `h = ⌊e_{G₀}(A', B')/2⌋` Hamilton cycles `T s` (cyclic
  lists; their edges `E s` are exactly the consecutive pairs: `CycChain` and every vertex has two
  `E s`-neighbours) and `m = n̂ - 2h` perfect matchings `M t` (fixed-point-free involutions);
  if `e_G(A', B') ≥ D` then `h = ñ` and `m = D % 2`;
* (iv) with `H = G[A', B'] - G₀`: `d_H(w₁) ≤ (D - n̂)/2`, and also `d_H(w₂) ≤ (D - n̂)/2` if
  `D = ⌊n/2⌋ - 1`;
* (v) if `e_G(A', B') < D`: `Δ(H) ≤ e(H)/2` and `e(H) ≤ D - n̂`.

`G[A', B']` is counted on the ordered pairs `pairs G A' B'` (`edeg` = degree there).

* `l263_core`: Lemma 2.6.3 from Lemma 2.6.1 (`lemma_2_6_1`) and the two forms of Lemma 2.6.2 at the
  given partition.
* `lemma_2_6_3_of_mes`: Lemma 2.6.3, assuming Lemma 2.6.2 for matching exceptional systems
  (`MESExtension263`); Lemma 2.6.2 for Hamilton exceptional systems is `exists_extend_hes`.
* `lemma_2_6_3_of_le`: Lemma 2.6.3 without that assumption when `D ≤ e_G(A', B') + 1` (then
  `λ = 0` and Lemma 2.6.1 produces no matching exceptional system).

Extra numeric hypotheses beyond Lemma 2.6.1: `100 ñ ≤ n` (Lemma 2.6.2 extends at most `|A|/40`
systems and needs `δ(G[A]) ≥ (4/5)|A|` after removing the earlier cycles) and
`ε₀ n + 1 ≤ 10⁻¹² n / 4` (Lemma 2.6.2 needs the fictive matchings to have at most `10⁻¹²|A|`
edges); `n ≥ N`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

/-- **The conclusion of Lemma 2.6.3** (see the module docstring). -/
def Concl263 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ)
    (A A₀ B B₀ : Finset V) (w₁ w₂ : V) (ñ : ℕ) : Prop :=
  ∃ (G₀ : SimpleGraph V) (h m : ℕ) (T : ℕ → List V) (E : ℕ → V → V → Prop) (M : ℕ → V → V),
    G₀ ≤ G ∧ (∀ v, #(univ.filter (G₀.Adj v ·)) = 2 * ñ + D % 2) ∧
    -- (i)
    (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v) ∧
    -- (ii)
    #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) ≤ 2 * ñ + D % 2 ∧
    Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) ∧
    -- (iii)
    h = #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) / 2 ∧
    m = 2 * ñ + D % 2 - 2 * h ∧
    (∀ s < h, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s) ∧
      ∀ v, #(univ.filter (E s v)) = 2) ∧
    (∀ s u v, E s u v → E s v u) ∧
    (∀ t < m, ∀ v, M t (M t v) = v ∧ M t v ≠ v) ∧
    (∀ u v, G₀.Adj u v ↔ (∃ s < h, E s u v) ∨ ∃ t < m, M t u = v) ∧
    (∀ s < h, ∀ s' < h, s ≠ s' → ∀ u v, E s u v → ¬ E s' u v) ∧
    (∀ t < m, ∀ t' < m, t ≠ t' → ∀ v, M t v ≠ M t' v) ∧
    (∀ s < h, ∀ t < m, ∀ v, ¬ E s v (M t v)) ∧
    (D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → h = ñ ∧ m = D % 2) ∧
    -- (iv)
    edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₁ ≤
      (D - (2 * ñ + D % 2)) / 2 ∧
    (D = Fintype.card V / 2 - 1 →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₂ ≤
        (D - (2 * ñ + D % 2)) / 2) ∧
    -- (v)
    (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
      (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) v ≤
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) ≤ D - (2 * ñ + D % 2))

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The numerical consequences of the hypotheses used by Lemma 2.6.3. -/
theorem l263_numerics (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀)
    (ñ : ℕ) (hε₀ : 0 ≤ ε₀) (hn : 256 ≤ Fintype.card V)
    (h100 : 100 * ñ ≤ Fintype.card V)
    (hsmall : ε₀ * Fintype.card V + 1 ≤ (1/1000 : ℝ)^4 * (Fintype.card V / 4)) :
    (∀ v ∈ A, (4/5 : ℝ) * #A + 1 + 4 * ñ ≤ #(A.filter (G.Adj v ·))) ∧
    (∀ v ∈ B, (4/5 : ℝ) * #B + 1 + 4 * ñ ≤ #(B.filter (G.Adj v ·))) ∧
    40 * ñ ≤ #A ∧ 40 * ñ ≤ #B ∧
    (1 + #(A₀ ∪ B₀) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧ (1 + #(A₀ ∪ B₀) : ℝ) ≤ (1/1000 : ℝ)^4 * #B ∧
    Fintype.card V ≤ 4 * #A ∧ #A = #B := by
  have hk : ((1 : ℝ) / 1000) ^ 4 = 1 / 1000000000000 := by norm_num
  rw [hk] at hsmall ⊢
  have hcompl := hF.compl_eq
  have hcardAB : #(A₀ ∪ A) + #(B₀ ∪ B) = Fintype.card V := by
    rw [← hcompl]; exact card_add_card_compl _
  have hcA : #(A₀ ∪ A) = #A₀ + #A := card_union_of_disjoint (disjoint_comm.mp hF.disjoint_A_A₀)
  have hcB : #(B₀ ∪ B) = #B₀ + #B := card_union_of_disjoint (disjoint_comm.mp hF.disjoint_B_B₀)
  have hV0 : #(A₀ ∪ B₀) = #A₀ + #B₀ := card_union_of_disjoint hF.disjoint_A₀_B₀
  have hAB := hF.card_eq
  have hV0r : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε₀ * Fintype.card V := hF.card_exceptional
  push_cast at hV0r
  have hnr : (256 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hD2 : Fintype.card V ≤ 2 * D + 2 := by omega
  have hD2r : (Fintype.card V : ℝ) ≤ 2 * D + 2 := by exact_mod_cast hD2
  have h100r : (100 * ñ : ℝ) ≤ Fintype.card V := by exact_mod_cast h100
  have hA2 : 2 * #A + (#A₀ + #B₀) = Fintype.card V := by omega
  have hA2r : (2 * #A + (#A₀ + #B₀) : ℝ) = Fintype.card V := by exact_mod_cast hA2
  have hA0r : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB0r : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hABr : (#A : ℝ) = #B := by exact_mod_cast hAB
  have hεn : (0 : ℝ) ≤ ε₀ * Fintype.card V := mul_nonneg hε₀ (Nat.cast_nonneg _)
  -- `|V₀| ≤ n / 33`
  have h4A : Fintype.card V ≤ 4 * #A := by
    have : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ Fintype.card V / 2 := by push_cast; linarith
    have : (#A₀ + #B₀ : ℕ) * 2 ≤ Fintype.card V := by
      have h' : (((#A₀ + #B₀) * 2 : ℕ) : ℝ) ≤ Fintype.card V := by push_cast; linarith
      exact_mod_cast h'
    omega
  have h40 : 40 * ñ ≤ #A := by
    have : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ Fintype.card V / 20 := by push_cast; linarith
    have : (#A₀ + #B₀ : ℕ) * 20 ≤ Fintype.card V := by
      have h' : (((#A₀ + #B₀) * 20 : ℕ) : ℝ) ≤ Fintype.card V := by push_cast; linarith
      exact_mod_cast h'
    omega
  have h4Ar : (Fintype.card V : ℝ) ≤ 4 * #A := by exact_mod_cast h4A
  obtain ⟨hsA, hsB⟩ := l263_side_deg G hreg hF
  refine ⟨fun v hv => ?_, fun v hv => ?_, h40, by omega, ?_, ?_, h4A, hAB⟩
  · have := hsA v hv
    linarith
  · have := hsB v hv
    linarith
  · rw [hV0]; push_cast; linarith
  · rw [hV0]; push_cast; linarith

/-- **Lemma 2.6.3 from Lemmas 2.6.1 and 2.6.2** at a fixed partition. -/
theorem l263_core (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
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
    (hdeg : √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2)
    (h100 : 100 * ñ ≤ Fintype.card V)
    (hsmall : ε₀ * Fintype.card V + 1 ≤ (1/1000 : ℝ)^4 * (Fintype.card V / 4))
    (h3 : 3 ≤ #A) (hH : HESExtAt263 A A₀ B B₀)
    (hM : MESExtAt263 A A₀ B B₀ (min ((D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2) ñ)) :
    Concl263 G D A A₀ B B₀ w₁ w₂ ñ := by
  obtain ⟨j₀, J, ⟨hinv, hjeven, hjodd, -, -⟩, ⟨hcov, hdisj, hj0J, hcover⟩, hmes, hhes,
    ⟨hiv1, hiv2, -, hiv4⟩, ⟨hv1, hv2⟩, hvi⟩ :=
    lemma_2_6_1 G hreg hD hF hΔ hw hw₁ hw₂ ñ hε₀ hε₀' hn hsq hñ h8 h12 hdeg
  obtain ⟨-, -, -, -, -, -, -, hc2⟩ := frame261 G hreg hD hF hΔ hε₀ hε₀' hn hñ h8
  obtain ⟨hdA, hdB, h40A, h40B, hsmA, hsmB, -, hAB⟩ :=
    l263_numerics G hreg hD hF ñ hε₀ hn h100 hsmall
  set A' := A₀ ∪ A with hA'
  set B' := B₀ ∪ B with hB'
  set P := pairs G A' B' with hP
  set lam := (D - #P) / 2 with hlam
  set μ := min lam ñ with hμ
  set Hl := leftover261 G A' B' j₀ J ñ with hHl
  have hcompl : A'ᶜ = B' := hF.compl_eq
  have hAB' : Disjoint A' B' := by rw [← hcompl]; exact disjoint_compl_right
  have hsides : ∀ v, v ∈ A' ∨ v ∈ B' := fun v => by
    by_cases h : v ∈ A'
    · exact .inl h
    · exact .inr (by rw [← hcompl]; exact mem_compl.mpr h)
  have hA0 : Disjoint A (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩
  have hB0 : Disjoint B (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩
  have hcA : #A ≤ #A' := card_le_card subset_union_right
  have hcB : #B ≤ #B' := card_le_card subset_union_right
  obtain ⟨TA, TB, T, hC1, hC2, hC3, hC4, hC5, hC6⟩ := l263_cycles G hF.disjoint_A_B hA0 hB0 j₀ J
    ñ lam hinv hcov hdisj hj0J hmes (fun s h1 h2 => (hhes s h1 h2).2.1) hdA hdB h40A h40B
    hsmA hsmB hH hM
  set Nq := ñ - lam with hNq
  have hNμ : Nq + μ = ñ := by
    rcases le_total lam ñ with h | h
    · rw [hμ, min_eq_left h]; omega
    · rw [hμ, min_eq_right h]; omega
  have hlenT : ∀ s < Nq, (T s).length = Fintype.card V := fun s hs => by
    rw [l263_length_eq (hC4 s hs).1 (X := univ) (fun v => by simp [(hC4 s hs).2 v]), card_univ]
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hμpos : 0 < μ → 3 ≤ #A' ∧ 3 ≤ #B' ∧ Even #A' ∧ Even #B' := by
    intro h
    have hl : 0 < lam := lt_of_lt_of_le h (min_le_left _ _)
    have hlt : #P < D := by omega
    obtain ⟨h4, -, hA2⟩ := hc2 hlt
    have hB2 : #B' = Fintype.card V - Fintype.card V / 2 := by
      rw [← hA2, ← hcompl, card_compl]
    refine ⟨by omega, by omega, ⟨Fintype.card V / 4, by omega⟩, ⟨Fintype.card V / 4, by omega⟩⟩
  have hDodd : 0 < D % 2 → ∀ v, j₀ (j₀ v) = v ∧ j₀ v ≠ v := fun h v =>
    ⟨hinv v, (hjodd (Nat.odd_iff.mpr (by omega)) v).1⟩
  obtain ⟨M, hM1, hM2, hM3, hM4, hM5⟩ := l263_matchings hAB' hsides TA TB μ (D % 2) j₀
    (by omega) hC1 hμpos hDodd hC3 (fun t ht u v h => (hC2 t ht u v h).2.1)
  set m := 2 * μ + D % 2 with hm
  -- `j₀ u = v` with `u ≠ v` forces `D` odd
  have hodd_of : ∀ u v, u ≠ v → j₀ u = v → D % 2 = 1 := by
    intro u v hne h
    by_contra hD2
    exact hne (by rw [← h, hjeven (Nat.even_iff.mpr (by omega))])
  have hlenA : ∀ t < μ, 3 ≤ (TA t).length := fun t ht => by
    rw [l263_length_eq (hC1 t ht).1 (hC1 t ht).2.1]; exact (hμpos (by omega)).1
  have hlenB : ∀ t < μ, 3 ≤ (TB t).length := fun t ht => by
    rw [l263_length_eq (hC1 t ht).2.2.1 (hC1 t ht).2.2.2]; exact (hμpos (by omega)).2.1
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : V → V → Prop,
      ∀ u v, R₀ u v ↔ (∃ s < Nq, CycAdj (T s) u v) ∨ ∃ k < m, M k u = v :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀ : SimpleGraph V, ∀ u v, G₀.Adj u v ↔ R₀ u v := by
    refine ⟨SimpleGraph.fromRel R₀, fun u v => ?_⟩
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · rcases (hR₀ v u).mp h with ⟨s, hs, h⟩ | ⟨k, hk, h⟩
        · exact (hR₀ u v).mpr (.inl ⟨s, hs, h.symm⟩)
        · exact (hR₀ u v).mpr (.inr ⟨k, hk, by rw [← h]; exact (hM1 k hk v).1⟩)
    · intro h
      refine ⟨?_, .inl h⟩
      rcases (hR₀ u v).mp h with ⟨s, hs, h⟩ | ⟨k, hk, h⟩
      · exact l263_cycAdj_ne (hC4 s hs).1 (by rw [hlenT s hs]; omega) h
      · intro e
        exact (hM1 k hk u).2 (by rw [h, e])
  -- the edges of `G₀` are edges of `G`
  have hRG : ∀ u v, R₀ u v → G.Adj u v := by
    intro u v h
    rcases (hR₀ u v).mp h with ⟨s, hs, h⟩ | ⟨k, hk, h⟩
    · exact (hC5 s hs u v h).1
    · by_cases hk2 : k < 2 * μ
      · exact (hC2 (k / 2) (by omega) u v (by rw [← h]; exact hM3 k hk2 u)).1
      · rw [hM4 k (by omega)] at h
        rw [← h]
        exact (hjodd (Nat.odd_iff.mpr (by omega)) u).2
  -- the `A'B'`-edges of `G₀` are those of `J₀ + J₁ + ⋯`
  have hPeq : ∀ p ∈ P, R₀ p.1 p.2 ↔ (j₀ p.1 = p.2 ∨ ∃ s < ñ, s(p.1, p.2) ∈ (J s).edges) := by
    intro p hp
    have hp' : p.1 ∈ A' ∧ p.2 ∈ B' ∧ G.Adj p.1 p.2 := (mem_filter.mp hp).2
    obtain ⟨hp1, hp2, hpG⟩ := hp'
    constructor
    · intro h
      rcases (hR₀ _ _).mp h with ⟨s, hs, h⟩ | ⟨k, hk, h⟩
      · rcases (hC5 s hs _ _ h).2.2.2 with h' | h' | h'
        · exact absurd hp2 (disjoint_left.mp hAB' (mem_union_right _ h'.2))
        · exact absurd (mem_union_right _ h'.1) (disjoint_left.mp hAB' hp1)
        · exact .inr ⟨s + lam, by omega, h'⟩
      · by_cases hk2 : k < 2 * μ
        · have hX := hM3 k hk2 p.1
          rw [h] at hX
          rcases hX with h' | h'
          · have := ((hC1 (k / 2) (by omega)).2.1 _).mp (l263_cycAdj_mem h').2
            exact absurd hp2 (disjoint_left.mp hAB' this)
          · have := ((hC1 (k / 2) (by omega)).2.2.2 _).mp (l263_cycAdj_mem h').1
            exact absurd this (disjoint_left.mp hAB' hp1)
        · rw [hM4 k (by omega)] at h
          exact .inl h
    · rintro (h | ⟨s, hs, he⟩)
      · have hne : p.1 ≠ p.2 := fun e => disjoint_left.mp hAB' hp1 (e ▸ hp2)
        have hDo := hodd_of _ _ hne h
        exact (hR₀ _ _).mpr (.inr ⟨2 * μ, by omega, by rw [hM4 _ le_rfl]; exact h⟩)
      · by_cases hsl : s < lam
        · rcases l263_mes_edge (hmes s (lt_min hsl hs)) he with h' | h'
          · exact absurd hp2 (disjoint_left.mp hAB' h'.2)
          · exact absurd h'.1 (disjoint_left.mp hAB' hp1)
        · have hs' : s - lam < Nq := by omega
          have hJeq : J (s - lam + lam) = J s := by congr 1; omega
          refine (hR₀ _ _).mpr (.inl ⟨s - lam, hs', ?_⟩)
          refine l263_cross_edges G hAB' hsides (hC4 _ hs').1 (by rw [hlenT _ hs']; omega)
            (hC4 _ hs').2 hp1 hp2 (fun u v h => ?_) (hhes s (by omega) hs).2.2 hp he
          obtain ⟨hG, -, -, hcase⟩ := hC5 _ hs' u v h
          rw [hJeq] at hcase
          exact ⟨hG, hcase⟩
  have hmemHl : ∀ p, p ∈ Hl ↔
      p ∈ P ∧ j₀ p.1 ≠ p.2 ∧ ∀ s < ñ, s(p.1, p.2) ∉ (J s).edges := fun p => by
    simp only [hHl, leftover261, mem_filter, hP]
  have hfilt : P.filter (fun p => G₀.Adj p.1 p.2) = P \ Hl := by
    ext p
    rw [mem_filter, mem_sdiff, hmemHl, hG₀]
    constructor
    · rintro ⟨hp, hadj⟩
      refine ⟨hp, fun ⟨_, hj, hall⟩ => ?_⟩
      rcases (hPeq p hp).mp hadj with h | ⟨s, hs, he⟩
      · exact hj h
      · exact hall s hs he
    · rintro ⟨hp, hn⟩
      refine ⟨hp, (hPeq p hp).mpr ?_⟩
      by_contra hc
      push_neg at hc
      exact hn ⟨hp, hc.1, hc.2⟩
  have hfilt' : P.filter (fun p => ¬ G₀.Adj p.1 p.2) = Hl := by
    ext p
    rw [mem_filter, hmemHl, hG₀]
    constructor
    · rintro ⟨hp, hn⟩
      refine ⟨hp, ?_⟩
      by_contra hc
      rw [not_and_or] at hc
      push_neg at hc
      rcases hc with hc | ⟨s, hs, he⟩
      · exact hn ((hPeq p hp).mpr (.inl hc))
      · exact hn ((hPeq p hp).mpr (.inr ⟨s, hs, he⟩))
    · rintro ⟨hp, hj, hall⟩
      refine ⟨hp, fun h => ?_⟩
      rcases (hPeq p hp).mp h with h | ⟨s, hs, he⟩
      · exact hj h
      · exact hall s hs he
  have hF1 : ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) = P \ Hl := hfilt
  have hF2 : ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) = Hl := hfilt'
  -- `e_{G₀}(A', B')` and the number of Hamilton cycles
  have hj01 : (if Odd D ∧ Odd #A' then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hcount : #(P.filter fun p => G₀.Adj p.1 p.2) =
      (if Odd D ∧ Odd #A' then 1 else 0) + 2 * (ñ - lam) := by rw [hfilt]; exact hiv1
  have hcount2 : #(P.filter fun p => G₀.Adj p.1 p.2) / 2 = Nq := by
    rw [hcount]
    generalize (if Odd D ∧ Odd #A' then 1 else 0) = j at hj01 ⊢
    omega
  -- no Hamilton cycle edge is a matching edge
  have hTM : ∀ v, ∀ s < Nq, ∀ k < m, ¬ CycAdj (T s) v (M k v) := by
    intro v s hs k hk h
    have h5 := hC5 s hs v _ h
    by_cases hk2 : k < 2 * μ
    · exact h5.2.2.1 (k / 2) (by omega) (hM3 k hk2 v)
    · rw [hM4 k (by omega)] at h5
      exact h5.2.1 rfl
  refine ⟨G₀, Nq, m, T, fun s => CycAdj (T s), M, fun u v h => hRG u v ((hG₀ u v).mp h),
    fun v => ?_, fun u v huv hin => ?_, ?_, ?_, hcount2.symm, by omega,
    fun s hs => ⟨(hC4 s hs).1, (hC4 s hs).2, cycChain_cycAdj _,
      fun v => l263_card_cycAdj (hC4 s hs).1 (by rw [hlenT s hs]; omega) ((hC4 s hs).2 v)⟩,
    fun s u v h => h.symm, hM1, fun u v => (hG₀ u v).trans (hR₀ u v),
    fun s hs s' hs' hne u v h h' => hC6 s hs s' hs' hne u v h h',
    fun k hk k' hk' hne v => hM2 k hk k' hk' hne v, fun s hs k hk v => hTM v s hs k hk,
    fun hle => ?_, ?_, ?_, ?_⟩
  · -- `G₀` is `n̂`-regular
    have hfe : univ.filter (G₀.Adj v ·) = univ.filter fun w =>
        (∃ s < Nq, CycAdj (T s) v w) ∨ ∃ k < m, M k v = w := by
      ext w
      simp only [mem_filter, mem_univ, true_and, hG₀, hR₀]
    rw [hfe, l263_card_nbrs T M v
      (fun s hs => ⟨(hC4 s hs).1, by rw [hlenT s hs]; omega, (hC4 s hs).2 v⟩)
      (fun s hs s' hs' hne w h => hC6 s hs s' hs' hne v w h)
      (fun k hk k' hk' hne => hM2 k hk k' hk' hne v) (hTM v)]
    omega
  · -- (i)
    rw [hG₀, hR₀]
    have hu0 : u ∈ A₀ ∪ B₀ := by
      rcases hin with h | h
      · exact mem_union_left _ h.1
      · exact mem_union_right _ h.1
    rcases hcover u v huv hin with h | ⟨s, hs, he⟩
    · have hDo := hodd_of u v (G.ne_of_adj huv) h
      exact .inr ⟨2 * μ, by omega, by rw [hM4 _ le_rfl]; exact h⟩
    · by_cases hsl : s < lam
      · have ht : s < μ := lt_min hsl hs
        have key : mesAdj263 TA TB s u v := by
          rcases hin with ⟨hu, -⟩ | ⟨hu, -⟩
          · exact .inl (l263_cycAdj_of_inner (hmes s ht).toIsExcCover hA0 hB0 (hC1 s ht).1
              (hlenA s ht) hu0 (((hC1 s ht).2.1 u).mpr (mem_union_left _ hu))
              (fun w hw => (hC2 s ht u w (.inl hw)).2.2) he)
          · exact .inr (l263_cycAdj_of_inner (hmes s ht).toIsExcCover hA0 hB0 (hC1 s ht).2.2.1
              (hlenB s ht) hu0 (((hC1 s ht).2.2.2 u).mpr (mem_union_left _ hu))
              (fun w hw => (hC2 s ht u w (.inr hw)).2.2) he)
        rcases hM5 s ht u v key with h | h
        · exact .inr ⟨2 * s, by omega, h⟩
        · exact .inr ⟨2 * s + 1, by omega, h⟩
      · have hs' : s - lam < Nq := by omega
        have hJeq : J (s - lam + lam) = J s := by congr 1; omega
        refine .inl ⟨s - lam, hs', l263_cycAdj_of_inner (hcov s hs).1 hA0 hB0 (hC4 _ hs').1
          (by rw [hlenT _ hs']; omega) hu0 ((hC4 _ hs').2 u) (fun w hw => ?_) he⟩
        have := (hC5 _ hs' u w hw).2.2.2
        rwa [hJeq] at this
  · -- (ii)
    rw [hF1]; exact hiv2
  · rw [hF2]; exact hiv4
  · -- moreover
    have hle' : D ≤ #P := hle
    have hl0 : lam = 0 := by omega
    have hμ0 : μ = 0 := by rw [hμ, hl0]; exact Nat.zero_min _
    exact ⟨by omega, by omega⟩
  · -- (iv)
    rw [hF2]; exact hv1
  · rw [hF2]; exact hv2
  · -- (v)
    rw [hF2]; exact fun hlt => ⟨(hvi hlt).2, (hvi hlt).1⟩

end Core

/-- **Lemma 2.6.3** (CKLOT), assuming Lemma 2.6.2 for matching exceptional systems. -/
theorem lemma_2_6_3_of_mes (hMES : MESExtension263.{u}) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {D : ℕ} {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} {w₁ w₂ : V} (ñ : ℕ),
      N ≤ Fintype.card V →
      (∀ v, G.degree v = D) → Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
      IsFramework G ε₀ K A A₀ B B₀ →
      (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) →
      w₁ ≠ w₂ →
      (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
      (∀ v, v ≠ w₁ →
        edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
      0 ≤ ε₀ → ε₀ ≤ 1 / 64 → 256 ≤ Fintype.card V → 4 ≤ √ε₀ * Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ ñ → 8 ≤ ñ → 12 * ñ ≤ D →
      √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2 →
      100 * ñ ≤ Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ (1/1000 : ℝ)^4 * (Fintype.card V / 4) →
      Concl263 G D A A₀ B B₀ w₁ w₂ ñ := by
  obtain ⟨N₁, hN₁⟩ := l263_hes_at.{u}
  obtain ⟨N₂, hN₂⟩ := l263_mes_at hMES
  refine ⟨4 * (N₁ + N₂ + 3), ?_⟩
  intro V _ _ G _ D ε₀ K A A₀ B B₀ w₁ w₂ ñ hN hreg hD hF hΔ hw hw₁ hw₂ hε₀ hε₀' hn hsq hñ h8 h12
    hdeg h100 hsmall
  obtain ⟨-, -, -, -, -, -, h4A, hAB⟩ := l263_numerics G hreg hD hF ñ hε₀ hn h100 hsmall
  have hA0 : Disjoint A (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩
  have hB0 : Disjoint B (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩
  have hcov : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := fun v => by
    rcases hF.cover v with h | h | h | h <;> simp [h]
  exact l263_core G hreg hD hF hΔ hw hw₁ hw₂ ñ hε₀ hε₀' hn hsq hñ h8 h12 hdeg h100 hsmall
    (by omega) (hN₁ A A₀ B B₀ (by omega) (by omega) hF.disjoint_A_B hA0 hB0 hcov)
    (hN₂ A A₀ B B₀ _ (by omega) (by omega) hF.disjoint_A_B hA0 hB0 hF.disjoint_A₀_B₀)

/-- **Lemma 2.6.3** (CKLOT) when `D ≤ e_G(A', B') + 1` (no matching exceptional systems are
needed; this covers the case `e_G(A', B') ≥ D` of the memoir). -/
theorem lemma_2_6_3_of_le :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {D : ℕ} {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} {w₁ w₂ : V} (ñ : ℕ),
      N ≤ Fintype.card V →
      (∀ v, G.degree v = D) → Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
      IsFramework G ε₀ K A A₀ B B₀ →
      (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) →
      w₁ ≠ w₂ →
      (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
      (∀ v, v ≠ w₁ →
        edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
      0 ≤ ε₀ → ε₀ ≤ 1 / 64 → 256 ≤ Fintype.card V → 4 ≤ √ε₀ * Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ ñ → 8 ≤ ñ → 12 * ñ ≤ D →
      √ε₀ * Fintype.card V + 2 * ñ + ε₀ * Fintype.card V + 2 ≤ (D : ℝ) / 2 →
      100 * ñ ≤ Fintype.card V →
      ε₀ * Fintype.card V + 1 ≤ (1/1000 : ℝ)^4 * (Fintype.card V / 4) →
      D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) + 1 →
      Concl263 G D A A₀ B B₀ w₁ w₂ ñ := by
  obtain ⟨N₁, hN₁⟩ := l263_hes_at.{u}
  refine ⟨4 * (N₁ + 3), ?_⟩
  intro V _ _ G _ D ε₀ K A A₀ B B₀ w₁ w₂ ñ hN hreg hD hF hΔ hw hw₁ hw₂ hε₀ hε₀' hn hsq hñ h8 h12
    hdeg h100 hsmall hle
  obtain ⟨-, -, -, -, -, -, h4A, hAB⟩ := l263_numerics G hreg hD hF ñ hε₀ hn h100 hsmall
  have hA0 : Disjoint A (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩
  have hB0 : Disjoint B (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩
  have hcov : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := fun v => by
    rcases hF.cover v with h | h | h | h <;> simp [h]
  have h0 : min ((D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2) ñ = 0 := by
    rw [show (D - #(pairs G (A₀ ∪ A) (B₀ ∪ B))) / 2 = 0 by omega]
    exact Nat.zero_min _
  exact l263_core G hreg hD hF hΔ hw hw₁ hw₂ ñ hε₀ hε₀' hn hsq hñ h8 h12 hdeg h100 hsmall
    (by omega) (hN₁ A A₀ B B₀ (by omega) (by omega) hF.disjoint_A_B hA0 hB0 hcov)
    (by rw [h0]; exact l263_mes_at_zero A A₀ B B₀)

end CKLOT
