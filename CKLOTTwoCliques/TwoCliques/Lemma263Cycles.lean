/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma263Ext

/-!
# Lemma 2.6.3: extending the systems of Lemma 2.6.1

`l263_cycles`: given `J₀` (an involution `j₀`) and edge-disjoint exceptional systems `J s`
(`s < ñ`) along `G` avoiding `J₀` — matching exceptional systems for `s < μ = min(λ, ñ)` and
Hamilton exceptional systems with `ℓ = 1` for `λ ≤ s < ñ` — Lemma 2.6.2 is applied twice:

* first to the matching systems in `G - J₀`, giving Hamilton cycles `TA t` on `A₀ ∪ A` and `TB t`
  on `B₀ ∪ B` (`t < μ`);
* then to the Hamilton systems `J (s + λ)` (`s < ñ - λ`) in `G - J₀` minus the edges of the cycles
  `TA t`, `TB t`, giving Hamilton cycles `T s`.

The edges of all cycles are their consecutive pairs (`CycAdj`). The degree loss inside `A` is at
most `1 + 4μ`, which is why the hypotheses ask for `(4/5)|A| + 1 + 4ñ`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of the two cycles of the `t`-th matching system. -/
def mesAdj263 (TA TB : ℕ → List V) (t : ℕ) (u v : V) : Prop :=
  CycAdj (TA t) u v ∨ CycAdj (TB t) u v

theorem mesAdj263_symm {TA TB : ℕ → List V} {t : ℕ} {u v : V} (h : mesAdj263 TA TB t u v) :
    mesAdj263 TA TB t v u := h.imp CycAdj.symm CycAdj.symm

/-- `G` minus `J₀` minus the cycles of the first `μ` matching systems. -/
def remMES263 (G : SimpleGraph V) (j₀ : V → V) (TA TB : ℕ → List V) (μ : ℕ) : SimpleGraph V where
  Adj u v := (remJ0 G j₀).Adj u v ∧ ∀ t < μ, ¬ mesAdj263 TA TB t u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun t ht h' => h.2 t ht (mesAdj263_symm h')⟩⟩
  loopless := ⟨fun _ h => (remJ0 G j₀).irrefl h.1⟩

theorem l263_remJ0_adj (G : SimpleGraph V) {j₀ : V → V} (hinv : ∀ v, j₀ (j₀ v) = v) {u v : V}
    (h : G.Adj u v) (h' : j₀ u ≠ v) : (remJ0 G j₀).Adj u v :=
  ⟨h, h', fun h'' => h' (by rw [← h'', hinv])⟩

theorem l263_card_mes_nbrs (TA TB : ℕ → List V) (μ : ℕ)
    (hnd : ∀ t < μ, (TA t).Nodup ∧ (TB t).Nodup) (v : V) :
    #((range μ).biUnion fun t => univ.filter (CycAdj (TA t) v) ∪
      univ.filter (CycAdj (TB t) v)) ≤ 4 * μ := by
  refine (card_biUnion_le).trans ?_
  calc ∑ t ∈ range μ, #(univ.filter (CycAdj (TA t) v) ∪ univ.filter (CycAdj (TB t) v))
      ≤ ∑ _t ∈ range μ, 4 := sum_le_sum fun t ht => by
        have ht' := mem_range.mp ht
        refine (card_union_le _ _).trans ?_
        have h1 := l263_card_cycAdj_le (hnd t ht').1 v
        have h2 := l263_card_cycAdj_le (hnd t ht').2 v
        omega
    _ = 4 * μ := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-- **The cycles of Lemma 2.6.3** (two applications of Lemma 2.6.2). -/
theorem l263_cycles (G : SimpleGraph V) [DecidableRel G.Adj] {A A₀ B B₀ : Finset V}
    (hAB : Disjoint A B) (hA0 : Disjoint A (A₀ ∪ B₀)) (hB0 : Disjoint B (A₀ ∪ B₀))
    (j₀ : V → V) (J : ℕ → ExcSys V) (ñ lam : ℕ) (hinv : ∀ v, j₀ (j₀ v) = v)
    (hcov : ∀ s < ñ, IsExcCover A A₀ B B₀ (J s) ∧
      ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt)
    (hdisj : ∀ s < ñ, ∀ t < ñ, s ≠ t → ∀ e ∈ (J s).edges, e ∉ (J t).edges)
    (hj0J : ∀ s < ñ, ∀ u v, s(u, v) ∈ (J s).edges → j₀ u ≠ v)
    (hmes : ∀ s < min lam ñ, IsMES A A₀ B B₀ (J s))
    (hhes : ∀ s, lam ≤ s → s < ñ → (J s).ℓ = 1)
    (hdA : ∀ v ∈ A, (4/5 : ℝ) * #A + 1 + 4 * ñ ≤ #(A.filter (G.Adj v ·)))
    (hdB : ∀ v ∈ B, (4/5 : ℝ) * #B + 1 + 4 * ñ ≤ #(B.filter (G.Adj v ·)))
    (h40A : 40 * ñ ≤ #A) (h40B : 40 * ñ ≤ #B)
    (hsmA : (1 + #(A₀ ∪ B₀) : ℝ) ≤ (1/1000 : ℝ)^4 * #A)
    (hsmB : (1 + #(A₀ ∪ B₀) : ℝ) ≤ (1/1000 : ℝ)^4 * #B)
    (hH : HESExtAt263 A A₀ B B₀) (hM : MESExtAt263 A A₀ B B₀ (min lam ñ)) :
    ∃ TA TB T : ℕ → List V,
      (∀ t < min lam ñ, (TA t).Nodup ∧ (∀ v, v ∈ TA t ↔ v ∈ A₀ ∪ A) ∧ (TB t).Nodup ∧
        (∀ v, v ∈ TB t ↔ v ∈ B₀ ∪ B)) ∧
      (∀ t < min lam ñ, ∀ u v, mesAdj263 TA TB t u v → G.Adj u v ∧ j₀ u ≠ v ∧
        ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J t).edges)) ∧
      (∀ t < min lam ñ, ∀ t' < min lam ñ, t ≠ t' → ∀ u v,
        mesAdj263 TA TB t u v → ¬ mesAdj263 TA TB t' u v) ∧
      (∀ s < ñ - lam, (T s).Nodup ∧ ∀ v, v ∈ T s) ∧
      (∀ s < ñ - lam, ∀ u v, CycAdj (T s) u v → G.Adj u v ∧ j₀ u ≠ v ∧
        (∀ t < min lam ñ, ¬ mesAdj263 TA TB t u v) ∧
        ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J (s + lam)).edges)) ∧
      (∀ s < ñ - lam, ∀ s' < ñ - lam, s ≠ s' → ∀ u v,
        CycAdj (T s) u v → ¬ CycAdj (T s') u v) := by
  set μ := min lam ñ with hμ
  have hμñ : μ ≤ ñ := min_le_right _ _
  have hμl : μ ≤ lam := min_le_left _ _
  set G₁ := remJ0 G j₀ with hG₁
  have hna : ∀ s < ñ, (J s).ℓ = 1 →
      (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ 1 + #(A₀ ∪ B₀) ∧
      (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ 1 + #(A₀ ∪ B₀) := by
    intro s hs hl
    have ha := ExcSys.na_le (hcov s hs).1
    have hb := ExcSys.nb_le (hcov s hs).1
    have ha' : (J s).ℓ + (J s).na ≤ 1 + #(A₀ ∪ B₀) := by omega
    have hb' : (J s).ℓ + (J s).nb ≤ 1 + #(A₀ ∪ B₀) := by omega
    exact ⟨by exact_mod_cast ha', by exact_mod_cast hb'⟩
  -- the matching systems in `G - J₀`
  have hdeg1 : ∀ (S : Finset V), (∀ v ∈ S, (4/5 : ℝ) * #S + 1 + 4 * ñ ≤ #(S.filter (G.Adj v ·))) →
      ∀ v ∈ S, (4/5 : ℝ) * #S ≤ #(S.filter (G₁.Adj v ·)) := by
    intro S hS v hv
    have h1 := l263_card_filter_le (G.Adj v ·) (G₁.Adj v ·) S {j₀ v} fun w _ hw => by
      by_cases h : j₀ v = w
      · exact .inr (mem_singleton.mpr h.symm)
      · exact .inl (l263_remJ0_adj G hinv hw h)
    rw [card_singleton] at h1
    have h2 := hS v hv
    have h1' : (#(S.filter (G.Adj v ·)) : ℝ) ≤ #(S.filter (G₁.Adj v ·)) + 1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ ñ := Nat.cast_nonneg _
    linarith
  obtain ⟨TA, TB, EM, hM1, hM2, hM3, hM4, hM5⟩ := hM G₁ J (hdeg1 A hdA) (hdeg1 B hdB)
    (by omega) (by omega) hmes
    (fun s hs => by
      have h0 := (hmes s hs).no_ab
      have ha := ExcSys.na_le (hmes s hs).toIsExcCover
      have hb := ExcSys.nb_le (hmes s hs).toIsExcCover
      rw [h0, zero_add, zero_add]
      have ha' : ((J s).na : ℝ) ≤ #(A₀ ∪ B₀) := by exact_mod_cast ha
      have hb' : ((J s).nb : ℝ) ≤ #(A₀ ∪ B₀) := by exact_mod_cast hb
      constructor <;> linarith)
    (fun s hs q hq => l263_link_mono hq ((hcov s (by omega)).2 q hq) fun u v huv he =>
      l263_remJ0_adj G hinv huv (hj0J s (by omega) u v he))
    (fun s hs t ht e hs' ht' => by
      by_contra hne
      exact hdisj s (by omega) t (by omega) hne e hs' ht')
  have hXE : ∀ t < μ, ∀ u v, mesAdj263 TA TB t u v → EM t u v := by
    rintro t ht u v (h | h)
    · exact CycChain.cycAdj_le (hM3 t) (hM1 t ht).2.2.1 h
    · exact CycChain.cycAdj_le (hM3 t) (hM1 t ht).2.2.2.2.2 h
  -- the Hamilton systems in `G - J₀ - ⋃ (TA t + TB t)`
  set G₂ := remMES263 G j₀ TA TB μ with hG₂
  have hdeg2 : ∀ (S : Finset V), (∀ v ∈ S, (4/5 : ℝ) * #S + 1 + 4 * ñ ≤ #(S.filter (G.Adj v ·))) →
      ∀ v ∈ S, (4/5 : ℝ) * #S ≤ #(S.filter (G₂.Adj v ·)) := by
    intro S hS v hv
    set X := insert (j₀ v) ((range μ).biUnion fun t => univ.filter (CycAdj (TA t) v) ∪
      univ.filter (CycAdj (TB t) v)) with hX
    have h1 := l263_card_filter_le (G.Adj v ·) (G₂.Adj v ·) S X fun w _ hw => by
      by_cases h : j₀ v = w
      · exact .inr (mem_insert.mpr (.inl h.symm))
      by_cases h' : ∃ t < μ, mesAdj263 TA TB t v w
      · obtain ⟨t, ht, h'⟩ := h'
        refine .inr (mem_insert_of_mem (mem_biUnion.mpr ⟨t, mem_range.mpr ht, ?_⟩))
        rcases h' with h' | h'
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
      · push_neg at h'
        exact .inl ⟨l263_remJ0_adj G hinv hw h, h'⟩
    have h2 := l263_card_mes_nbrs TA TB μ (fun t ht => ⟨(hM1 t ht).1, (hM1 t ht).2.2.2.1⟩) v
    have h3 := card_insert_le (j₀ v) ((range μ).biUnion fun t => univ.filter (CycAdj (TA t) v) ∪
      univ.filter (CycAdj (TB t) v))
    rw [← hX] at h3
    have h4 : #(S.filter (G.Adj v ·)) ≤ #(S.filter (G₂.Adj v ·)) + 1 + 4 * ñ := by
      have := Nat.mul_le_mul_left 4 hμñ
      omega
    have h4' : (#(S.filter (G.Adj v ·)) : ℝ) ≤ #(S.filter (G₂.Adj v ·)) + 1 + 4 * ñ := by
      exact_mod_cast h4
    have := hS v hv
    linarith
  have hJ' : ∀ s < ñ - lam, IsExcCover A A₀ B B₀ (J (s + lam)) ∧ (J (s + lam)).ℓ = 1 :=
    fun s hs => ⟨(hcov (s + lam) (by omega)).1, hhes (s + lam) (by omega) (by omega)⟩
  obtain ⟨T, E, hH1, hH2, hH3, hH4, hH5⟩ := hH G₂ (ñ - lam) (fun s => J (s + lam))
    (hdeg2 A hdA) (hdeg2 B hdB) (by omega) (by omega) hJ'
    (fun s hs => by
      obtain ⟨h, h'⟩ := hna _ (by omega : s + lam < ñ) (hJ' s hs).2
      exact ⟨h.trans hsmA, h'.trans hsmB⟩)
    (fun s hs q hq => l263_link_mono hq ((hcov (s + lam) (by omega)).2 q hq) fun u v huv he => by
      refine ⟨l263_remJ0_adj G hinv huv (hj0J _ (by omega) u v he), fun t ht hX => ?_⟩
      rcases hM5 t u v (hXE t ht u v hX) with h | h | h
      · exact (ExcSys.not_both_of_mem_edges (hJ' s hs).1 hAB hA0 hB0 he).1 h
      · exact (ExcSys.not_both_of_mem_edges (hJ' s hs).1 hAB hA0 hB0 he).2 h
      · exact hdisj t (by omega) (s + lam) (by omega) (by omega) _ h he)
    (fun s hs t ht e hs' ht' => by
      by_contra hne
      exact hdisj (s + lam) (by omega) (t + lam) (by omega) (by omega) e hs' ht')
  have hTE : ∀ s < ñ - lam, ∀ u v, CycAdj (T s) u v → E s u v :=
    fun s hs u v h => CycChain.cycAdj_le (hH3 s) (hH1 s hs).2.2 h
  refine ⟨TA, TB, T, fun t ht => ⟨(hM1 t ht).1, (hM1 t ht).2.1, (hM1 t ht).2.2.2.1,
    (hM1 t ht).2.2.2.2.1⟩, fun t ht u v h => ?_, fun t ht t' ht' hne u v h h' => ?_,
    fun s hs => ⟨(hH1 s hs).1, (hH1 s hs).2.1⟩, fun s hs u v h => ?_,
    fun s hs s' hs' hne u v h h' => hH4 s hs s' hs' u v hne (hTE s hs u v h) (hTE s' hs' u v h')⟩
  · have hE := hXE t ht u v h
    exact ⟨(hM2 t ht u v hE).1, (hM2 t ht u v hE).2.1, hM5 t u v hE⟩
  · exact hM4 t ht t' ht' u v hne (hXE t ht u v h) (hXE t' ht' u v h')
  · have hE := hTE s hs u v h
    have hG := hH2 s hs u v hE
    exact ⟨hG.1.1, hG.1.2.1, hG.2, hH5 s u v hE⟩

end CKLOT
