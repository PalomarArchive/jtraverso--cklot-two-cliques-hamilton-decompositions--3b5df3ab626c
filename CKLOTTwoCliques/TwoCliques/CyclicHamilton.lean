/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.MergeCycles
public import OverfullWork.KuhnOsthusCodegreeSampling

/-!
# Hamilton cycles extending balanced path sequences in a cyclic system (CKLOT, Lemma 5.4.1)

`exists_cyclic_hamilton`: let `G` be a digraph whose arcs go from `V_t` to `V_{t+1}` (`k ≥ 4`
clusters of size `m`), with all in- and outdegrees `(1 - μ ± ε') m`, and let `PS s` (`s < q`) be
path sequences with homes as in `IsCyclicPS`, at most `P` with the same home and at most `e₀`
arcs ending in any cluster. Under explicit parameter conditions (`q ≤ (1 - μ - ρ) m`,
`μ + ε' ≤ ε²/4`, `P ≤ ε² p m / 4`, …), there are permutations `τ s` with a single orbit
(Hamilton cycles) containing `PS s`, whose other arcs are arcs of `G`, pairwise disjoint.

Proof (as in the memoir): a random sparse reserve `H ⊆ G` of density `p` (one global sample,
PALOMAR-2026-11-22-000032's `exists_arc_sample_tracking_codegrees`); 1-factors extending the
path sequences in `G - H` (`exists_cyclic_factors`); every factor is merged into a Hamilton cycle
inside the pair `V_{i+2} → V_{i+3}` of its home `i`, using arcs of `H` not used before
(`exists_merge_step`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- The arcs of a subgraph of a cyclic system leave `V_t` only towards `V_{t+1}`. -/
theorem filter_univ_eq_cl {k : ℕ} {cl : Fin k → Finset X}
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) {G R : X → X → Prop}
    (hRG : ∀ x y, R x y → G x y) (hG : ∀ x y, G x y → ∃ t, x ∈ cl t ∧ y ∈ cl (finRotate k t))
    {t : Fin k} {x : X} (hx : x ∈ cl t) :
    univ.filter (R x ·) = (cl (finRotate k t)).filter (R x ·) := by
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨t', h1, h2⟩ := hG x y (hRG x y h)
    have : t' = t := eq_of_mem_cl hdisj h1 hx
    subst this
    exact ⟨h2, h⟩
  · exact fun h => h.2

omit [DecidableEq X] in
theorem filter_univ_eq_cl' {k : ℕ} {cl : Fin k → Finset X}
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) {G R : X → X → Prop}
    (hRG : ∀ x y, R x y → G x y) (hG : ∀ x y, G x y → ∃ t, x ∈ cl t ∧ y ∈ cl (finRotate k t))
    {t : Fin k} {y : X} (hy : y ∈ cl (finRotate k t)) :
    univ.filter (R · y) = (cl t).filter (R · y) := by
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨t', h1, h2⟩ := hG x y (hRG x y h)
    have : t' = t := (finRotate k).injective (eq_of_mem_cl hdisj h2 hy)
    subst this
    exact ⟨h1, h⟩
  · exact fun h => h.2

omit [DecidableEq X] in
theorem card_univ_of_partition {k m : ℕ} {cl : Fin k → Finset X} (hcard : ∀ t, #(cl t) = m)
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) (hcov : ∀ x, ∃ t, x ∈ cl t) :
    Fintype.card X = k * m := by
  classical
  have h : (univ : Finset X) = univ.biUnion cl := by
    ext x
    simp only [mem_univ, mem_biUnion, true_and, true_iff]
    exact hcov x
  rw [← card_univ, h, card_biUnion (fun a _ b _ hab => hdisj hab)]
  simp [hcard]

omit [Fintype X] [DecidableEq X] in
/-- The tails of a path sequence with home `i` are not in `V_{i+2}`. -/
theorem not_mem_cl_add_two {n : ℕ} (hn : 4 ≤ n + 1) {cl : Fin (n + 1) → Finset X}
    (hdisj : Pairwise fun a b => Disjoint (cl a) (cl b)) {i : Fin (n + 1)} {x : X}
    (hx : x ∈ cl i ∨ x ∈ cl ((finRotate (n + 1)).symm i)) :
    x ∉ cl (finRotate (n + 1) (finRotate (n + 1) i)) := by
  have hnx : ∀ t, finRotate (n + 1) t = t + 1 := finRotate_apply
  intro hb
  have hb' : x ∈ cl (i + 1 + 1) := by simpa only [hnx] using hb
  rcases hx with h | h
  · exact fin_add_two_ne (by omega) i (eq_of_mem_cl hdisj hb' h)
  · have h1 := eq_of_mem_cl hdisj hb' h
    have h2 : finRotate (n + 1) (i + 1 + 1) = i := by rw [h1, Equiv.apply_symm_apply]
    rw [hnx] at h2
    exact fin_add_three_ne hn i h2

open OverfullWork.DirectedRobustExpansion in
/-- **Merging all the 1-factors** (Lemma 5.4.6): the factor `F s` (home `i`) is merged into a
Hamilton cycle through the pair `V_{i+2} → V_{i+3}`, one factor after the other, each time using
only arcs of the reserve `H` not used by the factors with the same home merged before. The
hypotheses on `H` leave room `P` for the arcs used before. -/
theorem exists_merge_all (n : ℕ) (hn : 4 ≤ n + 1) (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m q P : ℕ)
      (cl : Fin (n + 1) → Finset X) (F : Fin q → Equiv.Perm X) (Tails : Fin q → Finset X)
      (home : Fin q → Fin (n + 1)) (H : X → X → Prop),
      N ≤ m → (16 : ℝ) * m ≤ (1 / 4 * p * m) ^ 2 → (∀ t, #(cl t) = m) →
      (Pairwise fun a b => Disjoint (cl a) (cl b)) → (∀ x, ∃ t, x ∈ cl t) →
      (∀ i, #(univ.filter fun s => home s = i) ≤ P) →
      (∀ s, ∀ x ∈ Tails s, x ∈ cl (home s) ∨ x ∈ cl ((finRotate (n + 1)).symm (home s))) →
      (∀ s x t, x ∉ Tails s → x ∈ cl t → F s x ∈ cl (finRotate (n + 1) t)) →
      (∀ s, ∀ x ∈ Tails s, (F s x ∈ cl (home s) ∨ F s x ∈ cl (finRotate (n + 1) (home s))) ∧
        F s x ∉ Tails s) →
      (∀ i, ∀ a ∈ cl (finRotate (n + 1) (finRotate (n + 1) i)), 1 / 4 * p * m + P ≤
        (#((cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i)))).filter
          (H a ·)) : ℝ)) →
      (∀ i, ∀ y ∈ cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i))),
        1 / 4 * p * m + P ≤ (#((cl (finRotate (n + 1) (finRotate (n + 1) i))).filter
          (H · y)) : ℝ)) →
      (∀ i, ∀ y ∈ cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i))),
        ∀ y' ∈ cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i))), y ≠ y' →
        (#((cl (finRotate (n + 1) (finRotate (n + 1) i))).filter fun a => H a y ∧ H a y') : ℝ)
          ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ i, ∀ a ∈ cl (finRotate (n + 1) (finRotate (n + 1) i)),
        ∀ a' ∈ cl (finRotate (n + 1) (finRotate (n + 1) i)), a ≠ a' →
        (#((cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i)))).filter
          fun y => H a y ∧ H a' y) : ℝ) ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ i, ∀ A ⊆ cl (finRotate (n + 1) (finRotate (n + 1) i)),
        ∀ B ⊆ cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i))),
        ε * m ≤ (#A : ℝ) → ε * m ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B + P * #B ≤ ((∑ y ∈ B, #(A.filter (H · y)) : ℕ) : ℝ)) →
      ∃ τ : Fin q → Equiv.Perm X, (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s x, x ∉ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) → τ s x = F s x) ∧
        (∀ s, ∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), H x (τ s x)) ∧
        (∀ s s' x, s ≠ s' → x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) →
          x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s'))) → τ s x ≠ τ s' x) := by
  obtain ⟨N, hN⟩ := exists_merge_step.{u} p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ m q P cl F Tails home H hNm hdiag hcard hdisj hcov hP hT hstep htail hout hin
    hc1 hc2 hdens
  have hPle : ∀ (T' : Finset (Fin q)) s, #(T'.filter fun s' => home s' = home s) ≤ P :=
    fun T' s => (card_le_card (filter_subset_filter _ (subset_univ T'))).trans (hP (home s))
  have key : ∀ T' : Finset (Fin q), ∃ τ : Fin q → Equiv.Perm X, ∀ s ∈ T',
      (∀ x y, (τ s).SameCycle x y) ∧
      (∀ x, x ∉ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) → τ s x = F s x) ∧
      (∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), H x (τ s x)) ∧
      (∀ s' ∈ T', s ≠ s' → home s = home s' →
        ∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), τ s x ≠ τ s' x) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp⟩
    | insert s T' hs ih =>
      obtain ⟨τ, hτ⟩ := ih
      obtain ⟨H'', hH''⟩ : ∃ H'' : X → X → Prop, ∀ a y,
          H'' a y ↔ H a y ∧ ∀ s' ∈ T', home s' = home s → τ s' a ≠ y :=
        ⟨_, fun _ _ => Iff.rfl⟩
      have hbadO : ∀ a, ∀ (Y : Finset X), Y.filter (H a ·) ⊆ Y.filter (H'' a ·) ∪
          (T'.filter fun s' => home s' = home s).image fun s' => τ s' a := by
        intro a Y y hy
        rw [mem_filter] at hy
        by_cases h : ∀ s' ∈ T', home s' = home s → τ s' a ≠ y
        · exact mem_union_left _ (mem_filter.mpr ⟨hy.1, (hH'' a y).mpr ⟨hy.2, h⟩⟩)
        · push Not at h
          obtain ⟨s', hs', he, hτy⟩ := h
          exact mem_union_right _ (mem_image.mpr ⟨s', mem_filter.mpr ⟨hs', he⟩, hτy⟩)
      have hbadI : ∀ y, ∀ (Y : Finset X), Y.filter (H · y) ⊆ Y.filter (H'' · y) ∪
          (T'.filter fun s' => home s' = home s).image fun s' => (τ s').symm y := by
        intro y Y a ha
        rw [mem_filter] at ha
        by_cases h : ∀ s' ∈ T', home s' = home s → τ s' a ≠ y
        · exact mem_union_left _ (mem_filter.mpr ⟨ha.1, (hH'' a y).mpr ⟨ha.2, h⟩⟩)
        · push Not at h
          obtain ⟨s', hs', he, hτy⟩ := h
          refine mem_union_right _ (mem_image.mpr ⟨s', mem_filter.mpr ⟨hs', he⟩, ?_⟩)
          show (τ s').symm y = a
          rw [← hτy, Equiv.symm_apply_apply]
      have hcO : ∀ a (Y : Finset X), #(Y.filter (H a ·)) ≤ #(Y.filter (H'' a ·)) + P :=
        fun a Y => (card_le_card (hbadO a Y)).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_image_le.trans (hPle T' s)) _))
      have hcI : ∀ y (Y : Finset X), #(Y.filter (H · y)) ≤ #(Y.filter (H'' · y)) + P :=
        fun y Y => (card_le_card (hbadI y Y)).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_image_le.trans (hPle T' s)) _))
      have hH''H : ∀ a y, H'' a y → H a y := fun a y h => ((hH'' a y).mp h).1
      obtain ⟨τ', h1, h2, h3⟩ := hN (n := n) cl (F s) (home s) (Tails s) H'' hn hcard hdisj
        hcov hNm hdiag (hT s) (hstep s) (htail s)
        (fun a ha => by
          have e1 := hout (home s) a ha
          have e2 : (#((cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1)
              (home s))))).filter (H a ·)) : ℝ) ≤ #((cl (finRotate (n + 1) (finRotate (n + 1)
              (finRotate (n + 1) (home s))))).filter (H'' a ·)) + P := by
            exact_mod_cast hcO a _
          linarith)
        (fun y hy => by
          have e1 := hin (home s) y hy
          have e2 : (#((cl (finRotate (n + 1) (finRotate (n + 1) (home s)))).filter
              (H · y)) : ℝ) ≤ #((cl (finRotate (n + 1) (finRotate (n + 1) (home s)))).filter
              (H'' · y)) + P := by
            exact_mod_cast hcI y _
          linarith)
        (fun y hy y' hy' hne => le_trans (by
            exact_mod_cast card_le_card (fun a ha => by
              rw [mem_filter] at ha ⊢
              exact ⟨ha.1, hH''H _ _ ha.2.1, hH''H _ _ ha.2.2⟩))
          (hc1 (home s) y hy y' hy' hne))
        (fun a ha a' ha' hne => le_trans (by
            exact_mod_cast card_le_card (fun y hy => by
              rw [mem_filter] at hy ⊢
              exact ⟨hy.1, hH''H _ _ hy.2.1, hH''H _ _ hy.2.2⟩))
          (hc2 (home s) a ha a' ha' hne))
        (fun A hA B hB hAε hBε => by
          have e1 := hdens (home s) A hA B hB hAε hBε
          have e2 : (∑ y ∈ B, #(A.filter (H · y)) : ℕ) ≤
              (∑ y ∈ B, #(A.filter (H'' · y))) + #B * P := by
            calc (∑ y ∈ B, #(A.filter (H · y)) : ℕ)
                ≤ ∑ y ∈ B, (#(A.filter (H'' · y)) + P) := sum_le_sum fun y _ => hcI y A
              _ = (∑ y ∈ B, #(A.filter (H'' · y))) + #B * P := by
                rw [sum_add_distrib, sum_const, smul_eq_mul]
          have e3 := Nat.cast_le (α := ℝ) |>.mpr e2
          rw [Nat.cast_add, Nat.cast_mul] at e3
          linarith)
      refine ⟨Function.update τ s τ', fun s₁ hs₁ => ?_⟩
      rcases mem_insert.mp hs₁ with h | hs₁'
      · rw [h, Function.update_self]
        refine ⟨h1, h2, fun x hx => hH''H _ _ (h3 x hx), fun s' hs' hne hhome x hx => ?_⟩
        have hs'T : s' ∈ T' := (mem_insert.mp hs').resolve_left (Ne.symm hne)
        rw [Function.update_of_ne (Ne.symm hne)]
        exact fun e => ((hH'' x _).mp (h3 x hx)).2 s' hs'T hhome.symm e.symm
      · have hne : s₁ ≠ s := fun e => hs (e ▸ hs₁')
        obtain ⟨a1, a2, a3, a4⟩ := hτ s₁ hs₁'
        rw [Function.update_of_ne hne]
        refine ⟨a1, a2, a3, fun s' hs' hne' hhome x hx => ?_⟩
        by_cases hs's : s' = s
        · rw [hs's, Function.update_self]
          have hh : home s₁ = home s := hhome.trans (congrArg home hs's)
          have hx' : x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) := by
            rw [← hh]; exact hx
          exact ((hH'' x _).mp (h3 x hx')).2 s₁ hs₁' hh
        · rw [Function.update_of_ne hs's]
          exact a4 s' ((mem_insert.mp hs').resolve_left hs's) hne' hhome x hx
  obtain ⟨τ, hτ⟩ := key univ
  refine ⟨τ, fun s => (hτ s (mem_univ s)).1, fun s => (hτ s (mem_univ s)).2.1,
    fun s => (hτ s (mem_univ s)).2.2.1, fun s s' x hne hx hx' =>
      (hτ s (mem_univ s)).2.2.2 s' (mem_univ s') hne ?_ x hx⟩
  exact (finRotate (n + 1)).injective ((finRotate (n + 1)).injective (eq_of_mem_cl hdisj hx hx'))

omit [Fintype X] [DecidableEq X] in
theorem card_filter_split {Y : Finset X} {A B C : X → Prop} (hC : ∀ y, C y ↔ A y ∧ ¬ B y)
    (hBA : ∀ y, B y → A y) : #(Y.filter C) + #(Y.filter B) = #(Y.filter A) := by
  have e1 : Y.filter C = (Y.filter A).filter (fun y => ¬ B y) := by
    ext y; simp only [mem_filter, hC, and_assoc]
  have e2 : Y.filter B = (Y.filter A).filter B := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hBA y h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e1, e2, add_comm]
  exact card_filter_add_card_filter_not _

/-- The parameter conditions of `exists_cyclic_factors` in Lemma 5.4.1. -/
theorem cyclic_params {m P e₀ q δ Δ r₀ : ℕ} {μ ε' ρ p : ℝ} (hm : (256 : ℝ) ≤ m) (hμ : 0 ≤ μ)
    (hε'0 : 0 ≤ ε') (hμs : μ + ε' ≤ 1 / 1000) (hp : 0 < p)
    (hρm : (ε' + 2 * p) * m + 2 * P + 2 ≤ ρ * m / 8) (hρ8 : ρ ≤ 1 / 8) (he₀ : (e₀ : ℝ) ≤ m / 16)
    (hq : (q : ℝ) ≤ (1 - μ - ρ) * m)
    (hδ1 : (δ : ℝ) ≤ (1 - μ - ε' - 2 * p) * m) (hδ2 : (1 - μ - ε' - 2 * p) * m - 1 < δ)
    (hΔ1 : (1 - μ + ε') * m ≤ Δ) (hΔ2 : (Δ : ℝ) < (1 - μ + ε') * m + 1)
    (hr1 : (r₀ : ℝ) ≤ (1 - μ - ρ) * m) (hr2 : (1 - μ - ρ) * m - 1 < r₀) :
    m ≤ 2 * (δ - e₀ - 2 * P) ∧ q ≤ r₀ ∧ r₀ ≤ δ - 2 * P ∧ δ - 2 * P ≤ Δ ∧ r₀ ≤ m ∧
      (m - r₀) * (Δ - r₀) ≤ r₀ * (δ - 2 * P - r₀) := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hρ0 : 0 < ρ := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hm0.le]
  have hpm : 0 ≤ (ε' + 2 * p) * m := by positivity
  have hε'm : 0 ≤ ε' * m := by positivity
  have hpm' : 0 ≤ p * m := by positivity
  have hρmp : 0 ≤ ρ * m := by positivity
  have hμm0 : 0 ≤ μ * m := by positivity
  have hμm : μ * m ≤ m / 1000 := by
    have := mul_le_mul_of_nonneg_right (show μ ≤ 1 / 1000 by linarith) hm0.le
    linarith
  have hρm' : ρ * m ≤ m / 8 := by
    have := mul_le_mul_of_nonneg_right hρ8 hm0.le
    linarith
  -- `δ ≥ e₀ + 2P + m/2`
  have f1 : (m : ℝ) + 2 * (e₀ + 2 * P) ≤ 2 * δ := by linarith
  have f1' : m + 2 * (e₀ + 2 * P) ≤ 2 * δ := by exact_mod_cast f1
  have f2 : (q : ℝ) < r₀ + 1 := by linarith
  have f2' : q < r₀ + 1 := by exact_mod_cast f2
  have f3 : (r₀ : ℝ) + 2 * P + 1 ≤ δ := by linarith
  have f3' : r₀ + 2 * P + 1 ≤ δ := by exact_mod_cast f3
  have f4 : (δ : ℝ) ≤ Δ := by linarith
  have f4' : δ ≤ Δ := by exact_mod_cast f4
  have f5 : (r₀ : ℝ) ≤ m := by linarith
  have f5' : r₀ ≤ m := by exact_mod_cast f5
  refine ⟨by omega, by omega, by omega, by omega, f5', ?_⟩
  have hrΔ : r₀ ≤ Δ := by omega
  have e1 : ((m - r₀ : ℕ) : ℝ) = m - r₀ := Nat.cast_sub f5'
  have e2 : ((Δ - r₀ : ℕ) : ℝ) = Δ - r₀ := Nat.cast_sub hrΔ
  have e3 : ((δ - 2 * P - r₀ : ℕ) : ℝ) = δ - 2 * P - r₀ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  -- the real inequality
  have hu0 : (0 : ℝ) ≤ m - r₀ := by linarith
  have hu : (m : ℝ) - r₀ ≤ 13 / 100 * m := by linarith
  have hv0 : (0 : ℝ) ≤ Δ - r₀ := by
    have : (r₀ : ℝ) ≤ Δ := by exact_mod_cast hrΔ
    linarith
  have hv : (Δ : ℝ) - r₀ ≤ 9 / 8 * (ρ * m) := by linarith
  have hr : 87 / 100 * (m : ℝ) ≤ r₀ := by linarith
  have hw : 7 / 8 * (ρ * m) ≤ (δ : ℝ) - 2 * P - r₀ := by linarith
  have k1 := mul_le_mul hu hv hv0 (by positivity)
  have k2 := mul_le_mul hr hw (by positivity) (Nat.cast_nonneg r₀)
  have hR : ((m : ℝ) - r₀) * (Δ - r₀) ≤ r₀ * (δ - 2 * P - r₀) := by
    have := mul_pos hρ0 (mul_pos hm0 hm0)
    nlinarith
  have : (((m - r₀) * (Δ - r₀) : ℕ) : ℝ) ≤ ((r₀ * (δ - 2 * P - r₀) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, e1, e2, e3]
    exact hR
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- **Lemma 5.4.1** (Hamilton cycles extending balanced path sequences in a cyclic system). -/
theorem exists_cyclic_hamilton (n : ℕ) (hn : 4 ≤ n + 1) (p ε : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) (hε : 0 < ε) (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] (m q P e₀ : ℕ) (μ ε' ρ : ℝ)
      (cl : Fin (n + 1) → Finset X) (G : X → X → Prop) (PS : Fin q → Finset (X × X))
      (home : Fin q → Fin (n + 1)),
      N ≤ m → (∀ t, #(cl t) = m) → (Pairwise fun a b => Disjoint (cl a) (cl b)) →
      (∀ x, ∃ t, x ∈ cl t) →
      (∀ x y, G x y → ∃ t, x ∈ cl t ∧ y ∈ cl (finRotate (n + 1) t)) →
      (∀ t, ∀ x ∈ cl t, (1 - μ - ε') * m ≤ (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ∧
        (#((cl (finRotate (n + 1) t)).filter (G x ·)) : ℝ) ≤ (1 - μ + ε') * m) →
      (∀ t, ∀ y ∈ cl (finRotate (n + 1) t), (1 - μ - ε') * m ≤ (#((cl t).filter (G · y)) : ℝ) ∧
        (#((cl t).filter (G · y)) : ℝ) ≤ (1 - μ + ε') * m) →
      IsCyclicPS cl PS home → (∀ s t, #((PS s).filter (·.2 ∈ cl t)) ≤ e₀) →
      (∀ i, #(univ.filter fun s => home s = i) ≤ P) →
      0 ≤ μ → 0 ≤ ε' → μ + ε' ≤ ε ^ 2 / 4 → (P : ℝ) ≤ ε ^ 2 * p * m / 4 →
      (e₀ : ℝ) ≤ m / 16 → ε' + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (q : ℝ) ≤ (1 - μ - ρ) * m → 256 / p ^ 2 ≤ m →
      ∃ τ : Fin q → Equiv.Perm X, (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s, ∀ a ∈ PS s, τ s a.1 = a.2) ∧
        (∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → G x (τ s x)) ∧
        (∀ s s' x, s ≠ s' → (∀ a ∈ PS s, a.1 ≠ x) → (∀ a ∈ PS s', a.1 ≠ x) →
          τ s x ≠ τ s' x) := by
  set η : ℝ := p ^ 2 * ε ^ 3 / (16 * ((n + 1 : ℕ) : ℝ) ^ 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_arc_sample_tracking_codegrees.{u} η hη0
  obtain ⟨N₂, hN₂⟩ := exists_merge_all.{u} n hn p ε hp (by linarith) hε hε'
  refine ⟨max N₁ N₂, ?_⟩
  intro X _ _ m q P e₀ μ ε' ρ cl G PS home hNm hcard hdisj hcov hG hGout hGin hPS he₀ hP hμ
    hε'0 hμε hPε he₀m hρ hρ8 hq hm
  set nx := finRotate (n + 1) with hnx
  have hcardX := card_univ_of_partition hcard hdisj hcov
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hp2 : p ^ 2 ≤ 1 / 256 := by nlinarith
  have hm1 : (256 : ℝ) ≤ m := by
    have : 256 ≤ 256 / p ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hε1 : ε ≤ 1 := by linarith
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε1
  -- the sample
  obtain ⟨H, hHG, hHin, hHout, hHrect, hHcI, hHcO⟩ := hN₁ (⟨G⟩ : Digraph X) p hp.le
    (by linarith) (by rw [hcardX]; exact (le_max_left _ _).trans (hNm.trans
      (Nat.le_mul_of_pos_left m (by omega))))
  set err1 : ℝ := p ^ 2 * ε ^ 3 * m / 16 with herr1
  have herr1' : η * (Fintype.card X : ℝ) ≤ err1 := by
    rw [hcardX, hη, herr1]
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have h0 : 0 ≤ p ^ 2 * ε ^ 3 * (m : ℝ) := by positivity
    nlinarith
  have herr2 : η * (Fintype.card X : ℝ) ^ 2 = p ^ 2 * ε ^ 3 * m ^ 2 / 16 := by
    rw [hcardX, hη]
    push_cast
    field_simp
  have hHGrel : ∀ x y, H.Adj x y → G x y := fun x y h => hHG h
  -- degrees of `H`
  have hHout_cl : ∀ t, ∀ x ∈ cl t, (outDegree H x : ℝ) = #((cl (nx t)).filter (H.Adj x ·)) := by
    intro t x hx
    unfold outDegree
    rw [filter_univ_eq_cl hdisj hHGrel hG hx]
  have hHin_cl : ∀ t, ∀ y ∈ cl (nx t), (inDegree H y : ℝ) = #((cl t).filter (H.Adj · y)) := by
    intro t y hy
    unfold inDegree inNeighbours
    rw [filter_univ_eq_cl' hdisj hHGrel hG hy]
  have hGout_cl : ∀ t, ∀ x ∈ cl t,
      (outDegree (⟨G⟩ : Digraph X) x : ℝ) = #((cl (nx t)).filter (G x ·)) := by
    intro t x hx
    unfold outDegree
    rw [filter_univ_eq_cl hdisj (fun x y h => h) hG hx]
  have hGin_cl : ∀ t, ∀ y ∈ cl (nx t),
      (inDegree (⟨G⟩ : Digraph X) y : ℝ) = #((cl t).filter (G · y)) := by
    intro t y hy
    unfold inDegree inNeighbours
    rw [filter_univ_eq_cl' hdisj (fun x y h => h) hG hy]
  -- cluster facts
  have hsucc : ∀ x y t, x ∈ cl t → G x y → y ∈ cl (nx t) := by
    intro x y t hx hxy
    obtain ⟨t', h1, h2⟩ := hG x y hxy
    rw [eq_of_mem_cl hdisj hx h1]
    exact h2
  have hpred : ∀ x y t, y ∈ cl (nx t) → G x y → x ∈ cl t := by
    intro x y t hy hxy
    obtain ⟨t', h1, h2⟩ := hG x y hxy
    rw [nx.injective (eq_of_mem_cl hdisj hy h2)]
    exact h1
  -- small quantities
  have hε2 : ε ^ 2 ≤ 1 / 1000000 := by nlinarith
  have hμs : μ + ε' ≤ 1 / 1000000 := by linarith
  have hpm : 0 ≤ p * m := by positivity
  have hρm : (ε' + 2 * p) * m + 2 * P + 2 ≤ ρ * m / 8 := by
    have h := mul_le_mul_of_nonneg_right hρ hm0.le
    rw [add_mul, div_mul_cancel₀ _ hm0.ne'] at h
    linarith
  have he3 : ε ^ 3 ≤ ε := by
    have := pow_le_pow_of_le_one hε.le hε1 (by norm_num : 1 ≤ 3)
    simpa using this
  have herr1p : err1 ≤ p * m / 100000 := by
    have h1 : p * ε ^ 3 ≤ 1 / 10240 :=
      (mul_le_of_le_one_left (by positivity) (by linarith)).trans (he3.trans hε')
    have h2 := mul_le_mul_of_nonneg_left h1 hpm
    have h3 : err1 = p * m * (p * ε ^ 3) / 16 := by rw [herr1]; ring
    rw [h3]
    linarith
  have herr1q : err1 ≤ p ^ 2 * m := by
    have h2 := mul_le_mul_of_nonneg_left hε3 (by positivity : (0 : ℝ) ≤ p ^ 2 * m)
    have h3 : err1 = p ^ 2 * m * ε ^ 3 / 16 := by rw [herr1]; ring
    rw [h3]
    have : 0 ≤ p ^ 2 * m * ε ^ 3 := by positivity
    linarith
  have hPs : (P : ℝ) ≤ p * m / 100000 := by
    have h2 := mul_le_mul_of_nonneg_left hε2 hpm
    have h3 : ε ^ 2 * p * m / 4 = p * m * ε ^ 2 / 4 := by ring
    have : 0 ≤ p * m * ε ^ 2 := by positivity
    linarith
  -- degree bounds of `H`
  have hHo : ∀ t, ∀ x ∈ cl t,
      p * ((1 - μ - ε') * m) - err1 ≤ (#((cl (nx t)).filter (H.Adj x ·)) : ℝ) ∧
      (#((cl (nx t)).filter (H.Adj x ·)) : ℝ) ≤ p * ((1 - μ + ε') * m) + err1 := by
    intro t x hx
    have h1 := hHout x
    rw [hHout_cl t x hx, hGout_cl t x hx, abs_lt] at h1
    obtain ⟨g1, g2⟩ := hGout t x hx
    have k1 := mul_le_mul_of_nonneg_left g1 hp.le
    have k2 := mul_le_mul_of_nonneg_left g2 hp.le
    constructor <;> linarith [h1.1, h1.2]
  have hHi : ∀ t, ∀ y ∈ cl (nx t),
      p * ((1 - μ - ε') * m) - err1 ≤ (#((cl t).filter (H.Adj · y)) : ℝ) ∧
      (#((cl t).filter (H.Adj · y)) : ℝ) ≤ p * ((1 - μ + ε') * m) + err1 := by
    intro t y hy
    have h1 := hHin y
    rw [hHin_cl t y hy, hGin_cl t y hy, abs_lt] at h1
    obtain ⟨g1, g2⟩ := hGin t y hy
    have k1 := mul_le_mul_of_nonneg_left g1 hp.le
    have k2 := mul_le_mul_of_nonneg_left g2 hp.le
    constructor <;> linarith [h1.1, h1.2]
  have hlo : p * ((1 - 1 / 1000000) * m) ≤ p * ((1 - μ - ε') * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le) hp.le
  have hhi : p * ((1 - μ + ε') * m) ≤ p * ((1 + 1 / 1000000) * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hm0.le) hp.le
  -- the remaining digraph `G - H`
  obtain ⟨R, hR⟩ : ∃ R : X → X → Prop, ∀ x y, R x y ↔ G x y ∧ ¬ H.Adj x y :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hRG : ∀ x y, R x y → G x y := fun x y h => ((hR x y).mp h).1
  have hRo : ∀ t, ∀ x ∈ cl t, (#((cl (nx t)).filter (R x ·)) : ℝ) =
      #((cl (nx t)).filter (G x ·)) - #((cl (nx t)).filter (H.Adj x ·)) := by
    intro t x hx
    have := card_filter_split (Y := cl (nx t)) (fun y => hR x y) (fun y h => hHGrel x y h)
    rw [← this]; push_cast; ring
  have hRi : ∀ t, ∀ y ∈ cl (nx t), (#((cl t).filter (R · y)) : ℝ) =
      #((cl t).filter (G · y)) - #((cl t).filter (H.Adj · y)) := by
    intro t y hy
    have := card_filter_split (Y := cl t) (fun x => hR x y) (fun x h => hHGrel x y h)
    rw [← this]; push_cast; ring
  -- the parameters of the 1-factors
  have hδ0 : 0 ≤ (1 - μ - ε' - 2 * p) * (m : ℝ) := by
    have : 0 ≤ 1 - μ - ε' - 2 * p := by linarith
    positivity
  obtain ⟨δ, hδ1, hδ2⟩ : ∃ δ : ℕ, (δ : ℝ) ≤ (1 - μ - ε' - 2 * p) * m ∧
      (1 - μ - ε' - 2 * p) * m - 1 < δ :=
    ⟨_, Nat.floor_le hδ0, by linarith [Nat.lt_floor_add_one ((1 - μ - ε' - 2 * p) * (m : ℝ))]⟩
  have hΔ0 : 0 ≤ (1 - μ + ε') * (m : ℝ) := by
    have : 0 ≤ 1 - μ + ε' := by linarith
    positivity
  obtain ⟨Δ, hΔ1, hΔ2⟩ : ∃ Δ : ℕ, (1 - μ + ε') * m ≤ Δ ∧ (Δ : ℝ) < (1 - μ + ε') * m + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one hΔ0⟩
  have hr0 : 0 ≤ (1 - μ - ρ) * (m : ℝ) := by
    have : 0 ≤ 1 - μ - ρ := by linarith
    positivity
  obtain ⟨r₀, hr1, hr2⟩ : ∃ r₀ : ℕ, (r₀ : ℝ) ≤ (1 - μ - ρ) * m ∧ (1 - μ - ρ) * m - 1 < r₀ :=
    ⟨_, Nat.floor_le hr0, by linarith [Nat.lt_floor_add_one ((1 - μ - ρ) * (m : ℝ))]⟩
  obtain ⟨hsize, hqr, hrδ, hδΔ, hrm, hkey⟩ := cyclic_params (P := P) (e₀ := e₀) (q := q) hm1 hμ
    hε'0 (by linarith) hp hρm hρ8 he₀m hq hδ1 hδ2 hΔ1 hΔ2 hr1 hr2
  have hδU : ∀ t, ∀ u ∈ cl t, δ ≤ #((cl (nx t)).filter (R u ·)) := by
    intro t u hu
    have h1 := hRo t u hu
    have h2 := (hGout t u hu).1
    have h3 := (hHo t u hu).2
    have : (δ : ℝ) ≤ #((cl (nx t)).filter (R u ·)) := by linarith
    exact_mod_cast this
  have hδW : ∀ t, ∀ w ∈ cl (nx t), δ ≤ #((cl t).filter (R · w)) := by
    intro t w hw
    have h1 := hRi t w hw
    have h2 := (hGin t w hw).1
    have h3 := (hHi t w hw).2
    have : (δ : ℝ) ≤ #((cl t).filter (R · w)) := by linarith
    exact_mod_cast this
  have hΔW : ∀ t, ∀ w ∈ cl (nx t), #((cl t).filter (R · w)) ≤ Δ := by
    intro t w hw
    have h1 : #((cl t).filter (R · w)) ≤ #((cl t).filter (G · w)) :=
      card_le_card (fun x hx => by
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, hRG x w hx.2⟩)
    have h2 := (hGin t w hw).2
    have : (#((cl t).filter (G · w)) : ℝ) ≤ Δ := by linarith
    have : #((cl t).filter (G · w)) ≤ Δ := by exact_mod_cast this
    omega
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_cyclic_factors cl hcard hdisj hcov R hδU hδW hΔW PS home
    hPS he₀ hP hsize hqr hrδ hδΔ hrm hkey
  -- merging
  have hnt : ∀ s x, x ∉ (PS s).image Prod.fst → ∀ a ∈ PS s, a.1 ≠ x :=
    fun s x hx a ha he => hx (mem_image.mpr ⟨a, ha, he⟩)
  have hnt' : ∀ s x, (∀ a ∈ PS s, a.1 ≠ x) → x ∉ (PS s).image Prod.fst := by
    intro s x h hx
    obtain ⟨a, ha, he⟩ := mem_image.mp hx
    exact h a ha he
  have hcodG : ∀ t, ∀ y ∈ cl (nx t), ∀ y',
      (commonInNeighbours (⟨G⟩ : Digraph X) y y' : ℝ) ≤ m := by
    intro t y hy y'
    have : commonInNeighbours (⟨G⟩ : Digraph X) y y' ≤ #(cl t) := by
      unfold commonInNeighbours
      exact card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        exact hpred u y t hy hu.1)
    rw [hcard] at this
    exact_mod_cast this
  have hcodG' : ∀ t, ∀ a ∈ cl t, ∀ a',
      (commonInNeighbours (reverseArcs (⟨G⟩ : Digraph X)) a a' : ℝ) ≤ m := by
    intro t a ha a'
    have : commonInNeighbours (reverseArcs (⟨G⟩ : Digraph X)) a a' ≤ #(cl (nx t)) := by
      unfold commonInNeighbours
      exact card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu
        exact hsucc a u t ha hu.1)
    rw [hcard] at this
    exact_mod_cast this
  have h4p : (p / (1 / 2)) ^ 2 * (m : ℝ) = 4 * (p ^ 2 * m) := by ring
  have hp2m : 0 ≤ p ^ 2 * (m : ℝ) := by positivity
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := hN₂ m q P cl F (fun s => (PS s).image Prod.fst) home H.Adj
    ((le_max_right _ _).trans hNm)
    (by
      have h1 : 256 ≤ p ^ 2 * m := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < p ^ 2)).mp hm
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
      nlinarith)
    hcard hdisj hcov hP
    (fun s x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact hPS.tail_mem s a ha)
    (fun s x t hx hxt => (hF2 s x (hnt s x hx) t hxt).2)
    (fun s x hx => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      rw [hF1 s a ha]
      refine ⟨hPS.head_mem s a ha, fun hb => ?_⟩
      obtain ⟨b, hb, he⟩ := mem_image.mp hb
      by_cases hab : a = b
      · subst hab
        exact hPS.loop s a ha he
      · exact (hPS.matching s a ha b hb hab).2.2.1 he.symm)
    (fun i a ha => by
      have := (hHo _ a ha).1
      linarith)
    (fun i y hy => by
      have := (hHi _ y hy).1
      linarith)
    (fun i y hy y' hy' hne => by
      have k1 : (#((cl (nx (nx i))).filter fun a => H.Adj a y ∧ H.Adj a y') : ℝ) ≤
          commonInNeighbours H y y' := by
        unfold commonInNeighbours
        exact_mod_cast card_le_card (fun u hu => by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact hu.2)
      have k2 := hHcI y y' hne
      rw [abs_lt] at k2
      have k3 := mul_le_mul_of_nonneg_left (hcodG _ y hy y') (sq_nonneg p)
      rw [h4p]
      linarith [k2.2])
    (fun i a ha a' ha' hne => by
      have k1 : (#((cl (nx (nx (nx i)))).filter fun y => H.Adj a y ∧ H.Adj a' y) : ℝ) ≤
          commonInNeighbours (reverseArcs H) a a' := by
        unfold commonInNeighbours
        exact_mod_cast card_le_card (fun u hu => by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact hu.2)
      have k2 := hHcO a a' hne
      rw [abs_lt] at k2
      have k3 := mul_le_mul_of_nonneg_left (hcodG' _ a ha a') (sq_nonneg p)
      rw [h4p]
      linarith [k2.2])
    (fun i A hA B hB hAε hBε => by
      have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
      have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
      have perY : ∀ y ∈ cl (nx (nx (nx i))),
          (#A : ℝ) - (μ + ε') * m ≤ (inNeighbours (⟨G⟩ : Digraph X) A y : ℝ) := by
        intro y hy
        have h1 := (hGin _ y hy).1
        have h2 : #((cl (nx (nx i))).filter (G · y)) ≤
            inNeighbours (⟨G⟩ : Digraph X) A y + #(cl (nx (nx i)) \ A) := by
          unfold inNeighbours
          refine (card_le_card (fun u hu => ?_)).trans (card_union_le _ _)
          rw [mem_filter] at hu
          by_cases huA : u ∈ A
          · exact mem_union_left _ (mem_filter.mpr ⟨huA, hu.2⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hu.1, huA⟩)
        have h3 := card_sdiff_add_card_eq_card hA
        rw [hcard] at h3
        have h2' : (#((cl (nx (nx i))).filter (G · y)) : ℝ) ≤
            inNeighbours (⟨G⟩ : Digraph X) A y + #(cl (nx (nx i)) \ A) := by exact_mod_cast h2
        have h3' : (#(cl (nx (nx i)) \ A) : ℝ) + #A = m := by exact_mod_cast h3
        linarith
      have hincG : (#B : ℝ) * (#A - (μ + ε') * m) ≤ incidences (⟨G⟩ : Digraph X) A B := by
        unfold incidences
        push_cast
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun y hy => perY y (hB hy)
      have hincH : incidences H A B = ∑ y ∈ B, #(A.filter (H.Adj · y)) := rfl
      have k0 := hHrect A B
      rw [abs_lt, herr2, hincH] at k0
      have ki := mul_le_mul_of_nonneg_left hincG hp.le
      have k1 : (μ + ε') * m * #B ≤ ε ^ 2 / 4 * m * #B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμε hm0.le) hB0
      have k2 : ε * m * #B ≤ #A * #B := mul_le_mul_of_nonneg_right hAε hB0
      have k3 : ε * m * (ε * m) ≤ #A * #B := mul_le_mul hAε hBε (by positivity) hA0
      have hpε : 0 ≤ p * ε := by positivity
      have k1' := mul_le_mul_of_nonneg_left k1 hp.le
      have k2' := mul_le_mul_of_nonneg_left k2 hpε
      have k3' := mul_le_mul_of_nonneg_left k3 hpε
      have kP := mul_le_mul_of_nonneg_right hPε hB0
      have kp : p ^ 2 * ε ^ 3 * m ^ 2 ≤ p * ε ^ 3 * m ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
          (by positivity)
      linarith [k0.1, mul_nonneg hpε (mul_nonneg hA0 hB0)])
  refine ⟨τ, hτ1, fun s a ha => ?_, fun s x hx => ?_, fun s s' x hne hx hx' => ?_⟩
  · have hnot := not_mem_cl_add_two hn hdisj (hPS.tail_mem s a ha)
    rw [hτ2 s a.1 hnot, hF1 s a ha]
  · obtain ⟨t, ht⟩ := hcov x
    by_cases hxS : x ∈ cl (nx (nx (home s)))
    · exact hHGrel _ _ (hτ3 s x hxS)
    · rw [hτ2 s x hxS]
      exact hRG _ _ (hF2 s x hx t ht).1
  · obtain ⟨t, ht⟩ := hcov x
    by_cases hxS : x ∈ cl (nx (nx (home s))) <;> by_cases hxS' : x ∈ cl (nx (nx (home s')))
    · exact hτ4 s s' x hne hxS hxS'
    · rw [hτ2 s' x hxS']
      intro he
      have h1 := hτ3 s x hxS
      rw [he] at h1
      exact ((hR _ _).mp (hF2 s' x hx' t ht).1).2 h1
    · rw [hτ2 s x hxS]
      intro he
      have h1 := hτ3 s' x hxS'
      rw [← he] at h1
      exact ((hR _ _).mp (hF2 s x hx t ht).1).2 h1
    · rw [hτ2 s x hxS, hτ2 s' x hxS']
      exact hF3 s s' x hne hx hx'

end CKLOT
