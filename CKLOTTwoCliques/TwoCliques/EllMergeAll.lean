/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllMergeStep
public import CKLOTTwoCliques.TwoCliques.CyclicHamilton

/-!
# Merging all the 1-factors into Hamilton cycles visiting prescribed tails in order

`exists_ordered_merge_all`: `exists_merge_all` (Lemma 5.4.6) where every merging step is the
ordered one (`exists_ordered_merge_step`, Lemma 5.4.5 in the same pair), so that the `s`-th
Hamilton cycle visits the prescribed tails `L s` of its path sequence in the order of `L s`.
Same reserve hypotheses as `exists_merge_all`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*} [Fintype X] [DecidableEq X]

open OverfullWork.DirectedRobustExpansion in
/-- **Merging all the 1-factors, in order** (Lemmas 5.4.5 and 5.4.6): the factor `F s` (home `i`) is merged into a
Hamilton cycle through the pair `V_{i+2} → V_{i+3}`, one factor after the other, each time using
only arcs of the reserve `H` not used by the factors with the same home merged before. The
hypotheses on `H` leave room `P` for the arcs used before. The `s`-th Hamilton cycle visits the
prescribed tails `L s` in their order. -/
theorem exists_ordered_merge_all (n : ℕ) (hn : 4 ≤ n + 1) (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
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
      ∀ L : Fin q → List X, (∀ s, (L s).Nodup) → (∀ s, ∀ t ∈ L s, t ∈ Tails s) →
        (∀ s, ((L s).length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * m) →
      ∃ τ : Fin q → Equiv.Perm X, ∃ T' : Fin q → List X,
        (∀ s, (T' s).Nodup ∧ (∀ v, v ∈ T' s) ∧ CycChain (fun u w => τ s u = w) (T' s) ∧
          (L s).Sublist (T' s)) ∧
        (∀ s x y, (τ s).SameCycle x y) ∧
        (∀ s x, x ∉ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) → τ s x = F s x) ∧
        (∀ s, ∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), H x (τ s x)) ∧
        (∀ s s' x, s ≠ s' → x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) →
          x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s'))) → τ s x ≠ τ s' x) := by
  obtain ⟨N, hN⟩ := exists_ordered_merge_step.{u} p ε hp hp1 hε hε'
  refine ⟨N, ?_⟩
  intro X _ _ m q P cl F Tails home H hNm hdiag hcard hdisj hcov hP hT hstep htail hout hin
    hc1 hc2 hdens L hLnd hLT hLlen
  have hPle : ∀ (T' : Finset (Fin q)) s, #(T'.filter fun s' => home s' = home s) ≤ P :=
    fun T' s => (card_le_card (filter_subset_filter _ (subset_univ T'))).trans (hP (home s))
  have key : ∀ T' : Finset (Fin q), ∃ τ : Fin q → Equiv.Perm X, ∃ Tl : Fin q → List X, ∀ s ∈ T',
      ((Tl s).Nodup ∧ (∀ v, v ∈ Tl s) ∧ CycChain (fun u w => τ s u = w) (Tl s) ∧
        (L s).Sublist (Tl s)) ∧
      (∀ x y, (τ s).SameCycle x y) ∧
      (∀ x, x ∉ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) → τ s x = F s x) ∧
      (∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), H x (τ s x)) ∧
      (∀ s' ∈ T', s ≠ s' → home s = home s' →
        ∀ x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))), τ s x ≠ τ s' x) := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, fun _ => [], by simp⟩
    | insert s T' hs ih =>
      obtain ⟨τ, Tl, hτ⟩ := ih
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
      obtain ⟨τ', h1, h2, h3, Ts, hTs⟩ := hN (n := n) cl (F s) (home s) (Tails s) H'' hn hcard hdisj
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
        (L s) (hLnd s) (hLT s) (hLlen s)
      refine ⟨Function.update τ s τ', Function.update Tl s Ts, fun s₁ hs₁ => ?_⟩
      rcases mem_insert.mp hs₁ with h | hs₁'
      · rw [h, Function.update_self, Function.update_self]
        refine ⟨hTs, h1, h2, fun x hx => hH''H _ _ (h3 x hx), fun s' hs' hne hhome x hx => ?_⟩
        have hs'T : s' ∈ T' := (mem_insert.mp hs').resolve_left (Ne.symm hne)
        rw [Function.update_of_ne (Ne.symm hne)]
        exact fun e => ((hH'' x _).mp (h3 x hx)).2 s' hs'T hhome.symm e.symm
      · have hne : s₁ ≠ s := fun e => hs (e ▸ hs₁')
        obtain ⟨a0, a1, a2, a3, a4⟩ := hτ s₁ hs₁'
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        refine ⟨a0, a1, a2, a3, fun s' hs' hne' hhome x hx => ?_⟩
        by_cases hs's : s' = s
        · rw [hs's, Function.update_self]
          have hh : home s₁ = home s := hhome.trans (congrArg home hs's)
          have hx' : x ∈ cl (finRotate (n + 1) (finRotate (n + 1) (home s))) := by
            rw [← hh]; exact hx
          exact ((hH'' x _).mp (h3 x hx')).2 s₁ hs₁' hh
        · rw [Function.update_of_ne hs's]
          exact a4 s' ((mem_insert.mp hs').resolve_left hs's) hne' hhome x hx
  obtain ⟨τ, Tl, hτ⟩ := key univ
  refine ⟨τ, Tl, fun s => (hτ s (mem_univ s)).1, fun s => (hτ s (mem_univ s)).2.1,
    fun s => (hτ s (mem_univ s)).2.2.1,
    fun s => (hτ s (mem_univ s)).2.2.2.1, fun s s' x hne hx hx' =>
      (hτ s (mem_univ s)).2.2.2.2 s' (mem_univ s') hne ?_ x hx⟩
  exact (finRotate (n + 1)).injective ((finRotate (n + 1)).injective (eq_of_mem_cl hdisj hx hx'))

end CKLOT
