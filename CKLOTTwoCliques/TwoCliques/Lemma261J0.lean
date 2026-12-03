/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Lemma261Basic

/-!
# Lemma 2.6.1: the perfect matching `J₀`

`exists_J0`: in a `D`-regular graph with `D ≥ n - 2⌊n/4⌋ - 1` and a partition `A' = A₀ ∪ A`,
`B' = B₀ ∪ B` as in an `(ε₀, K)`-framework with `Δ(G[A', B']) ≤ D/2`, there is an involution
`j₀` which is the identity if `D` is even and a perfect matching of `G` if `D` is odd, with
`e_{J₀}(A', B') = 1` if `|A'|` is odd and `0` if `|A'|` is even, whose `A'B'`-edge avoids `w₁`, `w₂`,
and which contains `w₁w₂` if it is an edge of `G[A'] + G[B']` (properties (i) and (i') of the
memoir). The numerical hypotheses are stated with an integer `c ≥ ε₀ n`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem even_card_of_odd_regular (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) (hD : Odd D) : Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg, sum_const, card_univ, smul_eq_mul] at h
  have he : Even (Fintype.card V * D) := ⟨#G.edgeFinset, by omega⟩
  rcases Nat.even_mul.mp he with h1 | h1
  · exact h1
  · exact absurd hD (Nat.not_odd_iff_even.mpr h1)

/-- The side conditions of `exists_side_mate` from the framework bounds. -/
theorem side_bounds (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (hreg : ∀ v, G.degree v = D) {S S₀ T : Finset V} (hSS₀ : Disjoint S₀ S)
    (hT : (S₀ ∪ S)ᶜ = T) (c : ℕ) (hS₀c : #S₀ ≤ c)
    (hfew : ∀ v ∈ S, neighboursIn G T v < c)
    (hΔ : ∀ v ∈ S₀ ∪ S, 2 * neighboursIn G T v ≤ D)
    (hDc : 4 * c + 6 ≤ D) (hSD : #S ≤ D + 1)
    (hSc : 33 * c + 38 ≤ 2 * #S + c) :
    (∀ v ∈ S₀, #S₀ + 3 ≤ neighboursIn G S v) ∧
      (∀ v ∈ S, 4 * (#S - neighboursIn G S v) + 8 * #S₀ + 19 ≤ #S) := by
  have hsplit : ∀ v, neighboursIn G (S₀ ∪ S) v = neighboursIn G S₀ v + neighboursIn G S v :=
    neighboursIn_union_disj G hSS₀
  have hdeg : ∀ v, D = neighboursIn G (S₀ ∪ S) v + neighboursIn G T v := by
    intro v; rw [← hreg v, degree_eq_add G (S₀ ∪ S) v, hT]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have h1 := hΔ v (mem_union_left _ hv)
    have h2 := hdeg v
    have h3 := hsplit v
    have h4 := DenseHamDecomp.neighboursIn_le_card G S₀ v
    omega
  · have h1 := hfew v hv
    have h2 := hdeg v
    have h3 := hsplit v
    have h4 := DenseHamDecomp.neighboursIn_le_card G S₀ v
    omega

/-- **The perfect matching `J₀` of Lemma 2.6.1** (properties (i) and (i')). -/
theorem exists_J0 (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    {A A₀ B B₀ : Finset V} (hAA₀ : Disjoint A₀ A) (hBB₀ : Disjoint B₀ B)
    (hcompl : (A₀ ∪ A)ᶜ = B₀ ∪ B) (hcard : #A = #B) (c : ℕ) (hV0 : #A₀ + #B₀ ≤ c)
    (hfewA : ∀ v ∈ A, neighboursIn G (B₀ ∪ B) v < c)
    (hfewB : ∀ v ∈ B, neighboursIn G (A₀ ∪ A) v < c)
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D)
    {w₁ w₂ : V} (hw : w₁ ≠ w₂) (hn : 33 * c + 38 ≤ Fintype.card V) (hDc : 4 * c + 6 ≤ D) :
    ∃ j₀ : V → V, (∀ v, j₀ (j₀ v) = v) ∧ (Even D → ∀ v, j₀ v = v) ∧
      (Odd D → ∀ v, j₀ v ≠ v ∧ G.Adj v (j₀ v)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => j₀ p.1 = p.2) =
        (if Odd D ∧ Odd #(A₀ ∪ A) then 1 else 0) ∧
      (∀ p ∈ pairs G (A₀ ∪ A) (B₀ ∪ B), j₀ p.1 = p.2 →
        p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) ∧
      (Odd D → G.Adj w₁ w₂ → ((w₁ ∈ A₀ ∪ A ∧ w₂ ∈ A₀ ∪ A) ∨ (w₁ ∈ B₀ ∪ B ∧ w₂ ∈ B₀ ∪ B)) →
        j₀ w₁ = w₂) := by
  set A' := A₀ ∪ A with hA'
  set B' := B₀ ∪ B with hB'
  set P := pairs G A' B' with hP
  set n := Fintype.card V with hn_def
  have hAB' : Disjoint A' B' := by rw [← hcompl]; exact disjoint_compl_right
  have hBc : B'ᶜ = A' := by rw [← hcompl, compl_compl]
  have hsides : ∀ v, v ∈ A' ∨ v ∈ B' := fun v => by
    by_cases h : v ∈ A'
    · exact .inl h
    · exact .inr (by rw [← hcompl]; exact mem_compl.mpr h)
  have hcardAB : #A' + #B' = n := by
    rw [← hcompl]; exact card_add_card_compl A'
  have hcA : #A' = #A₀ + #A := card_union_of_disjoint hAA₀
  have hcB : #B' = #B₀ + #B := card_union_of_disjoint hBB₀
  have h2D : n ≤ 2 * D + 2 := by omega
  -- the side bounds
  have hΔA : ∀ v ∈ A₀ ∪ A, 2 * neighboursIn G B' v ≤ D := fun v hv => by
    rw [← edeg_pairs_left G hAB' hv]; exact hΔ v
  have hΔB : ∀ v ∈ B₀ ∪ B, 2 * neighboursIn G A' v ≤ D := fun v hv => by
    rw [← edeg_pairs_right G hAB' hv]; exact hΔ v
  obtain ⟨hpA, hrA⟩ := side_bounds G hreg hAA₀ hcompl c (by omega) hfewA hΔA hDc (by omega)
    (by omega)
  obtain ⟨hpB, hrB⟩ := side_bounds G hreg hBB₀ hBc c (by omega) hfewB hΔB hDc (by omega)
    (by omega)
  rcases Nat.even_or_odd D with hDe | hDo
  · -- `D` even: `J₀` is empty
    refine ⟨id, fun v => rfl, fun _ v => rfl, fun h => absurd h (Nat.not_odd_iff_even.mpr hDe),
      ?_, ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hDe)⟩
    · rw [if_neg (fun h => Nat.not_odd_iff_even.mpr hDe h.1), card_eq_zero,
        filter_eq_empty_iff]
      intro p hp h
      rw [hP, mem_pairs_iff] at hp
      have h' : p.1 = p.2 := h
      rw [h'] at hp
      exact G.irrefl hp.2.2
    · intro p hp h
      rw [hP, mem_pairs_iff] at hp
      have h' : p.1 = p.2 := h
      rw [h'] at hp
      exact (G.irrefl hp.2.2).elim
  · -- `D` odd
    have hne := even_card_of_odd_regular G hreg hDo
    rw [← hn_def] at hne
    -- the sets `X_A`, `X_B` and the edge `ab`
    obtain ⟨XA, XB, a, b, hXA, hXB, hXAc, hXBc, hXAe, hXBe, hwA, hwB, hodd, heven⟩ :
        ∃ XA XB : Finset V, ∃ a b : V, XA ⊆ A' ∧ XB ⊆ B' ∧ #(A' \ XA) ≤ 1 ∧ #(B' \ XB) ≤ 1 ∧
          Even #XA ∧ Even #XB ∧ (∀ w ∈ A', w = w₁ ∨ w = w₂ → w ∈ XA) ∧
          (∀ w ∈ B', w = w₁ ∨ w = w₂ → w ∈ XB) ∧
          (Odd #A' → a ∈ A' ∧ b ∈ B' ∧ a ∉ XA ∧ b ∉ XB ∧ G.Adj a b ∧ a ≠ w₁ ∧ a ≠ w₂ ∧
            b ≠ w₁ ∧ b ≠ w₂ ∧ ∀ v, v ∉ XA → v ∉ XB → v = a ∨ v = b) ∧
          (¬ Odd #A' → XA = A' ∧ XB = B') := by
      by_cases hAo : Odd #A'
      · -- an `A'B'`-edge avoiding `w₁, w₂`
        have hA'ne : A'.Nonempty := card_pos.mp (by obtain ⟨k, hk⟩ := hAo; omega)
        have hB'ne : A'ᶜ.Nonempty := by
          rw [hcompl]; exact card_pos.mp (by obtain ⟨k, hk⟩ := hAo; omega)
        have he : D ≤ #P := by
          rcases le_card_pairs_compl G (fun v => (hreg v).ge) hD A' hA'ne hB'ne with h | h
          · rwa [hcompl] at h
          · exfalso
            obtain ⟨h4, -, h3⟩ := h
            obtain ⟨k, hk⟩ := hAo
            omega
        have h1 := hΔ w₁
        have h2 := hΔ w₂
        obtain ⟨k, hk⟩ := hDo
        obtain ⟨⟨a, b⟩, hab, ha, hb⟩ := exists_not_touch (E := P) (x := w₁) (y := w₂)
          (by omega)
        rw [hP, mem_pairs_iff] at hab
        simp only at hab
        simp only [Touches, not_or] at ha hb
        refine ⟨A'.erase a, B'.erase b, a, b, erase_subset _ _, erase_subset _ _, ?_, ?_, ?_, ?_,
          ?_, ?_, fun _ => ?_, fun h => absurd hAo h⟩
        · rw [sdiff_erase_self hab.1]; simp
        · rw [sdiff_erase_self hab.2.1]; simp
        · rw [card_erase_of_mem hab.1]; obtain ⟨j, hj⟩ := hAo; exact ⟨j, by omega⟩
        · rw [card_erase_of_mem hab.2.1]
          obtain ⟨j, hj⟩ := hAo; obtain ⟨i, hi⟩ := hne; exact ⟨i - j - 1, by omega⟩
        · rintro w hw' (rfl | rfl)
          · exact mem_erase.mpr ⟨fun h => ha.1 h.symm, hw'⟩
          · exact mem_erase.mpr ⟨fun h => hb.1 h.symm, hw'⟩
        · rintro w hw' (rfl | rfl)
          · exact mem_erase.mpr ⟨fun h => ha.2 h.symm, hw'⟩
          · exact mem_erase.mpr ⟨fun h => hb.2 h.symm, hw'⟩
        · refine ⟨hab.1, hab.2.1, notMem_erase _ _, notMem_erase _ _, hab.2.2, ha.1, hb.1, ha.2,
            hb.2, fun v hvA hvB => ?_⟩
          rcases hsides v with h | h
          · exact .inl (by by_contra hva; exact hvA (mem_erase.mpr ⟨hva, h⟩))
          · exact .inr (by by_contra hvb; exact hvB (mem_erase.mpr ⟨hvb, h⟩))
      · refine ⟨A', B', w₁, w₁, subset_rfl, subset_rfl, by simp, by simp,
          Nat.not_odd_iff_even.mp hAo, ?_, fun w hw _ => hw, fun w hw _ => hw,
          fun h => absurd h hAo, fun _ => ⟨rfl, rfl⟩⟩
        obtain ⟨i, hi⟩ := hne
        obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hAo
        exact ⟨i - j, by omega⟩
    -- the side matchings
    obtain ⟨mA, hmA, iA, oA, wA⟩ := exists_side_mate G (S := A) (S₀ := A₀) (X := XA)
      (disjoint_comm.mp hAA₀) hXA hXAc hXAe hw hpA hrA
    obtain ⟨mB, hmB, iB, oB, wB⟩ := exists_side_mate G (S := B) (S₀ := B₀) (X := XB)
      (disjoint_comm.mp hBB₀) hXB hXBc hXBe hw hpB hrB
    have hXd : Disjoint XA XB := disjoint_of_subset_left hXA (disjoint_of_subset_right hXB hAB')
    have hout : ∀ v, v ∉ XA → v ∉ XB →
        (v = a ∨ v = b) ∧ a ∉ XA ∧ a ∉ XB ∧ b ∉ XA ∧ b ∉ XB ∧ a ≠ b ∧ G.Adj a b := by
      intro v hvA hvB
      by_cases hAo : Odd #A'
      · obtain ⟨ha, hb, haX, hbX, hab, -, -, -, -, hv⟩ := hodd hAo
        exact ⟨hv v hvA hvB, haX, fun h => disjoint_left.mp hAB' ha (hXB h),
          fun h => disjoint_right.mp hAB' hb (hXA h), hbX, fun h => G.irrefl (by rwa [h] at hab), hab⟩
      · obtain ⟨rfl, rfl⟩ := heven hAo
        rcases hsides v with h | h
        · exact absurd h hvA
        · exact absurd h hvB
    obtain ⟨hinv, hperf⟩ := glue_perfect G hXd hmA iA hmB iB hout
    set j₀ := glueMate XA mA (glueMate XB mB (Equiv.swap a b)) with hj₀
    have hjA : ∀ v ∈ XA, j₀ v = mA v := fun v hv => by rw [hj₀, glueMate, if_pos hv]
    have hjB : ∀ v ∈ XB, j₀ v = mB v := fun v hv => by
      rw [hj₀, glueMate, if_neg (disjoint_right.mp hXd hv), glueMate, if_pos hv]
    -- an `A'B'`-pair of `J₀` starts outside `X_A`
    have hcross : ∀ p ∈ P, j₀ p.1 = p.2 → p.1 ∉ XA := by
      intro p hp h h1
      rw [hP, mem_pairs_iff] at hp
      rw [hjA _ h1] at h
      exact disjoint_left.mp hAB' (hXA ((hmA _ h1).1)) (h ▸ hp.2.1)
    have hcross' : Odd #A' → ∀ p ∈ P, j₀ p.1 = p.2 → p = (a, b) := by
      intro hAo p hp h
      obtain ⟨ha, hb, haX, hbX, hab, -, -, -, -, hv⟩ := hodd hAo
      have h1 := hcross p hp h
      rw [hP, mem_pairs_iff] at hp
      have hp1B : p.1 ∉ XB := fun h' => disjoint_left.mp hAB' hp.1 (hXB h')
      rcases hv p.1 h1 hp1B with h2 | h2
      · have hja : j₀ a = b := by
          rw [hj₀, glueMate, if_neg haX, glueMate,
            if_neg (fun h' => disjoint_left.mp hAB' ha (hXB h')), Equiv.swap_apply_left]
        rw [h2, hja] at h
        exact Prod.ext h2 h.symm
      · exact absurd (h2 ▸ hp.1) (disjoint_right.mp hAB' hb)
    refine ⟨j₀, hinv, fun h => absurd hDo (Nat.not_odd_iff_even.mpr h), fun _ => hperf, ?_, ?_,
      ?_⟩
    · by_cases hAo : Odd #A'
      · rw [if_pos ⟨hDo, hAo⟩]
        obtain ⟨ha, hb, haX, hbX, hab, -, -, -, -, -⟩ := hodd hAo
        rw [card_eq_one]
        refine ⟨(a, b), ?_⟩
        ext p
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hp, h⟩; exact hcross' hAo p hp h
        · rintro rfl
          refine ⟨by rw [hP, mem_pairs_iff]; exact ⟨ha, hb, hab⟩, ?_⟩
          show j₀ a = b
          rw [hj₀, glueMate, if_neg haX, glueMate,
            if_neg (fun h' => disjoint_left.mp hAB' ha (hXB h')), Equiv.swap_apply_left]
      · rw [if_neg (fun h => hAo h.2), card_eq_zero, filter_eq_empty_iff]
        intro p hp h
        have h1 := hcross p hp h
        rw [hP, mem_pairs_iff] at hp
        rw [(heven hAo).1] at h1
        exact h1 hp.1
    · intro p hp h
      by_cases hAo : Odd #A'
      · obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := hodd hAo
        rw [hcross' hAo p hp h]
        exact ⟨h1, h2, h3, h4⟩
      · have h1 := hcross p hp h
        rw [hP, mem_pairs_iff] at hp
        rw [(heven hAo).1] at h1
        exact absurd hp.1 h1
    · intro _ hadj hW
      rcases hW with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' := hwA w₁ h1 (.inl rfl)
        rw [hjA w₁ h1']
        exact wA h1' (hwA w₂ h2 (.inr rfl)) hadj
      · have h1' := hwB w₁ h1 (.inl rfl)
        rw [hjB w₁ h1']
        exact wB h1' (hwB w₂ h2 (.inr rfl)) hadj

end CKLOT
