/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit2

/-!
# Cherries (CKLOT, §3.2.2, proof of Lemma 3.2.3)

* `exists_cherry_assignment`: greedy assignment of the cherries to the colour classes of a matching
  colouring, avoiding the first `T₂` classes, such that every cherry is vertex-disjoint from the
  matching of its class and from the other cherries of its class. (This replaces the random
  subset of matchings and the second application of Proposition 3.2.2 in the memoir: since the
  cluster vertices have degree at most `c₀ ≪ L`, a greedy choice always succeeds.)
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `x` is an end of the cherry `ch`. -/
def IsEnd (x : V) (ch : V × V × V) : Prop := x = ch.2.1 ∨ x = ch.2.2

instance (x : V) (ch : V × V × V) : Decidable (IsEnd x ch) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Pairs touching `v`. -/
theorem card_filter_touch3_le (H : Finset (V × V)) (a b d : V) :
    #(H.filter fun p => (p.1 = a ∨ p.2 = a) ∨ (p.1 = b ∨ p.2 = b) ∨ (p.1 = d ∨ p.2 = d)) ≤
      edgeDeg H a + edgeDeg H b + edgeDeg H d := by
  unfold edgeDeg
  have hsub : H.filter (fun p => (p.1 = a ∨ p.2 = a) ∨ (p.1 = b ∨ p.2 = b) ∨
      (p.1 = d ∨ p.2 = d)) ⊆ H.filter (fun p => p.1 = a ∨ p.2 = a) ∪
        (H.filter (fun p => p.1 = b ∨ p.2 = b) ∪ H.filter (fun p => p.1 = d ∨ p.2 = d)) := by
    intro p hp
    simp only [mem_filter, mem_union] at hp ⊢
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le (H.filter fun p => p.1 = a ∨ p.2 = a)
    (H.filter (fun p => p.1 = b ∨ p.2 = b) ∪ H.filter (fun p => p.1 = d ∨ p.2 = d))
  have h3 := card_union_le (H.filter fun p => p.1 = b ∨ p.2 = b)
    (H.filter fun p => p.1 = d ∨ p.2 = d)
  omega

/-- **Greedy assignment of the cherries.** Let `c` be a colouring of `H` by matchings. Suppose
that centres of cherries are never ends of cherries, and that for every cherry `(w, x, y)` the
degrees of `w, x, y` in `H`, the number of cherries with centre `w`, the numbers of cherries with
end `x` or `y`, and `T₂` add up to at most `L + 2`. Then the cherries can be assigned classes
`τ ∈ [T₂, L)` such that every cherry avoids the matching of its class and the other cherries of
its class. -/
theorem exists_cherry_assignment {H : Finset (V × V)} {c : V × V → ℕ} {L T₂ : ℕ}
    (Ch : Finset (V × V × V))
    (hcen : ∀ ch ∈ Ch, ∀ ch' ∈ Ch, ¬ IsEnd ch.1 ch')
    (hcount : ∀ ch ∈ Ch, edgeDeg H ch.1 + edgeDeg H ch.2.1 + edgeDeg H ch.2.2 +
      #(Ch.filter fun ch' => ch'.1 = ch.1) + #(Ch.filter fun ch' => IsEnd ch.2.1 ch') +
      #(Ch.filter fun ch' => IsEnd ch.2.2 ch') + T₂ ≤ L + 2) :
    ∃ τ : V × V × V → ℕ, (∀ ch ∈ Ch, T₂ ≤ τ ch ∧ τ ch < L) ∧
      (∀ ch ∈ Ch, ∀ p ∈ H, c p = τ ch → ∀ x ∈ cherryVerts ch, x ≠ p.1 ∧ x ≠ p.2) ∧
      (∀ ch ∈ Ch, ∀ ch' ∈ Ch, ch ≠ ch' → τ ch = τ ch' →
        ∀ x ∈ cherryVerts ch, x ∉ cherryVerts ch') := by
  classical
  -- sharing a vertex
  have hshare : ∀ ch ∈ Ch, ∀ ch' ∈ Ch, (∃ x ∈ cherryVerts ch, x ∈ cherryVerts ch') →
      ch'.1 = ch.1 ∨ IsEnd ch.2.1 ch' ∨ IsEnd ch.2.2 ch' := by
    intro ch hch ch' hch' ⟨x, hx, hx'⟩
    rw [mem_cherryVerts] at hx hx'
    rcases hx with rfl | rfl | rfl <;> rcases hx' with h | h | h
    · exact Or.inl h.symm
    · exact absurd (Or.inl h) (hcen ch hch ch' hch')
    · exact absurd (Or.inr h) (hcen ch hch ch' hch')
    · exact absurd (Or.inl h.symm) (hcen ch' hch' ch hch)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact absurd (Or.inr h.symm) (hcen ch' hch' ch hch)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  suffices key : ∀ S ⊆ Ch, ∃ τ : V × V × V → ℕ, (∀ ch ∈ S, T₂ ≤ τ ch ∧ τ ch < L) ∧
      (∀ ch ∈ S, ∀ p ∈ H, c p = τ ch → ∀ x ∈ cherryVerts ch, x ≠ p.1 ∧ x ≠ p.2) ∧
      (∀ ch ∈ S, ∀ ch' ∈ S, ch ≠ ch' → τ ch = τ ch' →
        ∀ x ∈ cherryVerts ch, x ∉ cherryVerts ch') from key Ch subset_rfl
  intro S hS
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | insert ch S hchS ih =>
    obtain ⟨τ, h1, h2, h3⟩ := ih ((subset_insert _ _).trans hS)
    have hch : ch ∈ Ch := hS (mem_insert_self _ _)
    -- the forbidden classes
    set F1 := (H.filter fun p => (p.1 = ch.1 ∨ p.2 = ch.1) ∨ (p.1 = ch.2.1 ∨ p.2 = ch.2.1) ∨
      (p.1 = ch.2.2 ∨ p.2 = ch.2.2)).image c with hF1
    set F2 := (S.filter fun ch' => ∃ x ∈ cherryVerts ch, x ∈ cherryVerts ch').image τ with hF2
    have hF1c : #F1 ≤ edgeDeg H ch.1 + edgeDeg H ch.2.1 + edgeDeg H ch.2.2 :=
      card_image_le.trans (card_filter_touch3_le H _ _ _)
    have hF2c : #F2 + 3 ≤ #(Ch.filter fun ch' => ch'.1 = ch.1) +
        #(Ch.filter fun ch' => IsEnd ch.2.1 ch') + #(Ch.filter fun ch' => IsEnd ch.2.2 ch') := by
      have hsub : S.filter (fun ch' => ∃ x ∈ cherryVerts ch, x ∈ cherryVerts ch') ⊆
          (S.filter fun ch' => ch'.1 = ch.1) ∪ (S.filter fun ch' => IsEnd ch.2.1 ch') ∪
            (S.filter fun ch' => IsEnd ch.2.2 ch') := by
        intro ch' h
        rw [mem_filter] at h
        have hch' : ch' ∈ Ch := hS (mem_insert_of_mem h.1)
        simp only [mem_union, mem_filter]
        rcases hshare ch hch ch' hch' h.2 with h' | h' | h'
        · exact Or.inl (Or.inl ⟨h.1, h'⟩)
        · exact Or.inl (Or.inr ⟨h.1, h'⟩)
        · exact Or.inr ⟨h.1, h'⟩
      have hlt : ∀ (P : V × V × V → Prop) [DecidablePred P], P ch →
          #(S.filter P) + 1 ≤ #(Ch.filter P) := by
        intro P _ hP
        have : insert ch (S.filter P) ⊆ Ch.filter P := by
          intro z hz
          rw [mem_insert] at hz
          rcases hz with rfl | hz
          · exact mem_filter.mpr ⟨hch, hP⟩
          · have := mem_filter.mp hz
            exact mem_filter.mpr ⟨hS (mem_insert_of_mem this.1), this.2⟩
        have h' := card_le_card this
        rw [card_insert_of_notMem (fun h => hchS (mem_filter.mp h).1)] at h'
        exact h'
      have a1 := hlt (fun ch' => ch'.1 = ch.1) rfl
      have a2 := hlt (fun ch' => IsEnd ch.2.1 ch') (Or.inl rfl)
      have a3 := hlt (fun ch' => IsEnd ch.2.2 ch') (Or.inr rfl)
      have c1 := card_le_card hsub
      have c2 := card_union_le ((S.filter fun ch' => ch'.1 = ch.1) ∪
        (S.filter fun ch' => IsEnd ch.2.1 ch')) (S.filter fun ch' => IsEnd ch.2.2 ch')
      have c3 := card_union_le (S.filter fun ch' => ch'.1 = ch.1)
        (S.filter fun ch' => IsEnd ch.2.1 ch')
      have c4 : #F2 ≤ #(S.filter fun ch' => ∃ x ∈ cherryVerts ch, x ∈ cherryVerts ch') :=
        card_image_le
      omega
    have hfree : ∃ k ∈ (range L \ range T₂) \ (F1 ∪ F2), True := by
      have h := hcount ch hch
      have hc1 : #(range L \ range T₂) = L - T₂ := by
        rw [card_sdiff_of_subset (range_subset_range.mpr (by omega)), card_range, card_range]
      have hc2 := card_union_le F1 F2
      have hc3 := card_sdiff_add_card_inter (range L \ range T₂) (F1 ∪ F2)
      have hc4 : #((range L \ range T₂) ∩ (F1 ∪ F2)) ≤ #(F1 ∪ F2) :=
        card_le_card inter_subset_right
      have hpos : 0 < #((range L \ range T₂) \ (F1 ∪ F2)) := by omega
      obtain ⟨k, hk⟩ := card_pos.mp hpos
      exact ⟨k, hk, trivial⟩
    obtain ⟨k, hk, -⟩ := hfree
    simp only [mem_sdiff, mem_range, mem_union, not_lt, not_or] at hk
    obtain ⟨⟨hkL, hkT⟩, hk1, hk2⟩ := hk
    refine ⟨Function.update τ ch k, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp only [Function.update_self]; exact ⟨hkT, hkL⟩
      · have hne : z ≠ ch := fun h => hchS (h ▸ hz)
        simp only [Function.update_of_ne hne]; exact h1 z hz
    · intro z hz p hp hcp x hx
      rcases mem_insert.mp hz with rfl | hz
      · simp only [Function.update_self] at hcp
        by_contra hcon
        apply hk1
        refine mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩, hcp⟩
        rw [mem_cherryVerts] at hx
        rw [not_and_or, not_not, not_not] at hcon
        rcases hx with rfl | rfl | rfl <;> rcases hcon with h | h
        · exact Or.inl (Or.inl h.symm)
        · exact Or.inl (Or.inr h.symm)
        · exact Or.inr (Or.inl (Or.inl h.symm))
        · exact Or.inr (Or.inl (Or.inr h.symm))
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · exact Or.inr (Or.inr (Or.inr h.symm))
      · have hne : z ≠ ch := fun h => hchS (h ▸ hz)
        simp only [Function.update_of_ne hne] at hcp
        exact h2 z hz p hp hcp x hx
    · intro z hz z' hz' hzz hτ x hx hx'
      rcases mem_insert.mp hz with rfl | hzS <;> rcases mem_insert.mp hz' with rfl | hzS'
      · exact hzz rfl
      · have hne : z' ≠ z := fun h => hchS (h ▸ hzS')
        simp only [Function.update_self, Function.update_of_ne hne] at hτ
        exact hk2 (mem_image.mpr ⟨z', mem_filter.mpr ⟨hzS', x, hx, hx'⟩, hτ.symm⟩)
      · have hne : z ≠ z' := fun h => hchS (h ▸ hzS)
        simp only [Function.update_self, Function.update_of_ne hne] at hτ
        exact hk2 (mem_image.mpr ⟨z, mem_filter.mpr ⟨hzS, x, hx', hx⟩, hτ⟩)
      · have hne : z ≠ ch := fun h => hchS (h ▸ hzS)
        have hne' : z' ≠ ch := fun h => hchS (h ▸ hzS')
        simp only [Function.update_of_ne hne, Function.update_of_ne hne'] at hτ
        exact h3 z hzS z' hzS' hzz hτ x hx hx'

end CKLOT
