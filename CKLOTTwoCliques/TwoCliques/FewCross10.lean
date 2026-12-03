/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross1
public import CKLOTTwoCliques.TwoCliques.CritFix

/-!
# Exact slice sizes and exact degrees at the heavy vertices (CKLOT, proof of Lemma 3.3.1)

* `card_heavy_le_two`: in a bipartite set `Y` of pairs with `|Y| > 16`, at most two vertices have
  degree at least `3|Y|/8` (the set `W₀` of the proof of Lemma 2.7.5 in §3.4);
* `exists_three_fix`: a labelling `τ₀` of `Y` by classes is changed into `τ` with prescribed class
  sizes on `P₁` (the pairs at `w₁`), on `P₂` (the pairs at `w₂`) and on `Y` (the slice sizes),
  three applications of `Crit.exists_fix_classes`; if all initial counts are within `D` of the
  targets, then every class gains and loses at most `5D` elements.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The degrees over a set `U` count the pairs meeting `U`, those inside `U` twice. -/
theorem sum_edgeDeg_le (Y : Finset (V × V)) (U : Finset V) (hne : ∀ p ∈ Y, p.1 ≠ p.2) :
    ∑ u ∈ U, edgeDeg Y u ≤ #Y + #(Y.filter fun p => p.1 ∈ U ∧ p.2 ∈ U) := by
  unfold edgeDeg
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← card_filter]
  by_cases hin : p.1 ∈ U ∧ p.2 ∈ U
  · simp only [hin, and_self, ↓reduceIte]
    have : #(U.filter fun v => p.1 = v ∨ p.2 = v) ≤ 2 :=
      calc #(U.filter fun v => p.1 = v ∨ p.2 = v) ≤ #({p.1, p.2} : Finset V) :=
            card_le_card fun v hv => by
              rw [mem_filter] at hv
              rcases hv.2 with h | h <;> simp [h]
        _ ≤ 2 := card_le_two
    omega
  · simp only [hin, ↓reduceIte, add_zero]
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    rcases ha.2 with h1 | h1 <;> rcases hb.2 with h2 | h2
    · exact h1.symm.trans h2
    · exact absurd ⟨h1 ▸ ha.1, h2 ▸ hb.1⟩ hin
    · exact absurd ⟨h2 ▸ hb.1, h1 ▸ ha.1⟩ hin
    · exact h1.symm.trans h2

/-- **At most two heavy vertices.** -/
theorem card_heavy_le_two {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) (he : 16 < #Y) :
    #(univ.filter fun v => 3 * #Y ≤ 8 * edgeDeg Y v) ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hUsub, hU3⟩ := exists_subset_card_eq (show 3 ≤ #(univ.filter fun v =>
    3 * #Y ≤ 8 * edgeDeg Y v) by omega)
  have hne : ∀ p ∈ Y, p.1 ≠ p.2 := fun p hp h =>
    disjoint_left.mp hST (hY p hp).1 (h ▸ (hY p hp).2)
  have hsum := sum_edgeDeg_le Y U hne
  -- pairs inside `U`: at most two
  have hin : #(Y.filter fun p => p.1 ∈ U ∧ p.2 ∈ U) ≤ 2 := by
    have hsub : Y.filter (fun p => p.1 ∈ U ∧ p.2 ∈ U) ⊆ (U ∩ S) ×ˢ (U ∩ T) := by
      intro p hp
      rw [mem_filter] at hp
      exact mem_product.mpr ⟨mem_inter.mpr ⟨hp.2.1, (hY p hp.1).1⟩,
        mem_inter.mpr ⟨hp.2.2, (hY p hp.1).2⟩⟩
    have hdisj : Disjoint (U ∩ S) (U ∩ T) :=
      disjoint_left.mpr fun x hx hx' => disjoint_left.mp hST (mem_inter.mp hx).2 (mem_inter.mp hx').2
    have hc : #(U ∩ S) + #(U ∩ T) ≤ 3 := by
      rw [← card_union_of_disjoint hdisj, ← hU3]
      exact card_le_card fun x hx => by
        rcases mem_union.mp hx with h | h <;> exact (mem_inter.mp h).1
    refine (card_le_card hsub).trans ?_
    rw [card_product]
    generalize #(U ∩ S) = a at hc
    generalize #(U ∩ T) = b at hc
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    all_goals omega
  have hlow : ∑ u ∈ U, 3 * #Y ≤ ∑ u ∈ U, 8 * edgeDeg Y u := sum_le_sum fun u hu =>
    (mem_filter.mp (hUsub hu)).2
  rw [sum_const, smul_eq_mul, hU3, ← mul_sum] at hlow
  omega

/-- **Three corrections.** -/
theorem exists_three_fix {X I : Type*} [DecidableEq X] [Fintype I] [DecidableEq I]
    (Y P₁ P₂ : Finset X) (h₁ : P₁ ⊆ Y) (h₂ : P₂ ⊆ Y) (τ₀ : X → I) (a₁ a₂ b : I → ℕ)
    (hs₁ : ∑ c, a₁ c = #P₁) (hs₂ : ∑ c, a₂ c = #P₂) (hsb : ∑ c, b c = #Y)
    (hfz₁ : ∀ c, #((P₁ ∩ P₂).filter fun x => τ₀ x = c) ≤ a₁ c)
    (hfz₂ : ∀ c, #((P₁ ∩ P₂).filter fun x => τ₀ x = c) ≤ a₂ c)
    (hab : ∀ c, a₁ c + a₂ c ≤ b c) {D : ℕ}
    (hD₁ : ∀ c, a₁ c ≤ #(P₁.filter fun x => τ₀ x = c) + D ∧
      #(P₁.filter fun x => τ₀ x = c) ≤ a₁ c + D)
    (hD₂ : ∀ c, a₂ c ≤ #(P₂.filter fun x => τ₀ x = c) + D ∧
      #(P₂.filter fun x => τ₀ x = c) ≤ a₂ c + D)
    (hDb : ∀ c, b c ≤ #(Y.filter fun x => τ₀ x = c) + D ∧
      #(Y.filter fun x => τ₀ x = c) ≤ b c + D) :
    ∃ τ : X → I, (∀ c, #(P₁.filter fun x => τ x = c) = a₁ c) ∧
      (∀ c, #(P₂.filter fun x => τ x = c) = a₂ c) ∧ (∀ c, #(Y.filter fun x => τ x = c) = b c) ∧
      (∀ c, #(Y.filter fun x => τ x = c ∧ τ₀ x ≠ c) ≤ 5 * D) ∧
      (∀ c, #(Y.filter fun x => τ₀ x = c ∧ τ x ≠ c) ≤ 5 * D) := by
  classical
  -- step 1: the pairs at `w₁`, the common pair frozen
  have hM₁ : P₁ \ P₂ ⊆ P₁ := sdiff_subset
  have hfr₁ : P₁ \ (P₁ \ P₂) = P₁ ∩ P₂ := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  obtain ⟨g₁, hg₁off, hg₁size, hg₁in, hg₁out⟩ := Crit.exists_fix_classes P₁ τ₀ (P₁ \ P₂) hM₁ a₁
    (fun c => by rw [hfr₁]; exact hfz₁ c) hs₁
  -- `g₁ = τ₀` on `P₂`
  have hg₁P₂ : ∀ x ∈ P₂, g₁ x = τ₀ x := fun x hx => hg₁off x fun h => (mem_sdiff.mp h).2 hx
  -- step 2: the pairs at `w₂` not at `w₁`
  have hM₂ : P₂ \ P₁ ⊆ P₂ := sdiff_subset
  have hfr₂ : P₂ \ (P₂ \ P₁) = P₁ ∩ P₂ := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  obtain ⟨g₂, hg₂off, hg₂size, hg₂in, hg₂out⟩ := Crit.exists_fix_classes P₂ g₁ (P₂ \ P₁) hM₂ a₂
    (fun c => by
      rw [hfr₂]
      have : (P₁ ∩ P₂).filter (fun x => g₁ x = c) = (P₁ ∩ P₂).filter fun x => τ₀ x = c :=
        filter_congr fun x hx => by rw [hg₁P₂ x (mem_inter.mp hx).2]
      rw [this]; exact hfz₂ c) hs₂
  have hg₂P₁ : ∀ x ∈ P₁, g₂ x = g₁ x := fun x hx => hg₂off x fun h => (mem_sdiff.mp h).2 hx
  have hP₂g₁ : ∀ c, #(P₂.filter fun x => g₁ x = c) = #(P₂.filter fun x => τ₀ x = c) :=
    fun c => congrArg card (filter_congr fun x hx => by rw [hg₁P₂ x hx])
  -- step 3: all other pairs
  have hM₃ : Y \ (P₁ ∪ P₂) ⊆ Y := sdiff_subset
  have hfr₃ : Y \ (Y \ (P₁ ∪ P₂)) = P₁ ∪ P₂ := by
    ext x; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hY, h⟩; by_contra h'; exact h ⟨hY, h'⟩
    · intro h; exact ⟨h.elim (fun h => h₁ h) (fun h => h₂ h), fun h' => h'.2 h⟩
  obtain ⟨g₃, hg₃off, hg₃size, hg₃in, hg₃out⟩ := Crit.exists_fix_classes Y g₂ (Y \ (P₁ ∪ P₂))
    hM₃ b (fun c => by
      rw [hfr₃, filter_union]
      refine (card_union_le _ _).trans ?_
      have e1 : #(P₁.filter fun x => g₂ x = c) = a₁ c := by
        rw [← hg₁size c]; exact congrArg card (filter_congr fun x hx => by rw [hg₂P₁ x hx])
      rw [e1, hg₂size c]
      exact hab c) hsb
  have hg₃P : ∀ x, x ∈ P₁ ∪ P₂ → g₃ x = g₂ x := fun x hx => hg₃off x fun h =>
    (mem_sdiff.mp h).2 hx
  refine ⟨g₃, fun c => ?_, fun c => ?_, hg₃size, fun c => ?_, fun c => ?_⟩
  · rw [← hg₁size c]
    exact congrArg card (filter_congr fun x hx => by
      rw [hg₃P x (mem_union_left _ hx), hg₂P₁ x hx])
  · rw [← hg₂size c]
    exact congrArg card (filter_congr fun x hx => by rw [hg₃P x (mem_union_right _ hx)])
  all_goals
    -- the moves of the three steps, restricted to their parts
    have hin₁ : Y.filter (fun x => g₁ x = c ∧ τ₀ x ≠ c) = P₁.filter fun x => g₁ x = c ∧ τ₀ x ≠ c :=
      by
        ext x; simp only [mem_filter]
        constructor
        · rintro ⟨hx, h, h'⟩
          by_cases hxP : x ∈ P₁
          · exact ⟨hxP, h, h'⟩
          · exact absurd ((hg₁off x fun hm => hxP (mem_sdiff.mp hm).1).symm.trans h) h'
        · rintro ⟨hx, h⟩; exact ⟨h₁ hx, h⟩
    have hout₁ : Y.filter (fun x => τ₀ x = c ∧ g₁ x ≠ c) =
        P₁.filter fun x => τ₀ x = c ∧ g₁ x ≠ c := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, h, h'⟩
        by_cases hxP : x ∈ P₁
        · exact ⟨hxP, h, h'⟩
        · exact absurd ((hg₁off x fun hm => hxP (mem_sdiff.mp hm).1).trans h) h'
      · rintro ⟨hx, h⟩; exact ⟨h₁ hx, h⟩
    have hin₂ : Y.filter (fun x => g₂ x = c ∧ g₁ x ≠ c) = P₂.filter fun x => g₂ x = c ∧ g₁ x ≠ c :=
      by
        ext x; simp only [mem_filter]
        constructor
        · rintro ⟨hx, h, h'⟩
          by_cases hxP : x ∈ P₂
          · exact ⟨hxP, h, h'⟩
          · exact absurd ((hg₂off x fun hm => hxP (mem_sdiff.mp hm).1).symm.trans h) h'
        · rintro ⟨hx, h⟩; exact ⟨h₂ hx, h⟩
    have hout₂ : Y.filter (fun x => g₁ x = c ∧ g₂ x ≠ c) =
        P₂.filter fun x => g₁ x = c ∧ g₂ x ≠ c := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hx, h, h'⟩
        by_cases hxP : x ∈ P₂
        · exact ⟨hxP, h, h'⟩
        · exact absurd ((hg₂off x fun hm => hxP (mem_sdiff.mp hm).1).trans h) h'
      · rintro ⟨hx, h⟩; exact ⟨h₂ hx, h⟩
    have ci₁ := hg₁in c
    have co₁ := hg₁out c
    have ci₂ := hg₂in c
    have co₂ := hg₂out c
    have ci₃ := hg₃in c
    have co₃ := hg₃out c
    rw [hP₂g₁ c] at ci₂ co₂
    rw [← hin₁] at ci₁
    rw [← hout₁] at co₁
    rw [← hin₂] at ci₂
    rw [← hout₂] at co₂
    obtain ⟨d1, d1'⟩ := hD₁ c
    obtain ⟨d2, d2'⟩ := hD₂ c
    obtain ⟨db, db'⟩ := hDb c
    -- the count of class `c` after two steps
    have hc2a : #(Y.filter fun x => τ₀ x = c) ≤ #(Y.filter fun x => g₂ x = c) +
        #(Y.filter fun x => τ₀ x = c ∧ g₁ x ≠ c) + #(Y.filter fun x => g₁ x = c ∧ g₂ x ≠ c) := by
      refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        (card_union_le _ _) _))
      intro x hx
      rw [mem_filter] at hx
      simp only [mem_union, mem_filter]
      by_cases h2 : g₂ x = c
      · exact Or.inl (Or.inl ⟨hx.1, h2⟩)
      · by_cases h1 : g₁ x = c
        · exact Or.inr ⟨hx.1, h1, h2⟩
        · exact Or.inl (Or.inr ⟨hx.1, hx.2, h1⟩)
    have hc2b : #(Y.filter fun x => g₂ x = c) ≤ #(Y.filter fun x => τ₀ x = c) +
        #(Y.filter fun x => g₁ x = c ∧ τ₀ x ≠ c) + #(Y.filter fun x => g₂ x = c ∧ g₁ x ≠ c) := by
      refine (card_le_card ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right
        (card_union_le _ _) _))
      intro x hx
      rw [mem_filter] at hx
      simp only [mem_union, mem_filter]
      by_cases h0 : τ₀ x = c
      · exact Or.inl (Or.inl ⟨hx.1, h0⟩)
      · by_cases h1 : g₁ x = c
        · exact Or.inl (Or.inr ⟨hx.1, h1, h0⟩)
        · exact Or.inr ⟨hx.1, hx.2, h1⟩
    first
    | -- moved in
      have hsub : Y.filter (fun x => g₃ x = c ∧ τ₀ x ≠ c) ⊆
          (Y.filter fun x => g₃ x = c ∧ g₂ x ≠ c) ∪ ((Y.filter fun x => g₂ x = c ∧ g₁ x ≠ c) ∪
            Y.filter fun x => g₁ x = c ∧ τ₀ x ≠ c) := by
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        by_cases h2 : g₂ x = c
        · by_cases h1 : g₁ x = c
          · exact Or.inr (Or.inr ⟨hx.1, h1, hx.2.2⟩)
          · exact Or.inr (Or.inl ⟨hx.1, h2, h1⟩)
        · exact Or.inl ⟨hx.1, hx.2.1, h2⟩
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
      omega
    | -- moved out
      have hsub : Y.filter (fun x => τ₀ x = c ∧ g₃ x ≠ c) ⊆
          (Y.filter fun x => g₂ x = c ∧ g₃ x ≠ c) ∪ ((Y.filter fun x => g₁ x = c ∧ g₂ x ≠ c) ∪
            Y.filter fun x => τ₀ x = c ∧ g₁ x ≠ c) := by
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        by_cases h2 : g₂ x = c
        · exact Or.inl ⟨hx.1, h2, hx.2.2⟩
        · by_cases h1 : g₁ x = c
          · exact Or.inr (Or.inl ⟨hx.1, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨hx.1, hx.2.1, h1⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      refine (Nat.add_le_add_left (card_union_le _ _) _).trans ?_
      omega

end CKLOT
