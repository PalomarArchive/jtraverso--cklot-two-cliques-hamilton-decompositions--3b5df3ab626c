/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritFix
public import CKLOTTwoCliques.TwoCliques.Critical

/-!
# The labelling of Lemma 3.3.1 (CKLOT)

`exists_crit_labelling`: starting from any labelling `σ` of the `A'B'`-pairs `P` by slices (the
slices of Lemma 2.5.2), move few pairs so that
* every slice `c` has exactly `b_c = sliceSize |P| c ∈ {2⌊|P|/2k⌋, 2⌊|P|/2k⌋ + 2}` pairs (b3);
* the two high-degree vertices `w₁`, `w₂` have exactly `degTarget d(w_i) c ∈
  {⌊d/k⌋, ⌊d/k⌋ + 1}` pairs in slice `c` (b6), so `2 d_c(w_i) ≤ b_c` (b7);
* slice `c` receives at most `Dev c + (b_c - σ_c)` and loses at most `Dev c + (σ_c - b_c)` pairs,
  where `σ_c = |σ⁻¹(c)|` and `Dev c = |a₁ - σd₁| + |a₂ - σd₂| + 2` measures how far the slices of
  `σ` are from the targets at `w₁`, `w₂` (this gives (b2), (b4), (b5)).
The proof applies `exists_fix_classes` three times (pairs at `w₁`; pairs at `w₂` not at `w₁`;
all other pairs).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

/-- Elements whose label changed lie in the movable part. -/
theorem card_filter_changed {X I : Type*} [DecidableEq X] [DecidableEq I] {P M : Finset X}
    (hM : M ⊆ P) {f g : X → I} (hfg : ∀ x, x ∉ M → g x = f x) (c : I) :
    #(P.filter fun x => g x = c ∧ f x ≠ c) = #(M.filter fun x => g x = c ∧ f x ≠ c) ∧
      #(P.filter fun x => f x = c ∧ g x ≠ c) = #(M.filter fun x => f x = c ∧ g x ≠ c) := by
  constructor <;> congr 1 <;> ext x <;> simp only [mem_filter] <;> by_cases hx : x ∈ M
  · simp [hx, hM hx]
  · simp only [hx, false_and, iff_false, not_and]
    intro _ h1 h2; rw [hfg x hx] at h1; exact h2 h1
  · simp [hx, hM hx]
  · simp only [hx, false_and, iff_false, not_and]
    intro _ h1 h2; rw [hfg x hx] at h2; exact h2 h1

variable {V : Type*} [DecidableEq V]

/-- **The labelling of Lemma 3.3.1.** -/
theorem exists_crit_labelling {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 0 < Fintype.card I) (P : Finset (V × V)) (σ : V × V → I) (hev : Even #P)
    (w₁ w₂ : V) (hd₁ : 2 * edgeDeg P w₁ ≤ #P) (hd₂ : 2 * edgeDeg P w₂ ≤ #P)
    (hfrozen : (∀ p ∈ P, (p.1 = w₁ ∨ p.2 = w₁) → (p.1 = w₂ ∨ p.2 = w₂) → False) ∨
      Fintype.card I ≤ edgeDeg P w₂)
    (hboth : #(P.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) ≤ 1) :
    ∃ κ : V × V → I,
      (∀ c, #(P.filter fun p => κ p = c) = sliceSize #P c) ∧
      (∀ c, edgeDeg (P.filter fun p => κ p = c) w₁ = degTarget (edgeDeg P w₁) c) ∧
      (∀ c, edgeDeg (P.filter fun p => κ p = c) w₂ = degTarget (edgeDeg P w₂) c) ∧
      (∀ c, #(P.filter fun p => κ p = c ∧ σ p ≠ c) ≤
        (degTarget (edgeDeg P w₁) c - edgeDeg (P.filter fun p => σ p = c) w₁) +
        (edgeDeg (P.filter fun p => σ p = c) w₁ - degTarget (edgeDeg P w₁) c) +
        (degTarget (edgeDeg P w₂) c - edgeDeg (P.filter fun p => σ p = c) w₂) +
        (edgeDeg (P.filter fun p => σ p = c) w₂ - degTarget (edgeDeg P w₂) c) + 2 +
        (sliceSize #P c - #(P.filter fun p => σ p = c))) ∧
      (∀ c, #(P.filter fun p => σ p = c ∧ κ p ≠ c) ≤
        (degTarget (edgeDeg P w₁) c - edgeDeg (P.filter fun p => σ p = c) w₁) +
        (edgeDeg (P.filter fun p => σ p = c) w₁ - degTarget (edgeDeg P w₁) c) +
        (degTarget (edgeDeg P w₂) c - edgeDeg (P.filter fun p => σ p = c) w₂) +
        (edgeDeg (P.filter fun p => σ p = c) w₂ - degTarget (edgeDeg P w₂) c) + 2 +
        (#(P.filter fun p => σ p = c) - sliceSize #P c)) := by
  classical
  set at₁ : V × V → Prop := fun p => p.1 = w₁ ∨ p.2 = w₁ with hat₁
  set at₂ : V × V → Prop := fun p => p.1 = w₂ ∨ p.2 = w₂ with hat₂
  set P₁ := P.filter at₁ with hP₁
  set P₂ := P.filter at₂ with hP₂
  set Q₂ := P₂.filter fun p => ¬ at₁ p with hQ₂
  set Q₃ := P.filter fun p => ¬ at₁ p ∧ ¬ at₂ p with hQ₃
  set a₁ := degTarget (I := I) (edgeDeg P w₁) with ha₁
  set a₂ := degTarget (I := I) (edgeDeg P w₂) with ha₂
  set b := sliceSize (I := I) #P with hb
  have hP₁c : #P₁ = edgeDeg P w₁ := rfl
  have hP₂c : #P₂ = edgeDeg P w₂ := rfl
  have hboth' : ∀ (Y : Finset (V × V)), Y ⊆ P → (∀ p ∈ Y, at₁ p ∧ at₂ p) → #Y ≤ 1 :=
    fun Y hY hY' => le_trans (card_le_card fun p hp => mem_filter.mpr ⟨hY hp, hY' p hp⟩) hboth
  -- stage 1: the pairs at `w₁`
  obtain ⟨g₁, hg₁f, hg₁size, hg₁in, hg₁out⟩ := exists_fix_classes P₁ σ P₁ subset_rfl a₁
    (fun c => by simp) (by rw [hP₁c]; exact sum_degTarget hI _)
  -- stage 2: the pairs at `w₂` not at `w₁`
  have hQ₂P₂ : Q₂ ⊆ P₂ := filter_subset _ _
  obtain ⟨g₂, hg₂f, hg₂size, hg₂in, hg₂out⟩ := exists_fix_classes P₂ g₁ Q₂ hQ₂P₂ a₂
    (fun c => by
      have hsub : (P₂ \ Q₂).filter (fun x => g₁ x = c) ⊆ P := fun p hp =>
        (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
      have hboth2 : ∀ p ∈ (P₂ \ Q₂).filter (fun x => g₁ x = c), at₁ p ∧ at₂ p := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := mem_sdiff.mp (mem_filter.mp hp).1
        refine ⟨?_, (mem_filter.mp hp1).2⟩
        by_contra h
        exact hp2 (mem_filter.mpr ⟨hp1, h⟩)
      rcases hfrozen with h | h
      · have : (P₂ \ Q₂).filter (fun x => g₁ x = c) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro p hp
          exact h p (hsub hp) (hboth2 p hp).1 (hboth2 p hp).2
        rw [this]; simp
      · have h1 := hboth' _ hsub hboth2
        have h2 : 1 ≤ a₂ c := by
          simp only [ha₂, degTarget]
          have : 1 ≤ edgeDeg P w₂ / Fintype.card I := (Nat.one_le_div_iff hI).mpr h
          omega
        omega)
    (by rw [hP₂c]; exact sum_degTarget hI _)
  -- stage 3: all other pairs
  have hQ₃P : Q₃ ⊆ P := filter_subset _ _
  have hab : ∀ c, a₁ c + a₂ c ≤ b c := by
    intro c
    have h1 := two_mul_degTarget_le hI hev hd₁ c
    have h2 := two_mul_degTarget_le hI hev hd₂ c
    simp only [ha₁, ha₂, hb]
    omega
  -- on `P₁` the labels of stage 2 are those of stage 1
  have hg₂P₁ : ∀ p ∈ P₁, g₂ p = g₁ p := fun p hp => hg₂f p fun hq =>
    (mem_filter.mp hq).2 (mem_filter.mp hp).2
  obtain ⟨g₃, hg₃f, hg₃size, hg₃in, hg₃out⟩ := exists_fix_classes P g₂ Q₃ hQ₃P b
    (fun c => by
      have hsub : (P \ Q₃).filter (fun x => g₂ x = c) ⊆
          P₁.filter (fun x => g₁ x = c) ∪ P₂.filter (fun x => g₂ x = c) := by
        intro p hp
        obtain ⟨hp, hpc⟩ := mem_filter.mp hp
        obtain ⟨hpP, hpQ⟩ := mem_sdiff.mp hp
        by_cases h1 : at₁ p
        · have hp1 : p ∈ P₁ := mem_filter.mpr ⟨hpP, h1⟩
          exact mem_union_left _ (mem_filter.mpr ⟨hp1, by rw [← hg₂P₁ p hp1]; exact hpc⟩)
        · have h2 : at₂ p := by
            by_contra h2
            exact hpQ (mem_filter.mpr ⟨hpP, h1, h2⟩)
          exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpP, h2⟩, hpc⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [hg₁size c, hg₂size c] at this
      have := hab c
      omega)
    (sum_sliceSize hI hev)
  -- stage facts on the whole of `P`
  have hg₁fP : ∀ x, x ∉ P₁ → g₁ x = σ x := hg₁f
  have hg₂fP : ∀ x, x ∉ Q₂ → g₂ x = g₁ x := hg₂f
  -- `σ`-degrees
  have hσd₁ : ∀ c, edgeDeg (P.filter fun p => σ p = c) w₁ = #(P₁.filter fun p => σ p = c) := by
    intro c
    unfold edgeDeg
    congr 1
    ext p
    simp only [mem_filter, hP₁, hat₁]
    tauto
  have hσd₂ : ∀ c, edgeDeg (P.filter fun p => σ p = c) w₂ = #(P₂.filter fun p => σ p = c) := by
    intro c
    unfold edgeDeg
    congr 1
    ext p
    simp only [mem_filter, hP₂, hat₂]
    tauto
  -- stage 1 changes only `P₁`, stage 2 only `Q₂`, stage 3 only `Q₃`
  have hP₁P : P₁ ⊆ P := filter_subset _ _
  have hQ₂P : Q₂ ⊆ P := hQ₂P₂.trans (filter_subset _ _)
  have c₁ := fun c => card_filter_changed hP₁P hg₁fP c
  have c₂ := fun c => card_filter_changed hQ₂P hg₂fP c
  have c₂' := fun c => card_filter_changed hQ₂P₂ hg₂fP c
  have c₃ := fun c => card_filter_changed hQ₃P hg₃f c
  -- the `w₂`-pairs labelled `c` by stage 1 versus by `σ`
  have hP₂g₁ : ∀ c, #(P₂.filter fun p => σ p = c) ≤ #(P₂.filter fun p => g₁ p = c) + 1 ∧
      #(P₂.filter fun p => g₁ p = c) ≤ #(P₂.filter fun p => σ p = c) + 1 := by
    intro c
    have hY : (P₂.filter fun p => g₁ p ≠ σ p) ⊆ P := fun p hp =>
      (mem_filter.mp (mem_filter.mp hp).1).1
    have hY' : ∀ p ∈ P₂.filter (fun p => g₁ p ≠ σ p), at₁ p ∧ at₂ p := by
      intro p hp
      obtain ⟨hp2, hne⟩ := mem_filter.mp hp
      refine ⟨?_, (mem_filter.mp hp2).2⟩
      by_contra h
      exact hne (hg₁fP p fun hp1 => h (mem_filter.mp hp1).2)
    have h1 := hboth' _ hY hY'
    constructor
    · have hsub : P₂.filter (fun p => σ p = c) ⊆
          (P₂.filter fun p => g₁ p = c) ∪ (P₂.filter fun p => g₁ p ≠ σ p) := by
        intro p hp
        obtain ⟨hp2, hpc⟩ := mem_filter.mp hp
        by_cases h : g₁ p = σ p
        · exact mem_union_left _ (mem_filter.mpr ⟨hp2, h.trans hpc⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp2, h⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    · have hsub : P₂.filter (fun p => g₁ p = c) ⊆
          (P₂.filter fun p => σ p = c) ∪ (P₂.filter fun p => g₁ p ≠ σ p) := by
        intro p hp
        obtain ⟨hp2, hpc⟩ := mem_filter.mp hp
        by_cases h : g₁ p = σ p
        · exact mem_union_left _ (mem_filter.mpr ⟨hp2, h.symm.trans hpc⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hp2, h⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
  refine ⟨g₃, hg₃size, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · -- degrees of `w₁`
    rw [← hg₁size c]
    unfold edgeDeg
    congr 1
    ext p
    simp only [mem_filter, hP₁, hat₁]
    constructor
    · rintro ⟨⟨hpP, hpc⟩, hw⟩
      have hp1 : p ∈ P₁ := mem_filter.mpr ⟨hpP, hw⟩
      have : g₃ p = g₂ p := hg₃f p fun hq => (mem_filter.mp hq).2.1 hw
      exact ⟨⟨hpP, hw⟩, by rw [← hg₂P₁ p hp1, ← this]; exact hpc⟩
    · rintro ⟨⟨hpP, hw⟩, hpc⟩
      have hp1 : p ∈ P₁ := mem_filter.mpr ⟨hpP, hw⟩
      have : g₃ p = g₂ p := hg₃f p fun hq => (mem_filter.mp hq).2.1 hw
      exact ⟨⟨hpP, by rw [this, hg₂P₁ p hp1]; exact hpc⟩, hw⟩
  · -- degrees of `w₂`
    rw [← hg₂size c]
    unfold edgeDeg
    congr 1
    ext p
    simp only [mem_filter, hP₂, hat₂]
    constructor
    · rintro ⟨⟨hpP, hpc⟩, hw⟩
      have : g₃ p = g₂ p := hg₃f p fun hq => (mem_filter.mp hq).2.2 hw
      exact ⟨⟨hpP, hw⟩, by rw [← this]; exact hpc⟩
    · rintro ⟨⟨hpP, hw⟩, hpc⟩
      have : g₃ p = g₂ p := hg₃f p fun hq => (mem_filter.mp hq).2.2 hw
      exact ⟨⟨hpP, by rw [this]; exact hpc⟩, hw⟩
  · -- inflow
    have hchain : P.filter (fun p => g₃ p = c ∧ σ p ≠ c) ⊆
        (P.filter fun p => g₁ p = c ∧ σ p ≠ c) ∪ (P.filter fun p => g₂ p = c ∧ g₁ p ≠ c) ∪
          (P.filter fun p => g₃ p = c ∧ g₂ p ≠ c) := by
      intro p hp
      obtain ⟨hpP, h3, hσ⟩ := mem_filter.mp hp
      by_cases h2 : g₂ p = c
      · by_cases h1 : g₁ p = c
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpP, h1, hσ⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpP, h2, h1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h3, h2⟩)
    have hb1 := card_le_card hchain
    have hb2 := card_union_le ((P.filter fun p => g₁ p = c ∧ σ p ≠ c) ∪
      (P.filter fun p => g₂ p = c ∧ g₁ p ≠ c)) (P.filter fun p => g₃ p = c ∧ g₂ p ≠ c)
    have hb3 := card_union_le (P.filter fun p => g₁ p = c ∧ σ p ≠ c)
      (P.filter fun p => g₂ p = c ∧ g₁ p ≠ c)
    -- stage 1
    have s1 : #(P.filter fun p => g₁ p = c ∧ σ p ≠ c) = a₁ c - #(P₁.filter fun p => σ p = c) := by
      rw [(c₁ c).1]; exact hg₁in c
    have s1o : #(P.filter fun p => σ p = c ∧ g₁ p ≠ c) = #(P₁.filter fun p => σ p = c) - a₁ c := by
      rw [(c₁ c).2]; exact hg₁out c
    -- stage 2
    have s2 : #(P.filter fun p => g₂ p = c ∧ g₁ p ≠ c) = a₂ c - #(P₂.filter fun p => g₁ p = c) := by
      rw [(c₂ c).1, ← (c₂' c).1]; exact hg₂in c
    have s2o : #(P.filter fun p => g₁ p = c ∧ g₂ p ≠ c) = #(P₂.filter fun p => g₁ p = c) - a₂ c := by
      rw [(c₂ c).2, ← (c₂' c).2]; exact hg₂out c
    -- stage 3
    have s3 := hg₃in c
    -- the count of `g₂`-labels `c`
    have hcnt : #(P.filter fun p => σ p = c) ≤ #(P.filter fun p => g₂ p = c) +
        #(P.filter fun p => σ p = c ∧ g₁ p ≠ c) + #(P.filter fun p => g₁ p = c ∧ g₂ p ≠ c) := by
      have hsub : P.filter (fun p => σ p = c) ⊆ (P.filter fun p => g₂ p = c) ∪
          (P.filter fun p => σ p = c ∧ g₁ p ≠ c) ∪ (P.filter fun p => g₁ p = c ∧ g₂ p ≠ c) := by
        intro p hp
        obtain ⟨hpP, hσ⟩ := mem_filter.mp hp
        by_cases h2 : g₂ p = c
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpP, h2⟩))
        · by_cases h1 : g₁ p = c
          · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h1, h2⟩)
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpP, hσ, h1⟩))
      refine (card_le_card hsub).trans ?_
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h22 := hP₂g₁ c
    rw [hσd₁ c, hσd₂ c]
    omega
  · -- outflow
    have hchain : P.filter (fun p => σ p = c ∧ g₃ p ≠ c) ⊆
        (P.filter fun p => σ p = c ∧ g₁ p ≠ c) ∪ (P.filter fun p => g₁ p = c ∧ g₂ p ≠ c) ∪
          (P.filter fun p => g₂ p = c ∧ g₃ p ≠ c) := by
      intro p hp
      obtain ⟨hpP, hσ, h3⟩ := mem_filter.mp hp
      by_cases h1 : g₁ p = c
      · by_cases h2 : g₂ p = c
        · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h2, h3⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpP, h1, h2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpP, hσ, h1⟩))
    have hb1 := card_le_card hchain
    have hb2 := card_union_le ((P.filter fun p => σ p = c ∧ g₁ p ≠ c) ∪
      (P.filter fun p => g₁ p = c ∧ g₂ p ≠ c)) (P.filter fun p => g₂ p = c ∧ g₃ p ≠ c)
    have hb3 := card_union_le (P.filter fun p => σ p = c ∧ g₁ p ≠ c)
      (P.filter fun p => g₁ p = c ∧ g₂ p ≠ c)
    have s1o : #(P.filter fun p => σ p = c ∧ g₁ p ≠ c) = #(P₁.filter fun p => σ p = c) - a₁ c := by
      rw [(c₁ c).2]; exact hg₁out c
    have s1 : #(P.filter fun p => g₁ p = c ∧ σ p ≠ c) = a₁ c - #(P₁.filter fun p => σ p = c) := by
      rw [(c₁ c).1]; exact hg₁in c
    have s2o : #(P.filter fun p => g₁ p = c ∧ g₂ p ≠ c) = #(P₂.filter fun p => g₁ p = c) - a₂ c := by
      rw [(c₂ c).2, ← (c₂' c).2]; exact hg₂out c
    have s2 : #(P.filter fun p => g₂ p = c ∧ g₁ p ≠ c) = a₂ c - #(P₂.filter fun p => g₁ p = c) := by
      rw [(c₂ c).1, ← (c₂' c).1]; exact hg₂in c
    have s3o := hg₃out c
    have hcnt : #(P.filter fun p => g₂ p = c) ≤ #(P.filter fun p => σ p = c) +
        #(P.filter fun p => g₁ p = c ∧ σ p ≠ c) + #(P.filter fun p => g₂ p = c ∧ g₁ p ≠ c) := by
      have hsub : P.filter (fun p => g₂ p = c) ⊆ (P.filter fun p => σ p = c) ∪
          (P.filter fun p => g₁ p = c ∧ σ p ≠ c) ∪ (P.filter fun p => g₂ p = c ∧ g₁ p ≠ c) := by
        intro p hp
        obtain ⟨hpP, h2⟩ := mem_filter.mp hp
        by_cases h1 : g₁ p = c
        · by_cases hσ : σ p = c
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpP, hσ⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpP, h1, hσ⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hpP, h2, h1⟩)
      refine (card_le_card hsub).trans ?_
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h22 := hP₂g₁ c
    rw [hσd₁ c, hσd₂ c]
    omega

end Crit

end CKLOT
