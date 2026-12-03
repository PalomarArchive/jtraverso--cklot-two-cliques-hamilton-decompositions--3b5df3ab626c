/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritClasses

/-!
# The special candidates of Lemma 3.3.3 (CKLOT)

The first step of the proof of Lemma 3.3.3 builds the candidates `F_s` with two edges and
`d_{F_s}(w) = 1` for `w ∈ W₀` (these give property (b2) of Lemma 2.7.4). We also use them to
absorb all edges between the high-degree vertices and `V₀` (in the memoir these are handled by
a two-step assignment; here the remaining neighbours of the high-degree vertices are then cluster
vertices, which is what `exists_crit_classes` needs).

* `exists_bij_avoid`: Hall's theorem when every element has at most one forbidden partner;
* `exists_pairing`: the pairing of `P` edges at `w₁` with `P` edges at `w₂` (`|W₀| = 2`).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

/-- **A bijection avoiding few forbidden pairs.** If `|X| = |Y| ≥ 2` and every element of `X`
and of `Y` has at most one forbidden partner, then some bijection `X → Y` avoids them. -/
theorem exists_bij_avoid {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β)
    (hXY : #X = #Y) (h2 : 2 ≤ #X) (bad : α → β → Prop) [∀ x, DecidablePred (bad x)]
    [∀ y, DecidablePred fun x => bad x y]
    (hx : ∀ x ∈ X, #(Y.filter (bad x)) ≤ 1) (hy : ∀ y ∈ Y, #(X.filter fun x => bad x y) ≤ 1) :
    ∃ f : α → β, (∀ x ∈ X, f x ∈ Y ∧ ¬ bad x (f x)) ∧ Set.InjOn f X ∧
      ∀ y ∈ Y, ∃ x ∈ X, f x = y := by
  classical
  set t : X → Finset β := fun x => Y.filter fun y => ¬ bad x.1 y with ht
  have hhall : ∀ s : Finset X, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx'⟩
    · simp
    by_cases hs : #s < #X
    · refine le_trans ?_ (card_le_card (subset_biUnion_of_mem t hx'))
      have h1 := hx x.1 x.2
      have : #(Y.filter fun y => ¬ bad x.1 y) + #(Y.filter (bad x.1)) = #Y := by
        rw [add_comm]; exact card_filter_add_card_filter_not _
      simp only [ht]
      omega
    · have hsY : Y ⊆ s.biUnion t := by
        intro y hy'
        have hsu : s = univ := eq_univ_of_card s (by
          have h1 := card_le_univ s; rw [Fintype.card_coe] at h1 ⊢; omega)
        have hfew := hy y hy'
        have : #(X.filter fun x => ¬ bad x y) ≥ 1 := by
          have := card_filter_add_card_filter_not (s := X) (fun x => bad x y)
          omega
        obtain ⟨z, hz⟩ := card_pos.mp this
        rw [mem_filter] at hz
        refine mem_biUnion.mpr ⟨⟨z, hz.1⟩, by rw [hsu]; exact mem_univ _, ?_⟩
        simp only [ht, mem_filter]
        exact ⟨hy', hz.2⟩
      refine le_trans ?_ (card_le_card hsY)
      have := card_le_univ s
      rw [Fintype.card_coe] at this
      omega
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  obtain ⟨y0, -⟩ : Y.Nonempty := card_pos.mp (by omega)
  refine ⟨fun a => if h : a ∈ X then f ⟨a, h⟩ else y0, ?_, ?_, ?_⟩
  · intro x hx
    simp only [hx, dif_pos]
    have := hfmem ⟨x, hx⟩
    simp only [ht, mem_filter] at this
    exact this
  · intro a ha b hb h
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at h
    exact congrArg Subtype.val (hfinj h)
  · intro y hy
    have himg : (univ : Finset X).image f ⊆ Y := fun z hz => by
      obtain ⟨x, -, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp (hfmem x)).1
    have hc : #((univ : Finset X).image f) = #Y := by
      rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_coe, hXY]
    have := eq_of_subset_of_card_le himg hc.ge
    rw [← this] at hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact ⟨x.1, x.2, by simp [x.2]⟩

/-- **The pairing of the special candidates (`|W₀| = 2`).** Given candidate partner sets
`N₁ ∌ w₂` of `w₁` and `N₂ ∌ w₁` of `w₂` with at least `P ≥ 2` elements, and prescribed subsets
`Y₁ ⊆ N₁`, `Y₂ ⊆ N₂` of size at most `P`, there are `Y_i ⊆ Z_i ⊆ N_i` of size `P` and a
bijection `φ : Z₁ → Z₂` without fixed points; the special candidates are
`{w₁ z, w₂ φ(z)}`, `z ∈ Z₁`. -/
theorem exists_pairing {V : Type*} [DecidableEq V] (N₁ N₂ Y₁ Y₂ : Finset V) (P : ℕ)
    (hY₁ : Y₁ ⊆ N₁) (hY₂ : Y₂ ⊆ N₂) (h₁ : #Y₁ ≤ P) (h₂ : #Y₂ ≤ P) (hN₁ : P ≤ #N₁)
    (hN₂ : P ≤ #N₂) (hP : 2 ≤ P) :
    ∃ Z₁ Z₂ : Finset V, ∃ φ : V → V, Y₁ ⊆ Z₁ ∧ Z₁ ⊆ N₁ ∧ Y₂ ⊆ Z₂ ∧ Z₂ ⊆ N₂ ∧ #Z₁ = P ∧
      (∀ z ∈ Z₁, φ z ∈ Z₂ ∧ φ z ≠ z) ∧ Set.InjOn φ Z₁ ∧ ∀ y ∈ Z₂, ∃ z ∈ Z₁, φ z = y := by
  classical
  obtain ⟨Z₁, hYZ₁, hZN₁, hZ₁⟩ := exists_subsuperset_card_eq hY₁ h₁ hN₁
  obtain ⟨Z₂, hYZ₂, hZN₂, hZ₂⟩ := exists_subsuperset_card_eq hY₂ h₂ hN₂
  obtain ⟨φ, hφ, hinj, hsurj⟩ := exists_bij_avoid Z₁ Z₂ (by omega) (by omega)
    (fun z y => z = y)
    (fun z _ => card_le_one.mpr fun a ha b hb => by
      rw [mem_filter] at ha hb; exact ha.2.symm.trans hb.2)
    (fun y _ => card_le_one.mpr fun a ha b hb => by
      rw [mem_filter] at ha hb; exact ha.2.trans hb.2.symm)
  exact ⟨Z₁, Z₂, φ, hYZ₁, hZN₁, hYZ₂, hZN₂, hZ₁,
    fun z hz => ⟨(hφ z hz).1, fun h => (hφ z hz).2 h.symm⟩, hinj, hsurj⟩

/-- **The partners of the special candidates (`|W₀| = 1`).** If every `z ∈ Z` avoids at least
`|Z|` pairs of `E`, then distinct pairs `f z ∈ E` avoiding `z` can be chosen. -/
theorem exists_partners {V : Type*} [DecidableEq V] (Z : Finset V) (E : Finset (V × V))
    (h : ∀ z ∈ Z, #Z ≤ #(E.filter fun p => p.1 ≠ z ∧ p.2 ≠ z)) :
    ∃ f : V → V × V, (∀ z ∈ Z, f z ∈ E ∧ (f z).1 ≠ z ∧ (f z).2 ≠ z) ∧ Set.InjOn f Z := by
  classical
  set t : Z → Finset (V × V) := fun z => E.filter fun p => p.1 ≠ z.1 ∧ p.2 ≠ z.1 with ht
  have hhall : ∀ s : Finset Z, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · simp
    refine le_trans ?_ (le_trans (h z.1 z.2) (card_le_card (subset_biUnion_of_mem t hz)))
    have := card_le_univ s
    simpa using this
  obtain ⟨f, hfinj, hfmem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨fun a => if ha : a ∈ Z then f ⟨a, ha⟩ else (a, a), ?_, ?_⟩
  · intro z hz
    simp only [hz, dif_pos]
    have := hfmem ⟨z, hz⟩
    simp only [ht, mem_filter] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  · intro a ha b hb hab
    simp only [mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at hab
    exact congrArg Subtype.val (hfinj hab)

end Crit

end CKLOT
