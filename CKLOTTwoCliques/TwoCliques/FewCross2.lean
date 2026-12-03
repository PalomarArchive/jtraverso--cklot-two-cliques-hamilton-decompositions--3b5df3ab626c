/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ManyHES

/-!
# Distributing the edges at one exceptional vertex (CKLOT, proofs of Lemmas 3.2.4 and 3.2.5)

At an exceptional vertex `v` the edges to its own side have to be distributed among the
exceptional systems: every system has one or two *slots* (one if `v` already lies on the
matching of the system, two otherwise), and the slots must receive distinct neighbours of `v`
outside the vertex set `X` of the system built so far, covering all neighbours. Slots of a
localized system with class `i` must receive vertices of the cluster `C i`.

* `exists_bij_of_half`: Hall's theorem for two sides of equal size `k` in which every slot sees all
  but `a` vertices and every vertex is seen by all but `b` slots, `a + b ≤ k`;
* `exists_slot_choice`: first the localized slots (one system of distinct representatives per
  class, Lemma 3.2.4), then the pool slots (`exists_bij_of_half`, Lemma 3.2.5).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hall's theorem with large degrees.** Let `|S| = |R| = k`, let every `x ∈ S` be admissible
for all but at most `a` elements of `R`, and every `y ∈ R` for all but at most `b` elements of `S`,
with `a + b ≤ k`. Then there is a bijection `S → R` along admissible pairs. -/
theorem exists_bij_of_half {κ : Type*} [DecidableEq κ] (S : Finset κ) (R : Finset V)
    (X : κ → Finset V) (d : V) (hcard : #S = #R) {a b : ℕ} (hX : ∀ x ∈ S, #(R ∩ X x) ≤ a)
    (hY : ∀ y ∈ R, #(S.filter fun x => y ∈ X x) ≤ b) (hab : a + b ≤ #S) :
    ∃ f : κ → V, (∀ x ∈ S, f x ∈ R ∧ f x ∉ X x) ∧ Set.InjOn f S ∧ ∀ y ∈ R, ∃ x ∈ S, f x = y := by
  classical
  set t : S → Finset V := fun x => R \ X x.1 with ht
  have hhall : ∀ T : Finset S, #T ≤ #(T.biUnion t) := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    by_cases hT : #T + a ≤ #S
    · have h1 : #R - a ≤ #(t x₀) := by
        have h2 := hX x₀.1 x₀.2
        show #R - a ≤ #(R \ X x₀.1)
        have : #(R \ X x₀.1) = #R - #(R ∩ X x₀.1) := by
          rw [← card_sdiff_add_card_inter R (X x₀.1)]; omega
        omega
      exact (by omega : #T ≤ #R - a).trans (h1.trans (card_le_card (subset_biUnion_of_mem t hx₀)))
    · -- every element of `R` is admissible for some element of `T`
      have hall : R ⊆ T.biUnion t := by
        intro y hy
        by_contra hcon
        have hsub : (T.map (Function.Embedding.subtype _)) ⊆ S.filter fun x => y ∈ X x := by
          intro x hx
          obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
          refine mem_filter.mpr ⟨x'.2, ?_⟩
          by_contra hyx
          exact hcon (mem_biUnion.mpr ⟨x', hx', mem_sdiff.mpr ⟨hy, hyx⟩⟩)
        have := (card_le_card hsub).trans (hY y hy)
        rw [card_map] at this
        omega
      have hTS : #T ≤ #S := by
        calc #T ≤ #(univ : Finset S) := card_le_univ T
          _ = #S := by simp
      exact hTS.trans (hcard ▸ card_le_card hall)
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  set F : κ → V := fun x => if h : x ∈ S then f ⟨x, h⟩ else d with hF
  have hFS : ∀ x (h : x ∈ S), F x = f ⟨x, h⟩ := fun x h => by simp [hF, h]
  have hmem : ∀ x ∈ S, F x ∈ R ∧ F x ∉ X x := by
    intro x hx
    rw [hFS x hx]
    exact mem_sdiff.mp (hft ⟨x, hx⟩)
  have hinj : Set.InjOn F S := by
    intro x hx y hy hxy
    rw [hFS x hx, hFS y hy] at hxy
    exact congrArg Subtype.val (hfinj hxy)
  refine ⟨F, hmem, hinj, ?_⟩
  have himg : S.image F = R := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (hmem x hx).1
    · rw [card_image_of_injOn hinj, hcard]
  intro y hy
  rw [← himg] at hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact ⟨x, hx, rfl⟩

/-- **The choice at one vertex.** The slots `S` (classes `cls x`, `none` for the pool) receive
distinct elements of `R`, avoiding the forbidden sets `X x` (of size at most `a`), every element
of `R` is used, and a slot of class `i` receives an element of `C i`. Conditions: every class `i`
has at most `|R ∩ C i| - a` slots, and every `y ∈ R` is forbidden for at most `b` pool slots,
where `a + b` is at most the number of pool slots. -/
theorem exists_slot_choice {κ : Type*} [DecidableEq κ] {K : ℕ} (S : Finset κ) (R : Finset V)
    (X : κ → Finset V) (cls : κ → Option (Fin K)) (C : Fin K → Finset V)
    (hC : Pairwise fun i j => Disjoint (C i) (C j)) (d : V) (hcard : #S = #R) {a b : ℕ}
    (hX : ∀ x ∈ S, #(X x) ≤ a)
    (hloc : ∀ i, #(S.filter fun x => cls x = some i) + a ≤ #(R ∩ C i))
    (hY : ∀ y ∈ R, #(S.filter fun x => cls x = none ∧ y ∈ X x) ≤ b)
    (hab : a + b ≤ #(S.filter fun x => cls x = none)) :
    ∃ p : κ → V, (∀ x ∈ S, p x ∈ R ∧ p x ∉ X x) ∧
      (∀ x ∈ S, ∀ i, cls x = some i → p x ∈ C i) ∧ Set.InjOn p S ∧
      ∀ y ∈ R, ∃ x ∈ S, p x = y := by
  classical
  set Si : Fin K → Finset κ := fun i => S.filter fun x => cls x = some i with hSi
  -- the localized slots, class by class
  have hF : ∀ i, ∃ F : Si i → V, Function.Injective F ∧ ∀ x, F x ∈ (R ∩ C i) \ X x.1 := by
    intro i
    refine exists_injective_of_le_card (fun x : Si i => (R ∩ C i) \ X x.1) fun x => ?_
    have hx := (mem_filter.mp x.2).1
    have h1 := le_card_sdiff (X x.1) (R ∩ C i)
    have h2 := hX x.1 hx
    have h3 := hloc i
    rw [Fintype.card_coe]
    have hSil : #(Si i) = #(S.filter fun x => cls x = some i) := rfl
    omega
  choose F hFinj hFmem using hF
  set p1 : κ → V := fun x => if h : ∃ i, x ∈ Si i then F h.choose ⟨x, h.choose_spec⟩ else d
    with hp1
  have hp1eq : ∀ i x (hx : x ∈ Si i), p1 x = F i ⟨x, hx⟩ := by
    intro i x hx
    have h : ∃ i, x ∈ Si i := ⟨i, hx⟩
    have key : ∀ j (hj : x ∈ Si j), j = i → F j ⟨x, hj⟩ = F i ⟨x, hx⟩ := by
      rintro j hj rfl; rfl
    simp only [hp1, h, ↓reduceDIte]
    refine key _ _ ?_
    have h1 := (mem_filter.mp h.choose_spec).2
    have h2 := (mem_filter.mp hx).2
    exact Option.some_injective _ (h1.symm.trans h2)
  have hp1mem : ∀ x ∈ S, ∀ i, cls x = some i → p1 x ∈ (R ∩ C i) \ X x := by
    intro x hx i hi
    have hxi : x ∈ Si i := mem_filter.mpr ⟨hx, hi⟩
    rw [hp1eq i x hxi]
    exact hFmem i ⟨x, hxi⟩
  set L := S.filter fun x => cls x ≠ none with hL
  set P := S.filter fun x => cls x = none with hP
  have hp1inj : Set.InjOn p1 L := by
    intro x hx y hy hxy
    rw [hL, coe_filter, Set.mem_ofPred_eq] at hx hy
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hx.2
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hy.2
    have h1 := hp1mem x hx.1 i hi
    have h2 := hp1mem y hy.1 j hj
    by_cases hij : i = j
    · subst hij
      have hxi : x ∈ Si i := mem_filter.mpr ⟨hx.1, hi⟩
      have hyi : y ∈ Si i := mem_filter.mpr ⟨hy.1, hj⟩
      rw [hp1eq i x hxi, hp1eq i y hyi] at hxy
      exact congrArg Subtype.val (hFinj i hxy)
    · have hxi : p1 x ∈ C i := (mem_inter.mp (mem_sdiff.mp h1).1).2
      have hyj : p1 y ∈ C j := (mem_inter.mp (mem_sdiff.mp h2).1).2
      rw [hxy] at hxi
      exact absurd hyj (disjoint_left.mp (hC hij) hxi)
  set I1 := L.image p1 with hI1
  have hI1R : I1 ⊆ R := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hL, mem_filter] at hx
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hx.2
    exact (mem_inter.mp (mem_sdiff.mp (hp1mem x hx.1 i hi)).1).1
  have hI1c : #I1 = #L := card_image_of_injOn hp1inj
  set R' := R \ I1 with hR'
  have hLP : #L + #P = #S := by
    have := card_filter_add_card_filter_not (s := S) (fun x => cls x = none)
    rw [hL, hP]
    simp only [ne_eq]
    omega
  have hR'c : #R' = #R - #L := by rw [hR', card_sdiff_of_subset hI1R, hI1c]
  have hPR : #P = #R' := by omega
  obtain ⟨f2, hf2mem, hf2inj, hf2onto⟩ := exists_bij_of_half P R' X d hPR (a := a) (b := b)
    (fun x hx => (card_le_card inter_subset_right).trans (hX x (mem_filter.mp hx).1))
    (fun y hy => by
      rw [hP, filter_filter]
      exact hY y (mem_sdiff.mp hy).1) hab
  refine ⟨fun x => if cls x = none then f2 x else p1 x, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hc : cls x = none
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hf2mem x (mem_filter.mpr ⟨hx, hc⟩)
      exact ⟨(mem_sdiff.mp h1).1, h2⟩
    · simp only [hc, ↓reduceIte]
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hc
      have h := hp1mem x hx i hi
      exact ⟨(mem_inter.mp (mem_sdiff.mp h).1).1, (mem_sdiff.mp h).2⟩
  · intro x hx i hi
    have hc : cls x ≠ none := by rw [hi]; exact Option.some_ne_none i
    simp only [hc, ↓reduceIte]
    exact (mem_inter.mp (mem_sdiff.mp (hp1mem x hx i hi)).1).2
  · intro x hx y hy hxy
    simp only at hxy
    by_cases hcx : cls x = none <;> by_cases hcy : cls y = none <;>
      simp only [hcx, hcy, ↓reduceIte] at hxy
    · exact hf2inj (mem_filter.mpr ⟨hx, hcx⟩) (mem_filter.mpr ⟨hy, hcy⟩) hxy
    · have h1 := (hf2mem x (mem_filter.mpr ⟨hx, hcx⟩)).1
      exact absurd (hxy ▸ mem_image_of_mem p1 (mem_filter.mpr ⟨hy, hcy⟩)) (mem_sdiff.mp h1).2
    · have h1 := (hf2mem y (mem_filter.mpr ⟨hy, hcy⟩)).1
      exact absurd (hxy.symm ▸ mem_image_of_mem p1 (mem_filter.mpr ⟨hx, hcx⟩)) (mem_sdiff.mp h1).2
    · exact hp1inj (mem_filter.mpr ⟨hx, hcx⟩) (mem_filter.mpr ⟨hy, hcy⟩) hxy
  · intro y hy
    by_cases hyI : y ∈ I1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hyI
      have hx' := mem_filter.mp hx
      exact ⟨x, hx'.1, by simp [hx'.2]⟩
    · obtain ⟨x, hx, rfl⟩ := hf2onto y (mem_sdiff.mpr ⟨hy, hyI⟩)
      have hx' := mem_filter.mp hx
      exact ⟨x, hx'.1, by simp [hx'.2]⟩

end CKLOT
