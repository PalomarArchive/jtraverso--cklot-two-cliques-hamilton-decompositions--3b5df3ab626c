/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritPattern
public import CKLOTTwoCliques.TwoCliques.Critical

/-!
# Moving few elements between classes (CKLOT, proof of Lemma 3.3.1)

In the proof of Lemma 3.3.1 the slices of Lemma 2.5.2 have approximately the right number of
edges (and approximately the right degree at the high-degree vertices); a few edges are then
moved between the slices to obtain the exact numbers. `exists_redistribution` is the abstract
step: a labelling `f` of a finite set `P` by classes is changed into a labelling `g` with
prescribed class sizes `a i`, only moving elements out of over-full classes into under-full
ones (so class `i` loses `(c_i - a_i)⁺` and gains `(a_i - c_i)⁺` elements, `c_i = |f⁻¹(i)|`).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

/-- **Redistribution.** Let `f` label the elements of `P` by classes, `c_i = |P ∩ f⁻¹(i)|`, and
let `a` be target sizes with `Σ a_i = |P|`. Then some labelling `g` has class sizes exactly
`a_i`; an element changes its class only from a class with `c > a` to a class with `c < a`,
and class `i` loses exactly `c_i - a_i` and gains exactly `a_i - c_i` elements (truncated). -/
theorem exists_redistribution {X I : Type*} [DecidableEq X] [Fintype I] [DecidableEq I]
    (P : Finset X) (f : X → I) (a : I → ℕ) (hsum : ∑ i, a i = #P) :
    ∃ g : X → I, (∀ i, #(P.filter fun x => g x = i) = a i) ∧
      (∀ x ∈ P, g x ≠ f x →
        a (f x) < #(P.filter fun y => f y = f x) ∧ #(P.filter fun y => f y = g x) < a (g x)) ∧
      (∀ i, #(P.filter fun x => f x = i ∧ g x ≠ i) = #(P.filter fun x => f x = i) - a i) ∧
      (∀ i, #(P.filter fun x => g x = i ∧ f x ≠ i) = a i - #(P.filter fun x => f x = i)) := by
  classical
  set c : I → ℕ := fun i => #(P.filter fun x => f x = i) with hc
  have hcsum : ∑ i, c i = #P := by
    rw [hc]
    exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))).symm
  -- the kept elements of every class
  have hK : ∀ i, ∃ K ⊆ P.filter (fun x => f x = i), #K = min (c i) (a i) := by
    intro i
    obtain ⟨K, -, hK1, hK2⟩ := exists_subsuperset_card_eq
      (empty_subset (P.filter fun x => f x = i)) (by simp) (min_le_left (c i) (a i))
    exact ⟨K, hK1, hK2⟩
  choose K hKsub hKcard using hK
  set R := P.filter fun x => x ∉ K (f x) with hR
  -- the deficits
  have hcardR : Fintype.card R = Fintype.card (Σ i, Fin (a i - c i)) := by
    rw [Fintype.card_coe, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsplit : ∀ i, #(R.filter fun x => f x = i) = c i - a i := by
      intro i
      have : R.filter (fun x => f x = i) = (P.filter fun x => f x = i) \ K i := by
        ext x
        simp only [hR, mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨hx, hK'⟩, rfl⟩; exact ⟨⟨hx, rfl⟩, hK'⟩
        · rintro ⟨⟨hx, rfl⟩, hK'⟩; exact ⟨⟨hx, hK'⟩, rfl⟩
      rw [this, card_sdiff_of_subset (hKsub i), hKcard i]
      simp only [hc]
      omega
    rw [card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x)), sum_congr rfl fun i _ => hsplit i]
    -- Σ (c - a) = Σ (a - c) since Σ c = Σ a
    have h1 : ∑ i, (c i - a i) + ∑ i, a i = ∑ i, (a i - c i) + ∑ i, c i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      omega
    omega
  obtain ⟨e⟩ : Nonempty (R ≃ Σ i, Fin (a i - c i)) := ⟨Fintype.equivOfCardEq hcardR⟩
  set g : X → I := fun x => if hx : x ∈ R then (e ⟨x, hx⟩).1 else f x with hg
  have hgK : ∀ x ∈ P, x ∉ R → g x = f x := fun x _ hx => by simp [hg, hx]
  have hRmem : ∀ x, x ∈ R ↔ x ∈ P ∧ x ∉ K (f x) := fun x => by simp [hR]
  -- an element of `R` comes from an over-full class
  have hRover : ∀ x ∈ R, a (f x) < c (f x) := by
    intro x hx
    obtain ⟨hxP, hxK⟩ := (hRmem x).mp hx
    by_contra hle
    push Not at hle
    have hKall : K (f x) = P.filter fun y => f y = f x := by
      refine eq_of_subset_of_card_le (hKsub _) ?_
      rw [hKcard]
      have hcx : #(P.filter fun y => f y = f x) = c (f x) := rfl
      omega
    apply hxK
    rw [hKall]
    exact mem_filter.mpr ⟨hxP, rfl⟩
  -- the fibres of `e`
  have hfib : ∀ i, #(R.filter fun x => ∃ h : x ∈ R, (e ⟨x, h⟩).1 = i) = a i - c i := by
    intro i
    have : #(R.filter fun x => ∃ h : x ∈ R, (e ⟨x, h⟩).1 = i) =
        Fintype.card {z : Σ i, Fin (a i - c i) // z.1 = i} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ?_
      refine ⟨fun x => ⟨e ⟨x.1, (mem_filter.mp x.2).1⟩, ?_⟩, fun z => ⟨(e.symm z.1).1, ?_⟩,
        ?_, ?_⟩
      · obtain ⟨h, hh⟩ := (mem_filter.mp x.2).2; exact hh
      · refine mem_filter.mpr ⟨(e.symm z.1).2, (e.symm z.1).2, ?_⟩
        simp [z.2]
      · intro x; simp
      · intro z; simp
    rw [this, Fintype.card_subtype]
    have hs : (univ : Finset (Σ i, Fin (a i - c i))).filter (fun z => z.1 = i) =
        ({i} : Finset I).sigma fun _ => univ := by
      ext ⟨i', k⟩; simp
    rw [hs, card_sigma]
    simp
  have hgR : ∀ x (hx : x ∈ R), g x = (e ⟨x, hx⟩).1 := fun x hx => by simp [hg, hx]
  have hRunder : ∀ x ∈ R, c (g x) < a (g x) := by
    intro x hx
    have h := hfib (g x)
    have : 0 < #(R.filter fun y => ∃ h : y ∈ R, (e ⟨y, h⟩).1 = g x) :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hx, (hgR x hx).symm⟩⟩
    omega
  -- the classes of `g`
  have hclass : ∀ i, P.filter (fun x => g x = i) =
      K i ∪ R.filter fun x => ∃ h : x ∈ R, (e ⟨x, h⟩).1 = i := by
    intro i
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hxP, hgx⟩
      by_cases hxR : x ∈ R
      · exact Or.inr ⟨hxR, hxR, (hgR x hxR).symm.trans hgx⟩
      · left
        rw [hgK x hxP hxR] at hgx
        subst hgx
        by_contra hK'
        exact hxR ((hRmem x).mpr ⟨hxP, hK'⟩)
    · rintro (hxK | ⟨hxR, h, hh⟩)
      · have hx := hKsub i hxK
        rw [mem_filter] at hx
        refine ⟨hx.1, ?_⟩
        have : x ∉ R := fun hR' => ((hRmem x).mp hR').2 (by rw [hx.2]; exact hxK)
        rw [hgK x hx.1 this, hx.2]
      · exact ⟨((hRmem x).mp hxR).1, (hgR x hxR).trans hh⟩
  have hdisj : ∀ i, Disjoint (K i) (R.filter fun x => ∃ h : x ∈ R, (e ⟨x, h⟩).1 = i) := by
    intro i
    rw [disjoint_left]
    intro x hxK hxR
    obtain ⟨hxR', -⟩ := mem_filter.mp hxR
    have hx := hKsub i hxK
    rw [mem_filter] at hx
    exact ((hRmem x).mp hxR').2 (by rw [hx.2]; exact hxK)
  refine ⟨g, fun i => ?_, fun x hxP hne => ?_, fun i => ?_, fun i => ?_⟩
  · rw [hclass i, card_union_of_disjoint (hdisj i), hKcard i, hfib i]
    omega
  · have hxR : x ∈ R := by
      by_contra h
      exact hne (hgK x hxP h)
    exact ⟨hRover x hxR, hRunder x hxR⟩
  · -- leaving class `i`: exactly `R ∩ f⁻¹(i)`
    have : P.filter (fun x => f x = i ∧ g x ≠ i) = R.filter fun x => f x = i := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hxP, rfl, hne⟩
        have hxR : x ∈ R := by
          by_contra h
          exact hne (hgK x hxP h)
        exact ⟨hxR, rfl⟩
      · rintro ⟨hxR, rfl⟩
        refine ⟨((hRmem x).mp hxR).1, rfl, fun he => ?_⟩
        have h1 := hRover x hxR
        have h2 := hRunder x hxR
        rw [he] at h2
        omega
    rw [this]
    have h' : R.filter (fun x => f x = i) = (P.filter fun x => f x = i) \ K i := by
      ext x
      simp only [hR, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨hx, hK'⟩, rfl⟩; exact ⟨⟨hx, rfl⟩, hK'⟩
      · rintro ⟨⟨hx, rfl⟩, hK'⟩; exact ⟨⟨hx, hK'⟩, rfl⟩
    rw [h', card_sdiff_of_subset (hKsub i), hKcard i]
    have hci : #(P.filter fun x => f x = i) = c i := rfl
    omega
  · -- entering class `i`: exactly the fibre of `e` over `i`
    have : P.filter (fun x => g x = i ∧ f x ≠ i) =
        R.filter fun x => ∃ h : x ∈ R, (e ⟨x, h⟩).1 = i := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨hxP, hgx, hne⟩
        have hxR : x ∈ R := by
          by_contra h
          exact hne ((hgK x hxP h).symm.trans hgx)
        exact ⟨hxR, hxR, (hgR x hxR).symm.trans hgx⟩
      · rintro ⟨hxR, h, hh⟩
        refine ⟨((hRmem x).mp hxR).1, (hgR x hxR).trans hh, fun he => ?_⟩
        have h1 := hRover x hxR
        have h2 := hRunder x hxR
        rw [hgR x hxR, hh, ← he] at h2
        omega
    rw [this, hfib i]

/-! ### The target sizes (the claim in the proof of Lemma 3.3.1) -/

theorem card_filter_equivFin_lt {I : Type*} [Fintype I] {q : ℕ} (hq : q ≤ Fintype.card I) :
    #((univ : Finset I).filter fun i => (Fintype.equivFin I i).val < q) = q := by
  classical
  have : ((univ : Finset I).filter fun i => (Fintype.equivFin I i).val < q).map
      ((Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding) = range q := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨(Fintype.equivFin I).symm ⟨x, by omega⟩, by simp [hx], by simp⟩
  rw [← card_map, this, card_range]

/-- The slice sizes `b_i ∈ {2⌊e/(2k)⌋, 2⌊e/(2k)⌋ + 2}` (`k = |I|`) with `Σ b_i = e`, `e` even;
the classes with the larger size are those enumerated below `q = (e mod 2k)/2`. -/
noncomputable def sliceSize {I : Type*} [Fintype I] (e : ℕ) (i : I) : ℕ :=
  2 * (e / (2 * Fintype.card I)) +
    if (Fintype.equivFin I i).val < e % (2 * Fintype.card I) / 2 then 2 else 0

/-- The degree targets `a_i ∈ {⌊d/k⌋, ⌊d/k⌋ + 1}` with `Σ a_i = d`. -/
noncomputable def degTarget {I : Type*} [Fintype I] (d : ℕ) (i : I) : ℕ :=
  d / Fintype.card I + if (Fintype.equivFin I i).val < d % Fintype.card I then 1 else 0


/-- `e = 2k⌊e/(2k)⌋ + 2⌊(e mod 2k)/2⌋` for even `e`. -/
theorem even_div_mod_two_mul {e k : ℕ} (he : Even e) :
    e = 2 * k * (e / (2 * k)) + 2 * (e % (2 * k) / 2) := by
  have h1 := Nat.div_add_mod e (2 * k)
  have h2 : e % (2 * k) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; exact Nat.even_iff.mp he
  generalize e / (2 * k) = Y at h1 ⊢
  generalize e % (2 * k) = R at h1 h2 ⊢
  generalize 2 * k * Y = M at h1 ⊢
  omega

theorem sum_sliceSize {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) {e : ℕ} (he : Even e) :
    ∑ i : I, sliceSize e i = e := by
  classical
  have hq : e % (2 * Fintype.card I) / 2 ≤ Fintype.card I := by
    have := Nat.mod_lt e (show 0 < 2 * Fintype.card I by omega); omega
  simp only [sliceSize]
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  rw [← sum_filter, sum_const, card_filter_equivFin_lt hq, smul_eq_mul]
  have key := even_div_mod_two_mul (k := Fintype.card I) he
  linarith

theorem sum_degTarget {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) (d : ℕ) :
    ∑ i : I, degTarget d i = d := by
  classical
  simp only [degTarget]
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
  rw [← sum_filter, sum_const, card_filter_equivFin_lt (Nat.mod_lt d hI).le, smul_eq_mul]
  have := Nat.div_add_mod d (Fintype.card I)
  linarith

/-- **The claim in the proof of Lemma 3.3.1:** if `2d ≤ e`, then `2 a_i ≤ b_i`. -/
theorem two_mul_degTarget_le {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) {e d : ℕ}
    (he : Even e) (hde : 2 * d ≤ e) (i : I) : 2 * degTarget d i ≤ sliceSize e i := by
  simp only [degTarget, sliceSize]
  have hd := (Nat.div_add_mod d (Fintype.card I)).symm
  have he' := even_div_mod_two_mul (k := Fintype.card I) he
  have hp := Nat.mod_lt d hI
  have hqk : e % (2 * Fintype.card I) / 2 < Fintype.card I := by
    have := Nat.mod_lt e (show 0 < 2 * Fintype.card I by omega); omega
  generalize (Fintype.equivFin I i).val = j
  generalize d / Fintype.card I = a at hd ⊢
  generalize d % Fintype.card I = p at hd hp ⊢
  generalize e / (2 * Fintype.card I) = b at he' ⊢
  generalize e % (2 * Fintype.card I) / 2 = q at he' hqk ⊢
  generalize Fintype.card I = k at *
  -- `a ≤ b`, and `p ≤ q` if `a = b`
  have hkab : a ≤ b := by
    by_contra h
    push Not at h
    have : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k h
    nlinarith
  rcases Nat.lt_or_ge a b with h | h
  · split_ifs <;> omega
  · have hab' : a = b := le_antisymm hkab h
    rw [hab'] at hd
    have hpq : p ≤ q := by nlinarith
    split_ifs <;> omega

end Crit

end CKLOT
