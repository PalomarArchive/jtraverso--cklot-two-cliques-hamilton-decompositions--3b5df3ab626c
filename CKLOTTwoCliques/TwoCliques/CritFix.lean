/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritMove

/-!
# Fixing class sizes with frozen elements (CKLOT, proof of Lemma 3.3.1)

`exists_fix_classes`: a labelling `f` of `P` is changed only on a movable part `M ⊆ P` so that
the classes get prescribed sizes `a c` (possible as long as the frozen part already fits); class
`c` then receives exactly `a c - |P ∩ f⁻¹(c)|` new elements. In the proof of Lemma 3.3.1 this is
applied three times: to the pairs at `w₁` (prescribed degrees of `w₁`), to the pairs at `w₂`
not at `w₁` (prescribed degrees of `w₂`, the pair `w₁w₂` frozen), and to all other pairs
(prescribed slice sizes, the pairs at `w₁`, `w₂` frozen).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

/-- **Fixing the class sizes on a movable part.** -/
theorem exists_fix_classes {X I : Type*} [DecidableEq X] [Fintype I] [DecidableEq I]
    (P : Finset X) (f : X → I) (M : Finset X) (hM : M ⊆ P) (a : I → ℕ)
    (hfz : ∀ c, #((P \ M).filter fun x => f x = c) ≤ a c) (hsum : ∑ c, a c = #P) :
    ∃ g : X → I, (∀ x, x ∉ M → g x = f x) ∧ (∀ c, #(P.filter fun x => g x = c) = a c) ∧
      (∀ c, #(P.filter fun x => g x = c ∧ f x ≠ c) = a c - #(P.filter fun x => f x = c)) ∧
      (∀ c, #(P.filter fun x => f x = c ∧ g x ≠ c) = #(P.filter fun x => f x = c) - a c) := by
  classical
  set fz : I → ℕ := fun c => #((P \ M).filter fun x => f x = c) with hfzdef
  have hfzsum : ∑ c, fz c = #(P \ M) :=
    (card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))).symm
  have hPM : #(P \ M) + #M = #P := by
    rw [card_sdiff_of_subset hM]; have := card_le_card hM; omega
  have hsum' : ∑ c, (a c - fz c) = #M := by
    have : ∑ c, (a c - fz c) + ∑ c, fz c = ∑ c, a c := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hfz c)
    omega
  obtain ⟨g', hg'size, -, hg'out, hg'in⟩ :=
    exists_redistribution M f (fun c => a c - fz c) hsum'
  have hPf : ∀ c, #(P.filter fun x => f x = c) = #(M.filter fun x => f x = c) + fz c := by
    intro c
    rw [hfzdef]
    simp only
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
    congr 1
    ext x
    simp only [mem_filter, mem_union, mem_sdiff]
    by_cases hx : x ∈ M
    · simp [hx, hM hx]
    · simp [hx]
  refine ⟨fun x => if x ∈ M then g' x else f x, fun x hx => by simp [hx], fun c => ?_,
    fun c => ?_, fun c => ?_⟩
  · have hsplit : P.filter (fun x => (if x ∈ M then g' x else f x) = c) =
        M.filter (fun x => g' x = c) ∪ (P \ M).filter fun x => f x = c := by
      ext x
      simp only [mem_filter, mem_union, mem_sdiff]
      by_cases hx : x ∈ M
      · simp [hx, hM hx]
      · simp [hx]
    rw [hsplit, card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff),
      hg'size c]
    exact Nat.sub_add_cancel (hfz c)
  · have hsplit : P.filter (fun x => (if x ∈ M then g' x else f x) = c ∧ f x ≠ c) =
        M.filter fun x => g' x = c ∧ f x ≠ c := by
      ext x
      simp only [mem_filter]
      by_cases hx : x ∈ M
      · simp [hx, hM hx]
      · simp [hx]
    rw [hsplit, hg'in c, hPf c]
    try simp only
    omega
  · have hsplit : P.filter (fun x => f x = c ∧ (if x ∈ M then g' x else f x) ≠ c) =
        M.filter fun x => f x = c ∧ g' x ≠ c := by
      ext x
      simp only [mem_filter]
      by_cases hx : x ∈ M
      · simp [hx, hM hx]
      · simp [hx]
    rw [hsplit, hg'out c, hPf c]
    have h1 := hfz c
    have h2 : fz c = #((P \ M).filter fun x => f x = c) := rfl
    try simp only
    omega

end Crit

end CKLOT
