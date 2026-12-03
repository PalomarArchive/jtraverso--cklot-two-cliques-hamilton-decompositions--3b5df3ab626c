/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.Pairs
public import OverfullWork.DenseHall
public import Mathlib.Combinatorics.Hall.Basic

@[expose] public section

/-!
# Lemma 2.6.1: the perfect matchings of `J₀`

`exists_perfect_mate`: let `X` have even size, `Q ⊆ X` carry a prescribed perfect matching
`m₀` (e.g. the edge `w₁w₂`), and let `P ⊆ X ∖ Q` be a "poor" part whose vertices have at least
`|P|` neighbours in the "rich" part `R = X ∖ (P ∪ Q)`, where every rich vertex misses at most
`(|R| - 8|P| - 16)/4` vertices of `R`. Then `G[X]` has a perfect matching extending `m₀`.
Matchings are recorded as involutions `m : V → V` (`m v = v` off the matched set).

The poor vertices are matched greedily (Hall's theorem), the rest of `R` is split into two halves
and matched by the dense Hall theorem of PALOMAR-2026-11-22-000032 (`DenseHall.exists_matching_on`).
This is the construction of `J₀` in the proof of Lemma 2.6.1 (greedy matching covering `A₀`, then
Dirac's theorem on the rest of `A'`).
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The involution swapping `S₁` and `S₂` along `e`. -/
noncomputable def swapOf {S₁ S₂ : Finset V} (e : S₁ ≃ S₂) (v : V) : V :=
  if h : v ∈ S₁ then (e ⟨v, h⟩ : V) else if h' : v ∈ S₂ then (e.symm ⟨v, h'⟩ : V) else v

theorem swapOf_of_mem₁ {S₁ S₂ : Finset V} (e : S₁ ≃ S₂) {v : V} (h : v ∈ S₁) :
    swapOf e v = (e ⟨v, h⟩ : V) := by
  simp [swapOf, h]

theorem swapOf_of_mem₂ {S₁ S₂ : Finset V} (hd : Disjoint S₁ S₂) (e : S₁ ≃ S₂) {v : V}
    (h : v ∈ S₂) : swapOf e v = (e.symm ⟨v, h⟩ : V) := by
  have h1 : v ∉ S₁ := fun h1 => disjoint_left.mp hd h1 h
  simp [swapOf, h1, h]

theorem swapOf_of_notMem {S₁ S₂ : Finset V} (e : S₁ ≃ S₂) {v : V} (h1 : v ∉ S₁) (h2 : v ∉ S₂) :
    swapOf e v = v := by
  simp [swapOf, h1, h2]

theorem swapOf_invol {S₁ S₂ : Finset V} (hd : Disjoint S₁ S₂) (e : S₁ ≃ S₂) (v : V) :
    swapOf e (swapOf e v) = v := by
  by_cases h1 : v ∈ S₁
  · rw [swapOf_of_mem₁ e h1, swapOf_of_mem₂ hd e (e ⟨v, h1⟩).2]
    simp
  · by_cases h2 : v ∈ S₂
    · rw [swapOf_of_mem₂ hd e h2, swapOf_of_mem₁ e (e.symm ⟨v, h2⟩).2]
      simp
    · rw [swapOf_of_notMem e h1 h2, swapOf_of_notMem e h1 h2]

theorem swapOf_mem {S₁ S₂ : Finset V} (hd : Disjoint S₁ S₂) (e : S₁ ≃ S₂) {v : V}
    (h : v ∈ S₁ ∪ S₂) : swapOf e v ∈ S₁ ∪ S₂ := by
  rcases mem_union.mp h with h | h
  · rw [swapOf_of_mem₁ e h]; exact mem_union_right _ (e ⟨v, h⟩).2
  · rw [swapOf_of_mem₂ hd e h]; exact mem_union_left _ (e.symm ⟨v, h⟩).2

/-- Gluing two involutions along a set `Y` that the first preserves and the second avoids. -/
def glueMate (Y : Finset V) (m₁ m₂ : V → V) (v : V) : V := if v ∈ Y then m₁ v else m₂ v

theorem glueMate_invol {Y : Finset V} {m₁ m₂ : V → V} (h₁ : ∀ v ∈ Y, m₁ v ∈ Y)
    (h₂ : ∀ v ∉ Y, m₂ v ∉ Y) (i₁ : ∀ v ∈ Y, m₁ (m₁ v) = v) (i₂ : ∀ v ∉ Y, m₂ (m₂ v) = v) (v : V) :
    glueMate Y m₁ m₂ (glueMate Y m₁ m₂ v) = v := by
  unfold glueMate
  by_cases hv : v ∈ Y
  · rw [if_pos hv, if_pos (h₁ v hv), i₁ v hv]
  · rw [if_neg hv, if_neg (h₂ v hv), i₂ v hv]

/-- **Perfect matchings of dense sets** (the `J₀` step of Lemma 2.6.1). -/
theorem exists_perfect_mate (G : SimpleGraph V) [DecidableRel G.Adj] (X Q P : Finset V)
    (m₀ : V → V) (hQX : Q ⊆ X) (hPX : P ⊆ X) (hQP : Disjoint Q P) (hX : Even #X) (hQ : Even #Q)
    (hm₀ : ∀ v ∈ Q, m₀ v ∈ Q ∧ m₀ (m₀ v) = v ∧ G.Adj v (m₀ v))
    (hpoor : ∀ v ∈ P, #P ≤ #(((X \ Q) \ P).filter (G.Adj v)))
    (hrich : ∀ v ∈ (X \ Q) \ P,
      4 * #(((X \ Q) \ P).filter (fun w => ¬ G.Adj v w)) + 8 * #P + 16 ≤ #((X \ Q) \ P)) :
    ∃ m : V → V, (∀ v ∈ X, m v ∈ X ∧ G.Adj v (m v)) ∧ (∀ v, m (m v) = v) ∧
      (∀ v ∉ X, m v = v) ∧ (∀ v ∈ Q, m v = m₀ v) := by
  set R := (X \ Q) \ P with hR
  -- greedy part: an injection `g` of `P` into `R` along edges (Hall)
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun p : P => R.filter (G.Adj p))).mp (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      · calc #s ≤ #(univ : Finset P) := card_le_univ s
          _ = #P := by rw [card_univ, Fintype.card_coe]
          _ ≤ #(R.filter (G.Adj p)) := hpoor p p.2
          _ ≤ #(s.biUnion fun p : P => R.filter (G.Adj p)) :=
              card_le_card (subset_biUnion_of_mem (fun p : P => R.filter (G.Adj p)) hp))
  set S₂ : Finset V := univ.image g with hS₂
  have hgR : ∀ p, g p ∈ R := fun p => (mem_filter.mp (hg p)).1
  have hgadj : ∀ p : P, G.Adj p (g p) := fun p => (mem_filter.mp (hg p)).2
  have hS₂R : S₂ ⊆ R := fun v hv => by
    obtain ⟨p, -, rfl⟩ := mem_image.mp hv
    exact hgR p
  have hcardS₂ : #S₂ = #P := by
    rw [hS₂, card_image_of_injective _ hginj, card_univ, Fintype.card_coe]
  have hRdisj : Disjoint R P := disjoint_left.mpr fun v hv hvP => (mem_sdiff.mp hv).2 hvP
  have hRQ : Disjoint R Q := disjoint_left.mpr fun v hv hvQ =>
    (mem_sdiff.mp (mem_sdiff.mp hv).1).2 hvQ
  have hPS₂ : Disjoint P S₂ := disjoint_left.mpr fun v hvP hv => disjoint_left.mp hRdisj (hS₂R hv) hvP
  let eP : P ≃ S₂ := Equiv.ofBijective (fun p => ⟨g p, mem_image.mpr ⟨p, mem_univ _, rfl⟩⟩)
    ⟨fun p q h => hginj (congrArg Subtype.val h), fun ⟨v, hv⟩ => by
      obtain ⟨p, -, rfl⟩ := mem_image.mp hv
      exact ⟨p, rfl⟩⟩
  -- the rest of `R`, split into two halves
  set R' := R \ S₂ with hR'
  have hcardR : #X = #Q + #P + #R := by
    have h1 : #(X \ Q) = #X - #Q := card_sdiff_of_subset hQX
    have h2 : #R = #(X \ Q) - #P := card_sdiff_of_subset (fun v hv =>
      mem_sdiff.mpr ⟨hPX hv, fun hq => disjoint_left.mp hQP hq hv⟩)
    have h3 := card_le_card hQX
    have h4 : #P ≤ #(X \ Q) := card_le_card (fun v hv =>
      mem_sdiff.mpr ⟨hPX hv, fun hq => disjoint_left.mp hQP hq hv⟩)
    omega
  have hcardR' : #R' = #R - #P := by rw [hR', card_sdiff_of_subset hS₂R, hcardS₂]
  have hPR : #P ≤ #R := hcardS₂ ▸ card_le_card hS₂R
  obtain ⟨k, hk⟩ : ∃ k, #R' = 2 * k := by
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hQ
    exact ⟨a - b - #P, by omega⟩
  obtain ⟨R₁, hR₁, hcR₁⟩ := exists_subset_card_eq (s := R') (n := k) (by omega)
  set R₂ := R' \ R₁ with hR₂
  have hcR₂ : #R₂ = k := by rw [hR₂, card_sdiff_of_subset hR₁]; omega
  have hR₁₂ : Disjoint R₁ R₂ := disjoint_sdiff
  have hR'sub : R' ⊆ R := sdiff_subset
  -- non-neighbours in a half are bounded by the non-neighbours in `R`
  have hmiss : ∀ v ∈ R, ∀ Y ⊆ R, #Y ≤ #(Y.filter fun w => G.Adj v w) +
      #(R.filter fun w => ¬ G.Adj v w) := by
    intro v hv Y hY
    have h1 := card_filter_add_card_filter_not (s := Y) (fun w => G.Adj v w)
    have h2 : #(Y.filter fun w => ¬ G.Adj v w) ≤ #(R.filter fun w => ¬ G.Adj v w) :=
      card_le_card (filter_subset_filter _ hY)
    omega
  obtain ⟨f, hf⟩ := OverfullWork.DenseHall.exists_matching_on R₁ R₂ (fun a b => G.Adj a b)
    (k - k / 2) (by omega) (by omega)
    (fun a ha => by
      have h := hmiss a (hR'sub (hR₁ ha)) R₂ (fun v hv => hR'sub (mem_sdiff.mp hv).1)
      have h2 := hrich a (hR'sub (hR₁ ha))
      have h4 : k - k / 2 ≤ #(R₂.filter fun w => G.Adj a w) := by omega
      convert h4 using 2; ext; simp)
    (fun b hb => by
      have h := hmiss b (hR'sub (mem_sdiff.mp hb).1) R₁ (fun v hv => hR'sub (hR₁ hv))
      have h2 := hrich b (hR'sub (mem_sdiff.mp hb).1)
      have h3 : #(R₁.filter fun a => G.Adj a b) = #(R₁.filter fun w => G.Adj b w) := by
        congr 1; ext a; simp [G.adj_comm]
      have h4 : k - k / 2 ≤ #(R₁.filter fun a => G.Adj a b) := by omega
      convert h4 using 2; ext; simp)
  -- the three pieces
  set SP := P ∪ S₂ with hSP
  set SR := R₁ ∪ R₂ with hSR
  set mP := swapOf eP with hmP
  set mR := swapOf f with hmR
  set m₀' : V → V := fun v => if v ∈ Q then m₀ v else v with hm₀'
  set m := glueMate Q m₀' (glueMate SP mP mR) with hm
  have hSR_R' : SR = R' := by rw [hSR, hR₂]; exact union_sdiff_of_subset hR₁
  have hSPR : Disjoint SP SR := by
    rw [hSR_R', disjoint_left]
    intro v hv hv'
    rcases mem_union.mp hv with h | h
    · exact disjoint_left.mp hRdisj (hR'sub hv') h
    · exact (mem_sdiff.mp hv').2 h
  have hQSP : Disjoint Q SP := by
    rw [disjoint_left]
    intro v hv hv'
    rcases mem_union.mp hv' with h | h
    · exact disjoint_left.mp hQP hv h
    · exact disjoint_left.mp hRQ (hS₂R h) hv
  have hQSR : Disjoint Q SR := by
    rw [hSR_R', disjoint_left]
    exact fun v hv hv' => disjoint_left.mp hRQ (hR'sub hv') hv
  have hX_cover : ∀ v ∈ X, v ∈ Q ∨ v ∈ SP ∨ v ∈ SR := by
    intro v hv
    by_cases hq : v ∈ Q
    · exact Or.inl hq
    by_cases hp : v ∈ P
    · exact Or.inr (Or.inl (mem_union_left _ hp))
    have hvR : v ∈ R := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv, hq⟩, hp⟩
    by_cases hs : v ∈ S₂
    · exact Or.inr (Or.inl (mem_union_right _ hs))
    · exact Or.inr (Or.inr (hSR_R' ▸ mem_sdiff.mpr ⟨hvR, hs⟩))
  have hSPX : SP ⊆ X := fun v hv => by
    rcases mem_union.mp hv with h | h
    · exact hPX h
    · exact (mem_sdiff.mp (mem_sdiff.mp (hS₂R h)).1).1
  have hSRX : SR ⊆ X := fun v hv => by
    rw [hSR_R'] at hv
    exact (mem_sdiff.mp (mem_sdiff.mp (hR'sub hv)).1).1
  -- inner glue: an involution preserving `SP ∪ SR` and the complement of `Q`
  have hmP_mem : ∀ v ∈ SP, mP v ∈ SP := fun v hv => swapOf_mem hPS₂ eP hv
  have hmR_out : ∀ v ∉ SP, mR v ∉ SP := by
    intro v hv
    by_cases h : v ∈ SR
    · exact fun h' => disjoint_left.mp hSPR h' (swapOf_mem hR₁₂ f h)
    · rw [hmR, swapOf_of_notMem f (fun h1 => h (mem_union_left _ h1))
        (fun h2 => h (mem_union_right _ h2))]
      exact hv
  have hinner_inv : ∀ v, glueMate SP mP mR (glueMate SP mP mR v) = v :=
    glueMate_invol hmP_mem hmR_out (fun v _ => swapOf_invol hPS₂ eP v)
      (fun v _ => swapOf_invol hR₁₂ f v)
  have hinner_out : ∀ v ∉ Q, glueMate SP mP mR v ∉ Q := by
    intro v hv
    unfold glueMate
    split_ifs with h
    · exact fun h' => disjoint_left.mp hQSP h' (hmP_mem v h)
    · by_cases h' : v ∈ SR
      · exact fun h'' => disjoint_left.mp hQSR h'' (swapOf_mem hR₁₂ f h')
      · rw [hmR, swapOf_of_notMem f (fun h1 => h' (mem_union_left _ h1))
          (fun h2 => h' (mem_union_right _ h2))]
        exact hv
  have hm_inv : ∀ v, m v = m v := fun v => rfl
  have hinv : ∀ v, m (m v) = v := glueMate_invol (fun v hv => by
      simp only [hm₀', if_pos hv]; exact (hm₀ v hv).1)
    hinner_out (fun v hv => by
      simp only [hm₀', if_pos hv, if_pos (hm₀ v hv).1]; exact (hm₀ v hv).2.1)
    (fun v _ => hinner_inv v)
  refine ⟨m, fun v hv => ?_, hinv, fun v hv => ?_, fun v hv => ?_⟩
  · rcases hX_cover v hv with h | h | h
    · have e : m v = m₀ v := by simp only [hm, glueMate, if_pos h, hm₀', if_pos h]
      rw [e]
      exact ⟨hQX (hm₀ v h).1, (hm₀ v h).2.2⟩
    · have hq : v ∉ Q := fun hq => disjoint_left.mp hQSP hq h
      have e : m v = mP v := by simp only [hm, glueMate, if_neg hq, if_pos h]
      rw [e]
      refine ⟨hSPX (hmP_mem v h), ?_⟩
      rcases mem_union.mp h with h1 | h2
      · rw [hmP, swapOf_of_mem₁ eP h1]
        exact hgadj ⟨v, h1⟩
      · rw [hmP, swapOf_of_mem₂ hPS₂ eP h2]
        have hv' : (eP (eP.symm ⟨v, h2⟩) : V) = v := by rw [Equiv.apply_symm_apply]
        have := hgadj (eP.symm ⟨v, h2⟩)
        rw [show (g (eP.symm ⟨v, h2⟩) : V) = v from hv'] at this
        exact this.symm
    · have hq : v ∉ Q := fun hq => disjoint_left.mp hQSR hq h
      have hp : v ∉ SP := fun hp => disjoint_left.mp hSPR hp h
      have e : m v = mR v := by simp only [hm, glueMate, if_neg hq, if_neg hp]
      rw [e]
      refine ⟨hSRX (swapOf_mem hR₁₂ f h), ?_⟩
      rcases mem_union.mp h with h1 | h2
      · rw [hmR, swapOf_of_mem₁ f h1]
        exact hf ⟨v, h1⟩
      · rw [hmR, swapOf_of_mem₂ hR₁₂ f h2]
        have := hf (f.symm ⟨v, h2⟩)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
  · have hq : v ∉ Q := fun h => hv (hQX h)
    have hp : v ∉ SP := fun h => hv (hSPX h)
    have hr : v ∉ SR := fun h => hv (hSRX h)
    simp only [hm, glueMate, if_neg hq, if_neg hp, hmR]
    exact swapOf_of_notMem f (fun h1 => hr (mem_union_left _ h1))
      (fun h2 => hr (mem_union_right _ h2))
  · simp only [hm, glueMate, if_pos hv, hm₀']

end CKLOT
