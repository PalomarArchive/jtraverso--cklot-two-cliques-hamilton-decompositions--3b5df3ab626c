/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritOne
public import CKLOTTwoCliques.TwoCliques.NonCrit2

/-!
# The classes of Lemma 3.3.3 as exceptional system candidates

* `equitableMatchings`: Proposition 1.4.5 in the form used by `crit_classes_one` and
  `crit_classes_two` (from `exists_equitable_matchCol`, Vizing's theorem);
* `isClassData_of_isClass`, `isESC_of_isClass`: a class (`IsClass`) is class data in the sense of
  `NonCrit2`, so `classCand A₀ B₀ M C` is a Hamilton exceptional system candidate with `ℓ = 1`
  (exactly two `AB`-connections);
* `classCand_edges_iff`: its edges are exactly the pairs of `M ∪ chPairs C`.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 1.4.5 (bipartite pair sets, `r` colours, `Δ < r`, at most `2r` pairs).** -/
theorem equitableMatchings {S T : Finset V} (hST : Disjoint S T) : EquitableMatchings S T := by
  intro E' r hE' hdeg hcard
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hE0 : E' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p _
      have := hdeg p.1
      omega
    subst hE0
    exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0⟩
  obtain ⟨c, hlt, hM, heq⟩ := exists_equitable_matchCol hST hE' (d := r - 1)
    (fun v => by have := hdeg v; omega)
  have hlt' : ∀ p ∈ E', c p < r := fun p hp => by have := hlt p hp; omega
  have hsum := card_eq_sum_cls hlt'
  refine ⟨fun j => cls E' c j.val, fun j => filter_subset _ _, fun j j' hjj => ?_,
    fun p hp => ⟨⟨c p, hlt' p hp⟩, mem_cls.mpr ⟨hp, rfl⟩⟩,
    fun j p hp p' hp' hne => hM p (mem_cls.mp hp).1 p' (mem_cls.mp hp').1
      ((mem_cls.mp hp).2.trans (mem_cls.mp hp').2.symm) hne, fun j => ?_,
    fun j j' => heq j.val (by omega) j'.val (by omega)⟩
  · rw [disjoint_left]
    intro p hp hp'
    exact hjj (Fin.ext ((mem_cls.mp hp).2.symm.trans (mem_cls.mp hp').2))
  · by_contra h3
    push Not at h3
    have hall : ∀ s ∈ (range r).erase j.val, 2 ≤ #(cls E' c s) := fun s hs => by
      have hs' := mem_range.mp (mem_of_mem_erase hs)
      have := heq j.val (by omega) s (by omega)
      omega
    have h2 : ∑ s ∈ (range r).erase j.val, 2 ≤ ∑ s ∈ (range r).erase j.val, #(cls E' c s) :=
      sum_le_sum hall
    rw [sum_const, card_erase_of_mem (mem_range.mpr j.isLt), card_range, smul_eq_mul] at h2
    have h4 := add_sum_erase (range r) (fun s => #(cls E' c s)) (mem_range.mpr j.isLt)
    try simp only at h4
    omega

theorem sym2_rowPair (S : Finset V) (w x : V) :
    s((rowPair S w x).1, (rowPair S w x).2) = s(w, x) := by
  unfold rowPair
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- A class is class data in the sense of `NonCrit2`. -/
theorem isClassData_of_isClass {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {M : Finset (V × V)} {C : Finset (V × V × V)}
    (h : IsClass (A ∪ A₀) (B ∪ B₀) (A ∪ B) M C) : IsClassData A A₀ B B₀ M C := by
  have hcl : ∀ x, x ∈ A ∪ A₀ → x ∉ A ∪ B → x ∈ A₀ := fun x hx hn => by
    rcases mem_union.mp hx with h | h
    · exact absurd (mem_union_left _ h) hn
    · exact h
  have hcl' : ∀ x, x ∈ B ∪ B₀ → x ∉ A ∪ B → x ∈ B₀ := fun x hx hn => by
    rcases mem_union.mp hx with h | h
    · exact absurd (mem_union_right _ h) hn
    · exact h
  have hB : ∀ x, x ∈ B ∪ B₀ → x ∈ A ∪ B → x ∈ B := fun x hx hc => by
    rcases mem_union.mp hc with h | h
    · rcases mem_union.mp hx with h' | h'
      · exact h'
      · exact absurd h' (disjoint_left.mp hP.hAB₀ h)
    · exact h
  have hA : ∀ x, x ∈ A ∪ A₀ → x ∈ A ∪ B → x ∈ A := fun x hx hc => by
    rcases mem_union.mp hc with h | h
    · exact h
    · rcases mem_union.mp hx with h' | h'
      · exact h'
      · exact absurd h (disjoint_left.mp hP.hA₀B h')
  refine ⟨hP, h.sides, h.matching, fun ch hch => ?_, fun ch hch => (h.cherry ch hch).2.2.2.2.1,
    fun ch hch x hx hxM => ?_, fun ch hch ch' hch' hne => ?_⟩
  · obtain ⟨hs, hc, h1, h2, -, -⟩ := h.cherry ch hch
    rcases hs with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨hcl _ a hc, hB _ b h1, hB _ c h2⟩
    · exact Or.inr ⟨hcl' _ a hc, hA _ b h1, hA _ c h2⟩
  · obtain ⟨p, hp, hxp⟩ := mem_pairVerts.mp hxM
    have hx' : x ∈ ({ch.1, ch.2.1, ch.2.2} : Finset V) := by
      rw [mem_cherryVerts] at hx
      simp only [mem_insert, mem_singleton]
      exact hx
    have := (h.cherry ch hch).2.2.2.2.2 p hp x hx'
    rcases hxp with hxp | hxp
    · exact this.1 hxp
    · exact this.2 hxp
  · exact absurd (card_le_one.mp h.card_C ch hch ch' hch') hne

/-- **A class is a Hamilton exceptional system candidate with `ℓ = 1`.** -/
theorem isESC_of_isClass {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {M : Finset (V × V)} {C : Finset (V × V × V)}
    (h : IsClass (A ∪ A₀) (B ∪ B₀) (A ∪ B) M C) {ε₀ : ℝ} {n : ℕ}
    (hsq : (8 : ℝ) ≤ √ε₀ * n) :
    IsESC A A₀ B B₀ ε₀ n (classCand A₀ B₀ M C) ∧ (classCand A₀ B₀ M C).ℓ = 1 := by
  have hD := isClassData_of_isClass hP h
  have hev : Even #M := by rw [h.card_M]; exact even_two
  refine ⟨isESC_classCand hD hev ?_, ?_⟩
  · have h1 := h.card_M
    have h2 := h.card_C
    have : ((#M + 2 * #C : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : #M + 2 * #C ≤ 4)
    linarith
  · have := classCand_ℓ (A₀ := A₀) (B₀ := B₀) (C := C) hev
    rw [h.card_M] at this
    omega

/-- The edges of the candidate of a class are the pairs of `M ∪ chPairs C`. -/
theorem classCand_edges_iff {A A₀ B B₀ : Finset V} (hP : IsParts A A₀ B B₀)
    {M : Finset (V × V)} {C : Finset (V × V × V)}
    (h : IsClass (A ∪ A₀) (B ∪ B₀) (A ∪ B) M C) {e : Sym2 V} :
    (∃ l ∈ (classCand A₀ B₀ M C).paths, e ∈ pathEdges l) ↔
      ∃ p ∈ M ∪ chPairs (A ∪ A₀) C, e = s(p.1, p.2) := by
  have hD := isClassData_of_isClass hP h
  have hev : Even #M := by rw [h.card_M]; exact even_two
  rw [mem_classCand_edges hD hev]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨ch, hch, he | he⟩)
    · exact ⟨p, mem_union_left _ hp, rfl⟩
    · refine ⟨rowPair (A ∪ A₀) ch.1 ch.2.1, mem_union_right _ (mem_biUnion.mpr
        ⟨ch, hch, by simp⟩), ?_⟩
      rw [sym2_rowPair, he, Sym2.eq_swap]
    · refine ⟨rowPair (A ∪ A₀) ch.1 ch.2.2, mem_union_right _ (mem_biUnion.mpr
        ⟨ch, hch, by simp⟩), ?_⟩
      rw [sym2_rowPair, he]
  · rintro ⟨p, hp, rfl⟩
    rcases mem_union.mp hp with hp | hp
    · exact Or.inl ⟨p, hp, rfl⟩
    · obtain ⟨ch, hch, hp⟩ := mem_biUnion.mp hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Or.inr ⟨ch, hch, Or.inl (by rw [sym2_rowPair, Sym2.eq_swap])⟩
      · exact Or.inr ⟨ch, hch, Or.inr (by rw [sym2_rowPair])⟩

end Crit

end CKLOT
