/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.SlotAssignment

@[expose] public section

/-!
# Slot rows with distinct padding edges

`exists_slot_rows_padding` strengthens `exists_slot_rows`: besides `GoodRows`, the padding pairs
(row entries that are not fictive pairs of their piece) of different pieces, and of different
slots, span different undirected edges (`PadDistinct`), as required by the hypotheses
`s(...) = s(...) → c = c' ∧ k = k'` of `corollary_2_9_5`. The candidate hypothesis is
strengthened accordingly: a candidate must avoid, besides `2T + 2O` vertices, at most `O·T`
forbidden edges (the pairs used by the earlier pieces meeting the support).
-/

namespace CKLOT

open Finset

variable {α : Type*} [DecidableEq α]

/-- Padding entries of different pieces or slots span different undirected edges. -/
def PadDistinct {P T : ℕ} (F : Fin P → Finset (α × α)) {t : ℕ} (ht : t ≤ P)
    (row : Fin t → Fin T → α × α) : Prop :=
  ∀ q k q' k', row q k ∉ F (Fin.castLE ht q) → row q' k' ∉ F (Fin.castLE ht q') →
    s((row q k).1, (row q k).2) = s((row q' k').1, (row q' k').2) → q = q' ∧ k = k'

theorem not_disjoint_pairEnds_of_eq {a b c d : α} (h : s(a, b) = s(c, d)) :
    ¬ Disjoint (pairEnds (a, b)) (pairEnds (c, d)) := by
  intro hd
  have ha : a ∈ pairEnds (c, d) := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact mem_pairEnds.mpr (Or.inl rfl)
    · exact mem_pairEnds.mpr (Or.inr rfl)
  exact disjoint_left.mp hd (mem_pairEnds.mpr (Or.inl rfl)) ha

/-- **Rows with distinct padding edges.** As `exists_slot_rows`, and moreover the padding pairs of
all pieces and slots are pairwise distinct as undirected edges. -/
theorem exists_slot_rows_padding {P T R O : ℕ} (supp : Fin P → Finset α)
    (F Cand : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hFl : ∀ p, ∀ c ∈ F p, c.1 ≠ c.2)
    (hFs : ∀ p, ∀ c ∈ F p, c.1 ∈ supp p ∧ c.2 ∈ supp p)
    (hCs : ∀ p, ∀ c ∈ Cand p, c.1 ∈ supp p ∧ c.2 ∈ supp p)
    (hR : ∀ a, #(univ.filter (fun q => a ∈ supp q)) ≤ R)
    (hO : ∀ p, #(univ.filter (fun q => ¬ Disjoint (supp q) (supp p))) ≤ O)
    (hT : ∀ p, #(F p) + 2*R ≤ T)
    (hCand : ∀ p (W : Finset α) (X : Finset (Sym2 α)), #W ≤ 2*T+2*O → #X ≤ O*T →
      ∃ c ∈ Cand p, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2 ∧ s(c.1, c.2) ∉ X) :
    ∃ row : Fin P → Fin T → α × α, GoodRows F Cand le_rfl row ∧ PadDistinct F le_rfl row := by
  classical
  have hsupp {t : ℕ} {ht : t ≤ P} {row : Fin t → Fin T → α × α} (hg : GoodRows F Cand ht row)
      (q : Fin t) (k : Fin T) :
      (row q k).1 ∈ supp (Fin.castLE ht q) ∧ (row q k).2 ∈ supp (Fin.castLE ht q) := by
    rcases mem_union.mp (hg.1 q k) with h | h
    · exact hFs _ _ h
    · exact hCs _ _ h
  have hPrefix (t : ℕ) (ht : t ≤ P) : ∃ row : Fin t → Fin T → α × α,
      GoodRows F Cand ht row ∧ PadDistinct F ht row := by
    induction t with
    | zero => exact ⟨Fin.elim0, ⟨fun q => q.elim0, fun q => q.elim0, fun q => q.elim0,
        fun q => q.elim0, fun _ q => q.elim0⟩, fun q => q.elim0⟩
    | succ t ih =>
      obtain ⟨prev, hprev, hpd⟩ := ih (Nat.le_of_succ_le ht)
      let p : Fin P := ⟨t, ht⟩
      let U (k : Fin T) : Finset α := univ.image (fun q : Fin t => (prev q k).1)
      let E (k : Fin T) : Finset α := univ.image (fun q : Fin t => (prev q k).2)
      have hcast : Function.Injective (Fin.castLE (Nat.le_of_succ_le ht)) :=
        Fin.castLE_injective _
      have hOne1 (q : Fin t) (a : α) : #(univ.filter (fun k => (prev q k).1 = a)) ≤ 1 := by
        apply card_le_one.mpr
        intro k hk l hl
        by_contra hkl
        rw [mem_filter] at hk hl
        exact disjoint_left.mp (hprev.2.2.2.1 q k l hkl) (mem_pairEnds.mpr (Or.inl rfl))
          (mem_pairEnds.mpr (Or.inl (hk.2.trans hl.2.symm)))
      have hOne2 (q : Fin t) (a : α) : #(univ.filter (fun k => (prev q k).2 = a)) ≤ 1 := by
        apply card_le_one.mpr
        intro k hk l hl
        by_contra hkl
        rw [mem_filter] at hk hl
        exact disjoint_left.mp (hprev.2.2.2.1 q k l hkl) (mem_pairEnds.mpr (Or.inr rfl))
          (mem_pairEnds.mpr (Or.inr (hk.2.trans hl.2.symm)))
      have hThrough (a : α) : #(univ.filter (fun q : Fin t =>
          a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q))) ≤ R := by
        refine le_trans ?_ (hR a)
        apply card_le_card_of_injOn (Fin.castLE (Nat.le_of_succ_le ht))
        · intro q hq
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hq ⊢
          exact hq
        · exact hcast.injOn
      have hU1 (a : α) : #(univ.filter (fun k => a ∈ U k)) ≤ R := by
        have hsub : univ.filter (fun k => a ∈ U k) ⊆
            (univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q))).biUnion
              (fun q => univ.filter (fun k => (prev q k).1 = a)) := by
          intro k hk
          simp only [U, mem_filter, mem_univ, true_and, mem_image] at hk
          obtain ⟨q, hq⟩ := hk
          refine mem_biUnion.mpr ⟨q, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact hq ▸ (hsupp hprev q k).1
          · simp only [mem_filter, mem_univ, true_and]
            exact hq
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ q ∈ _, #(univ.filter (fun k => (prev q k).1 = a))
            ≤ ∑ _q ∈ univ.filter (fun q : Fin t =>
                a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q)), 1 :=
              sum_le_sum (fun q _ => hOne1 q a)
          _ ≤ R := by rw [sum_const, smul_eq_mul, mul_one]; exact hThrough a
      have hE1 (a : α) : #(univ.filter (fun k => a ∈ E k)) ≤ R := by
        have hsub : univ.filter (fun k => a ∈ E k) ⊆
            (univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q))).biUnion
              (fun q => univ.filter (fun k => (prev q k).2 = a)) := by
          intro k hk
          simp only [E, mem_filter, mem_univ, true_and, mem_image] at hk
          obtain ⟨q, hq⟩ := hk
          refine mem_biUnion.mpr ⟨q, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            exact hq ▸ (hsupp hprev q k).2
          · simp only [mem_filter, mem_univ, true_and]
            exact hq
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ q ∈ _, #(univ.filter (fun k => (prev q k).2 = a))
            ≤ ∑ _q ∈ univ.filter (fun q : Fin t =>
                a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q)), 1 :=
              sum_le_sum (fun q _ => hOne2 q a)
          _ ≤ R := by rw [sum_const, smul_eq_mul, mul_one]; exact hThrough a
      set Mt := univ.filter (fun q : Fin t =>
          ¬ Disjoint (supp (Fin.castLE (Nat.le_of_succ_le ht) q)) (supp p)) with hMtdef
      have hMeet : #Mt ≤ O := by
        refine le_trans ?_ (hO p)
        apply card_le_card_of_injOn (Fin.castLE (Nat.le_of_succ_le ht))
        · intro q hq
          simp only [hMtdef, coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hq ⊢
          exact hq
        · exact hcast.injOn
      have hU2 (k : Fin T) : #(U k ∩ supp p) ≤ O := by
        have hsub : U k ∩ supp p ⊆ Mt.image (fun q => (prev q k).1) := by
          intro a ha
          obtain ⟨haU, hap⟩ := mem_inter.mp ha
          simp only [U, mem_image, mem_univ, true_and] at haU
          obtain ⟨q, rfl⟩ := haU
          refine mem_image.mpr ⟨q, ?_, rfl⟩
          simp only [hMtdef, mem_filter, mem_univ, true_and]
          exact not_disjoint_iff.mpr ⟨_, (hsupp hprev q k).1, hap⟩
        exact (card_le_card hsub).trans (card_image_le.trans hMeet)
      have hE2 (k : Fin T) : #(E k ∩ supp p) ≤ O := by
        have hsub : E k ∩ supp p ⊆ Mt.image (fun q => (prev q k).2) := by
          intro a ha
          obtain ⟨haE, hap⟩ := mem_inter.mp ha
          simp only [E, mem_image, mem_univ, true_and] at haE
          obtain ⟨q, rfl⟩ := haE
          refine mem_image.mpr ⟨q, ?_, rfl⟩
          simp only [hMtdef, mem_filter, mem_univ, true_and]
          exact not_disjoint_iff.mpr ⟨_, (hsupp hprev q k).2, hap⟩
        exact (card_le_card hsub).trans (card_image_le.trans hMeet)
      -- the edges of the earlier pieces meeting `supp p` are forbidden as padding
      set X : Finset (Sym2 α) := (Mt ×ˢ (univ : Finset (Fin T))).image
        (fun qk => s((prev qk.1 qk.2).1, (prev qk.1 qk.2).2)) with hXdef
      have hX : #X ≤ O*T := by
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ hMeet
      set Cand' := (Cand p).filter (fun c => s(c.1, c.2) ∉ X) with hCand'def
      have hCs' : ∀ c ∈ Cand', c.1 ∈ supp p ∧ c.2 ∈ supp p := fun c hc =>
        hCs p c (mem_filter.mp hc).1
      have hCand' : ∀ W : Finset α, #W ≤ 2*T+2*O →
          ∃ c ∈ Cand', c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2 := by
        intro W hW
        obtain ⟨c, hc, h1, h2, h3, h4⟩ := hCand p W X hW hX
        exact ⟨c, mem_filter.mpr ⟨hc, h4⟩, h1, h2, h3⟩
      obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := exists_slot_row (supp p) (F p) Cand' U E
        (hFm p) (hFl p) hCs' hU1 hE1 hU2 hE2 (hT p) hCand'
      have hr1' (k : Fin T) : r k ∈ F p ∪ Cand p := by
        rcases mem_union.mp (hr1 k) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.mp h).1
      have hrs (k : Fin T) : (r k).1 ∈ supp p ∧ (r k).2 ∈ supp p := by
        rcases mem_union.mp (hr1 k) with h | h
        · exact hFs p _ h
        · exact hCs' _ h
      have hnew (k : Fin T) (j : Fin t) : (r k).1 ≠ (prev j k).1 ∧ (r k).2 ≠ (prev j k).2 := by
        constructor
        · intro h
          exact (hr5 k).1 (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
        · intro h
          exact (hr5 k).2 (mem_image.mpr ⟨j, mem_univ _, h.symm⟩)
      -- a new padding edge differs from every earlier edge
      have hfresh (k : Fin T) (hk : r k ∉ F p) (j : Fin t) (k' : Fin T) :
          s((r k).1, (r k).2) ≠ s((prev j k').1, (prev j k').2) := by
        intro h
        have hX' : s((r k).1, (r k).2) ∉ X := by
          rcases mem_union.mp (hr1 k) with h' | h'
          · exact (hk h').elim
          · exact (mem_filter.mp h').2
        apply hX'
        rw [h]
        refine mem_image.mpr ⟨(j, k'), mem_product.mpr ⟨?_, mem_univ _⟩, rfl⟩
        simp only [hMtdef, mem_filter, mem_univ, true_and]
        have hm : (r k).1 = (prev j k').1 ∨ (r k).1 = (prev j k').2 := by
          rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        rcases hm with hm | hm
        · exact not_disjoint_iff.mpr ⟨_, (hsupp hprev j k').1, hm ▸ (hrs k).1⟩
        · exact not_disjoint_iff.mpr ⟨_, (hsupp hprev j k').2, hm ▸ (hrs k).1⟩
      refine ⟨Fin.snoc prev r, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro q k
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [Fin.snoc_last]; exact hr1' k
        · rw [Fin.snoc_castSucc]; exact hprev.1 j k
      · intro q
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [Fin.snoc_last]; exact hr2
        · rw [Fin.snoc_castSucc]; exact hprev.2.1 j
      · intro q k
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [Fin.snoc_last]; exact hr3 k
        · rw [Fin.snoc_castSucc]; exact hprev.2.2.1 j k
      · intro q k l hkl
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [Fin.snoc_last]; exact hr4 k l hkl
        · rw [Fin.snoc_castSucc]; exact hprev.2.2.2.1 j k l hkl
      · intro k q q'
        refine Fin.lastCases ?_ (fun j => ?_) q
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) q'
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact hnew k j'
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) q'
          · rw [Fin.snoc_last, Fin.snoc_castSucc]
            exact ⟨(hnew k j).1.symm, (hnew k j).2.symm⟩
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hprev.2.2.2.2 k j j' (fun h' => h (congrArg Fin.castSucc h'))
      · intro q k q' k'
        refine Fin.lastCases ?_ (fun j => ?_) q
        · refine Fin.lastCases ?_ (fun j' => ?_) q'
          · rw [Fin.snoc_last]
            intro _ _ h
            refine ⟨rfl, ?_⟩
            by_contra hkk
            exact not_disjoint_pairEnds_of_eq h (hr4 k k' hkk)
          · rw [Fin.snoc_last, Fin.snoc_castSucc]
            intro hk _ h
            exact (hfresh k hk j' k' h).elim
        · refine Fin.lastCases ?_ (fun j' => ?_) q'
          · rw [Fin.snoc_last, Fin.snoc_castSucc]
            intro _ hk h
            exact (hfresh k' hk j k h.symm).elim
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            intro h1 h2 h
            obtain ⟨hjj, hkk⟩ := hpd j k j' k' h1 h2 h
            exact ⟨congrArg Fin.castSucc hjj, hkk⟩
  exact hPrefix P le_rfl

end CKLOT
