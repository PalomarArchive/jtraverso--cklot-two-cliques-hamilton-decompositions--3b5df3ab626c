/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# Assigning shortcut pairs to exceptional slots

Every special path system (piece) must pass through every dummy exceptional vertex `z ∈ Fin T`
exactly once, as `a → z → b` for one of its shortcut pairs `(a, b)`. Its pairs are its fictive
edges plus padding pairs taken from a candidate set. The arcs `a → z` (and `z → b`) of different
pieces must differ, so at every slot the starts (and the ends) of the pieces are distinct. This file
constructs such rows greedily: fictive pairs by Hall's theorem, padding pairs one slot at a time.
-/

namespace CKLOT

open Finset

variable {α : Type*} [DecidableEq α]

/-- The two endpoints of a pair. -/
def pairEnds (c : α × α) : Finset α := {c.1,c.2}

theorem mem_pairEnds {c : α × α} {x : α} : x ∈ pairEnds c ↔ x = c.1 ∨ x = c.2 := by
  simp [pairEnds]

/-- An injective choice of slots avoiding at most `c` forbidden slots per item (Hall). -/
theorem exists_injective_avoiding {ι : Type*} [Fintype ι] {T c : ℕ} (forb : ι → Finset (Fin T))
    (hc : ∀ i, #(forb i) ≤ c) (hT : Fintype.card ι + c ≤ T) :
    ∃ f : ι → Fin T, Function.Injective f ∧ ∀ i, f i ∉ forb i := by
  classical
  have hHall : ∀ s : Finset ι, #s ≤ #(s.biUnion (fun i => univ \ forb i)) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    · have h1 : #(univ \ forb i) ≤ #(s.biUnion (fun i => univ \ forb i)) :=
        card_le_card (subset_biUnion_of_mem (fun i => univ \ forb i) hi)
      have h2 : #(univ \ forb i) = T - #(forb i) := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
      have h3 : #s ≤ Fintype.card ι := card_le_univ s
      have h4 := hc i
      omega
  obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hHall
  exact ⟨f,hf,fun i => (mem_sdiff.mp (hmem i)).2⟩

/-- Padding pairs for a set `S` of slots: candidates, pairwise vertex-disjoint, avoiding a fixed
set `base` and a per-slot set `avoid k`. -/
theorem exists_padding {T B : ℕ} (S : Finset (Fin T)) (Cand : Finset (α × α))
    (avoid : Fin T → Finset α) (base : Finset α)
    (hB : ∀ k, #base + 2*#S + #(avoid k) ≤ B)
    (hCand : ∀ W : Finset α, #W ≤ B → ∃ c ∈ Cand, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2) :
    ∃ pad : Fin T → α × α, ∀ k ∈ S, pad k ∈ Cand ∧ (pad k).1 ≠ (pad k).2 ∧
      Disjoint (pairEnds (pad k)) (base ∪ avoid k) ∧
      ∀ l ∈ S, k ≠ l → Disjoint (pairEnds (pad k)) (pairEnds (pad l)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c,-,-⟩ := hCand ∅ (by simp)
    exact ⟨fun _ => c,fun k hk => by simp at hk⟩
  | @insert k S hk ih =>
    have hB' : ∀ j, #base + 2*#S + #(avoid j) ≤ B := by
      intro j
      have := hB j
      rw [card_insert_of_notMem hk] at this
      omega
    obtain ⟨pad,hpad⟩ := ih hB'
    let W := base ∪ avoid k ∪ S.biUnion (fun l => pairEnds (pad l))
    have hW : #W ≤ B := by
      have h1 : #W ≤ #(base ∪ avoid k) + #(S.biUnion (fun l => pairEnds (pad l))) :=
        card_union_le _ _
      have h2 : #(base ∪ avoid k) ≤ #base + #(avoid k) := card_union_le _ _
      have h3 : #(S.biUnion (fun l => pairEnds (pad l))) ≤ ∑ l ∈ S, #(pairEnds (pad l)) :=
        card_biUnion_le
      have h4 : ∑ l ∈ S, #(pairEnds (pad l)) ≤ ∑ _l ∈ S, 2 :=
        sum_le_sum (fun l _ => card_le_two)
      rw [sum_const,smul_eq_mul] at h4
      have h5 := hB k
      rw [card_insert_of_notMem hk] at h5
      omega
    obtain ⟨c,hc,hc1,hc2,hc12⟩ := hCand W hW
    have hcW : Disjoint (pairEnds c) W := by
      rw [disjoint_left]
      intro x hx
      rcases mem_pairEnds.mp hx with rfl | rfl
      · exact hc1
      · exact hc2
    refine ⟨Function.update pad k c,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hjS
    · rw [Function.update_self]
      refine ⟨hc,hc12,hcW.mono_right (subset_union_left),?_⟩
      intro l hl hjl
      rcases mem_insert.mp hl with rfl | hlS
      · exact (hjl rfl).elim
      · rw [Function.update_of_ne (Ne.symm hjl)]
        exact hcW.mono_right ((subset_biUnion_of_mem (fun l => pairEnds (pad l)) hlS).trans
          subset_union_right)
    · have hjk : j ≠ k := fun h => hk (by rw [← h]; exact hjS)
      rw [Function.update_of_ne hjk]
      obtain ⟨h1,h2,h3,h4⟩ := hpad j hjS
      refine ⟨h1,h2,h3,?_⟩
      intro l hl hjl
      rcases mem_insert.mp hl with rfl | hlS
      · rw [Function.update_self]
        exact (hcW.mono_right ((subset_biUnion_of_mem (fun l => pairEnds (pad l)) hjS).trans
          subset_union_right)).symm
      · rw [Function.update_of_ne (fun h => hk (by rw [← h]; exact hlS))]
        exact h4 l hlS hjl

/-- One row: the fictive pairs `F` and padding pairs from `Cand` fill the `T` slots, pairwise
vertex-disjoint, the start at slot `k` outside `U k` and the end outside `E k`. -/
theorem exists_slot_row {T R O : ℕ} (supp : Finset α) (F Cand : Finset (α × α))
    (U E : Fin T → Finset α)
    (hFm : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hFl : ∀ c ∈ F, c.1 ≠ c.2)
    (hCs : ∀ c ∈ Cand, c.1 ∈ supp ∧ c.2 ∈ supp)
    (hU1 : ∀ a, #(univ.filter (fun k => a ∈ U k)) ≤ R)
    (hE1 : ∀ a, #(univ.filter (fun k => a ∈ E k)) ≤ R)
    (hU2 : ∀ k, #(U k ∩ supp) ≤ O) (hE2 : ∀ k, #(E k ∩ supp) ≤ O)
    (hT : #F + 2*R ≤ T)
    (hCand : ∀ W : Finset α, #W ≤ 2*T+2*O → ∃ c ∈ Cand, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2) :
    ∃ row : Fin T → α × α,
      (∀ k, row k ∈ F ∪ Cand) ∧ (∀ c ∈ F, ∃ k, row k = c) ∧ (∀ k, (row k).1 ≠ (row k).2) ∧
      (∀ k l, k ≠ l → Disjoint (pairEnds (row k)) (pairEnds (row l))) ∧
      ∀ k, (row k).1 ∉ U k ∧ (row k).2 ∉ E k := by
  classical
  -- fictive pairs: Hall
  let forb (c : ↥F) : Finset (Fin T) :=
    univ.filter (fun k => c.val.1 ∈ U k) ∪ univ.filter (fun k => c.val.2 ∈ E k)
  have hforb (c : ↥F) : #(forb c) ≤ 2*R := by
    show #(univ.filter (fun k => c.val.1 ∈ U k) ∪ univ.filter (fun k => c.val.2 ∈ E k)) ≤ 2*R
    have := card_union_le (univ.filter (fun k => c.val.1 ∈ U k)) (univ.filter (fun k => c.val.2 ∈ E k))
    have h1 := hU1 c.val.1
    have h2 := hE1 c.val.2
    omega
  obtain ⟨g,hg,hgf⟩ := exists_injective_avoiding forb hforb (by
    rw [Fintype.card_coe]; exact hT)
  -- the free slots get padding
  let S : Finset (Fin T) := univ \ univ.image g
  have hS : #S = T - #F := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_image_of_injective _ hg,card_univ,Fintype.card_coe]
  let base : Finset α := F.biUnion pairEnds
  have hbase : #base ≤ 2*#F := by
    show #(F.biUnion pairEnds) ≤ 2*#F
    have h := card_biUnion_le (s := F) (t := pairEnds)
    have h2 : ∑ c ∈ F, #(pairEnds c) ≤ ∑ _c ∈ F, 2 := sum_le_sum (fun c _ => card_le_two)
    rw [sum_const,smul_eq_mul] at h2
    omega
  let avoid (k : Fin T) : Finset α := (U k ∩ supp) ∪ (E k ∩ supp)
  obtain ⟨pad,hpad⟩ := exists_padding (B := 2*T+2*O) S Cand avoid base (by
    intro k
    have h1 := card_union_le (U k ∩ supp) (E k ∩ supp)
    have h2 := hU2 k
    have h3 := hE2 k
    have h4 : #F ≤ T := by omega
    change #base + 2*#S + #((U k ∩ supp) ∪ (E k ∩ supp)) ≤ 2*T+2*O
    omega) hCand
  let row (k : Fin T) : α × α := if h : ∃ c, g c = k then (Classical.choose h).val else pad k
  have hrow_g (c : ↥F) : row (g c) = c.val := by
    have h : ∃ c', g c' = g c := ⟨c,rfl⟩
    simp only [row,dif_pos h]
    exact congrArg Subtype.val (hg (Classical.choose_spec h))
  have hrow_pad (k : Fin T) (hk : ¬ ∃ c, g c = k) : row k = pad k := by
    simp only [row,dif_neg hk]
  have hkS (k : Fin T) (hk : ¬ ∃ c, g c = k) : k ∈ S := by
    simp only [S,mem_sdiff,mem_univ,mem_image,true_and]
    exact hk
  refine ⟨row,?_,?_,?_,?_,?_⟩
  · intro k
    by_cases hk : ∃ c, g c = k
    · obtain ⟨c,rfl⟩ := hk
      rw [hrow_g]
      exact mem_union_left _ c.prop
    · rw [hrow_pad k hk]
      exact mem_union_right _ (hpad k (hkS k hk)).1
  · intro c hc
    exact ⟨g ⟨c,hc⟩,hrow_g ⟨c,hc⟩⟩
  · intro k
    by_cases hk : ∃ c, g c = k
    · obtain ⟨c,rfl⟩ := hk
      rw [hrow_g]
      exact hFl c.val c.prop
    · rw [hrow_pad k hk]
      exact (hpad k (hkS k hk)).2.1
  · intro k l hkl
    by_cases hk : ∃ c, g c = k <;> by_cases hl : ∃ c, g c = l
    · obtain ⟨c,rfl⟩ := hk
      obtain ⟨d,rfl⟩ := hl
      rw [hrow_g,hrow_g]
      exact hFm c.val c.prop d.val d.prop (fun h => hkl (congrArg g (Subtype.ext h)))
    · obtain ⟨c,rfl⟩ := hk
      rw [hrow_g,hrow_pad l hl]
      have h := (hpad l (hkS l hl)).2.2.1
      have hc : pairEnds c.val ⊆ base := subset_biUnion_of_mem pairEnds c.prop
      exact (h.mono_right (hc.trans subset_union_left)).symm
    · obtain ⟨d,rfl⟩ := hl
      rw [hrow_g,hrow_pad k hk]
      have h := (hpad k (hkS k hk)).2.2.1
      have hd : pairEnds d.val ⊆ base := subset_biUnion_of_mem pairEnds d.prop
      exact h.mono_right (hd.trans subset_union_left)
    · rw [hrow_pad k hk,hrow_pad l hl]
      exact (hpad k (hkS k hk)).2.2.2 l (hkS l hl) hkl
  · intro k
    by_cases hk : ∃ c, g c = k
    · obtain ⟨c,rfl⟩ := hk
      rw [hrow_g]
      have h := hgf c
      simp only [forb,mem_union,mem_filter,mem_univ,true_and,not_or] at h
      exact h
    · rw [hrow_pad k hk]
      obtain ⟨hc,-,hdis,-⟩ := hpad k (hkS k hk)
      have hsupp := hCs _ hc
      constructor
      · intro h
        exact disjoint_left.mp hdis (mem_pairEnds.mpr (Or.inl rfl))
          (mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨h,hsupp.1⟩)))
      · intro h
        exact disjoint_left.mp hdis (mem_pairEnds.mpr (Or.inr rfl))
          (mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨h,hsupp.2⟩)))

/-- The properties of a family of rows for the first `t` pieces. -/
def GoodRows {P T : ℕ} (F Cand : Fin P → Finset (α × α)) {t : ℕ} (ht : t ≤ P)
    (row : Fin t → Fin T → α × α) : Prop :=
  (∀ q k, row q k ∈ F (Fin.castLE ht q) ∪ Cand (Fin.castLE ht q)) ∧
  (∀ q, ∀ c ∈ F (Fin.castLE ht q), ∃ k, row q k = c) ∧ (∀ q k, (row q k).1 ≠ (row q k).2) ∧
  (∀ q k l, k ≠ l → Disjoint (pairEnds (row q k)) (pairEnds (row q l))) ∧
  (∀ k q q', q ≠ q' → (row q k).1 ≠ (row q' k).1 ∧ (row q k).2 ≠ (row q' k).2)

/-- Rows for all pieces: every piece uses its fictive pairs and padding pairs on the `T` slots,
pairwise vertex-disjoint, and at every slot the starts (resp. the ends) of different pieces differ.
`R` bounds the number of pieces through a vertex, `O` the number of pieces meeting a given one. -/
theorem exists_slot_rows {P T R O : ℕ} (supp : Fin P → Finset α) (F Cand : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hFl : ∀ p, ∀ c ∈ F p, c.1 ≠ c.2)
    (hFs : ∀ p, ∀ c ∈ F p, c.1 ∈ supp p ∧ c.2 ∈ supp p)
    (hCs : ∀ p, ∀ c ∈ Cand p, c.1 ∈ supp p ∧ c.2 ∈ supp p)
    (hR : ∀ a, #(univ.filter (fun q => a ∈ supp q)) ≤ R)
    (hO : ∀ p, #(univ.filter (fun q => ¬ Disjoint (supp q) (supp p))) ≤ O)
    (hT : ∀ p, #(F p) + 2*R ≤ T)
    (hCand : ∀ p (W : Finset α), #W ≤ 2*T+2*O → ∃ c ∈ Cand p, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2) :
    ∃ row : Fin P → Fin T → α × α, GoodRows F Cand le_rfl row := by
  classical
  have hsupp {t : ℕ} {ht : t ≤ P} {row : Fin t → Fin T → α × α} (hg : GoodRows F Cand ht row)
      (q : Fin t) (k : Fin T) :
      (row q k).1 ∈ supp (Fin.castLE ht q) ∧ (row q k).2 ∈ supp (Fin.castLE ht q) := by
    rcases mem_union.mp (hg.1 q k) with h | h
    · exact hFs _ _ h
    · exact hCs _ _ h
  have hPrefix (t : ℕ) (ht : t ≤ P) : ∃ row : Fin t → Fin T → α × α, GoodRows F Cand ht row := by
    induction t with
    | zero => exact ⟨Fin.elim0,fun q => q.elim0,fun q => q.elim0,fun q => q.elim0,
        fun q => q.elim0,fun _ q => q.elim0⟩
    | succ t ih =>
      obtain ⟨prev,hprev⟩ := ih (Nat.le_of_succ_le ht)
      let p : Fin P := ⟨t,ht⟩
      let U (k : Fin T) : Finset α := univ.image (fun q : Fin t => (prev q k).1)
      let E (k : Fin T) : Finset α := univ.image (fun q : Fin t => (prev q k).2)
      have hcast : Function.Injective (Fin.castLE (Nat.le_of_succ_le ht)) := Fin.castLE_injective _
      -- a vertex is a start in at most one slot of each earlier row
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
          simp only [coe_filter,Set.mem_setOf_eq,mem_univ,true_and] at hq ⊢
          exact hq
        · exact hcast.injOn
      have hU1 (a : α) : #(univ.filter (fun k => a ∈ U k)) ≤ R := by
        have hsub : univ.filter (fun k => a ∈ U k) ⊆
            (univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q))).biUnion
              (fun q => univ.filter (fun k => (prev q k).1 = a)) := by
          intro k hk
          simp only [U,mem_filter,mem_univ,true_and,mem_image] at hk
          obtain ⟨q,hq⟩ := hk
          refine mem_biUnion.mpr ⟨q,?_,?_⟩
          · simp only [mem_filter,mem_univ,true_and]
            exact hq ▸ (hsupp hprev q k).1
          · simp only [mem_filter,mem_univ,true_and]
            exact hq
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ q ∈ _, #(univ.filter (fun k => (prev q k).1 = a))
            ≤ ∑ _q ∈ univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q)), 1 :=
              sum_le_sum (fun q _ => hOne1 q a)
          _ ≤ R := by rw [sum_const,smul_eq_mul,mul_one]; exact hThrough a
      have hE1 (a : α) : #(univ.filter (fun k => a ∈ E k)) ≤ R := by
        have hsub : univ.filter (fun k => a ∈ E k) ⊆
            (univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q))).biUnion
              (fun q => univ.filter (fun k => (prev q k).2 = a)) := by
          intro k hk
          simp only [E,mem_filter,mem_univ,true_and,mem_image] at hk
          obtain ⟨q,hq⟩ := hk
          refine mem_biUnion.mpr ⟨q,?_,?_⟩
          · simp only [mem_filter,mem_univ,true_and]
            exact hq ▸ (hsupp hprev q k).2
          · simp only [mem_filter,mem_univ,true_and]
            exact hq
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ q ∈ _, #(univ.filter (fun k => (prev q k).2 = a))
            ≤ ∑ _q ∈ univ.filter (fun q : Fin t => a ∈ supp (Fin.castLE (Nat.le_of_succ_le ht) q)), 1 :=
              sum_le_sum (fun q _ => hOne2 q a)
          _ ≤ R := by rw [sum_const,smul_eq_mul,mul_one]; exact hThrough a
      have hMeet : #(univ.filter (fun q : Fin t =>
          ¬ Disjoint (supp (Fin.castLE (Nat.le_of_succ_le ht) q)) (supp p))) ≤ O := by
        refine le_trans ?_ (hO p)
        apply card_le_card_of_injOn (Fin.castLE (Nat.le_of_succ_le ht))
        · intro q hq
          simp only [coe_filter,Set.mem_setOf_eq,mem_univ,true_and] at hq ⊢
          exact hq
        · exact hcast.injOn
      have hU2 (k : Fin T) : #(U k ∩ supp p) ≤ O := by
        have hsub : U k ∩ supp p ⊆ (univ.filter (fun q : Fin t =>
            ¬ Disjoint (supp (Fin.castLE (Nat.le_of_succ_le ht) q)) (supp p))).image
              (fun q => (prev q k).1) := by
          intro a ha
          obtain ⟨haU,hap⟩ := mem_inter.mp ha
          simp only [U,mem_image,mem_univ,true_and] at haU
          obtain ⟨q,rfl⟩ := haU
          refine mem_image.mpr ⟨q,?_,rfl⟩
          simp only [mem_filter,mem_univ,true_and]
          exact not_disjoint_iff.mpr ⟨_,(hsupp hprev q k).1,hap⟩
        exact (card_le_card hsub).trans (card_image_le.trans hMeet)
      have hE2 (k : Fin T) : #(E k ∩ supp p) ≤ O := by
        have hsub : E k ∩ supp p ⊆ (univ.filter (fun q : Fin t =>
            ¬ Disjoint (supp (Fin.castLE (Nat.le_of_succ_le ht) q)) (supp p))).image
              (fun q => (prev q k).2) := by
          intro a ha
          obtain ⟨haE,hap⟩ := mem_inter.mp ha
          simp only [E,mem_image,mem_univ,true_and] at haE
          obtain ⟨q,rfl⟩ := haE
          refine mem_image.mpr ⟨q,?_,rfl⟩
          simp only [mem_filter,mem_univ,true_and]
          exact not_disjoint_iff.mpr ⟨_,(hsupp hprev q k).2,hap⟩
        exact (card_le_card hsub).trans (card_image_le.trans hMeet)
      obtain ⟨r,hr1,hr2,hr3,hr4,hr5⟩ := exists_slot_row (supp p) (F p) (Cand p) U E
        (hFm p) (hFl p) (hCs p) hU1 hE1 hU2 hE2 (hT p) (hCand p)
      have hnew (k : Fin T) (j : Fin t) : (r k).1 ≠ (prev j k).1 ∧ (r k).2 ≠ (prev j k).2 := by
        constructor
        · intro h
          exact (hr5 k).1 (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
        · intro h
          exact (hr5 k).2 (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
      refine ⟨Fin.snoc prev r,?_,?_,?_,?_,?_⟩
      · intro q k
        refine Fin.lastCases ?_ (fun j => ?_) q
        · rw [Fin.snoc_last]; exact hr1 k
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
          rw [Fin.snoc_last,Fin.snoc_castSucc]
          exact hnew k j'
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) q'
          · rw [Fin.snoc_last,Fin.snoc_castSucc]
            exact ⟨(hnew k j).1.symm,(hnew k j).2.symm⟩
          · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
            exact hprev.2.2.2.2 k j j' (fun h' => h (congrArg Fin.castSucc h'))
  exact hPrefix P le_rfl

end CKLOT
