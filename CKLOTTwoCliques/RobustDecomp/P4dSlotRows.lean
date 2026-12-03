/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.BridgeSlotRows

@[expose] public section

/-!
# Two-phase slot rows (gap G4b of `P4D_PLAN.md`)

`exists_slot_rows_padding` needs `T ≥ |F p| + 2R` where `R` bounds the number of pieces whose
*support* (fictive pairs and padding candidates) contains a vertex. In the proof of Theorem 1.3.3
the padding candidates of a piece are the edges in its eligible region, so `R ≈ d₁ m`, while the
robust decomposition lemma forces `T ≲ m/(10L)` — incompatible. Here the rows are built in two
phases:

1. `exists_fictive_slots`: all fictive pairs of all pieces get slots, injectively per piece, such
   that in every slot the starts (and the ends) of fictive pairs of different pieces differ. Only
   `T ≥ |F p| + 2R_f` is needed, with `R_f` the number of pieces whose fictive pairs contain a given
   vertex (`R_f ≤ ε₀ n` in the application).
2. `exists_two_phase_rows`: the free slots of every piece get padding pairs from its candidates,
   pairwise vertex-disjoint and disjoint from its fictive vertices, avoiding all row entries of
   other pieces in the same slot, the padding edges already used, and the vertices whose padding
   load already reached `λ`. The candidate hypothesis must hold against `4T + 4P + H₀` vertices and
   `P·T` edges, where `2PT ≤ λH₀`; every vertex lies in at most `λ` padding pairs.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- The vertices of the fictive pairs of a piece. -/
def fictVerts (F : Finset (α × α)) : Finset α := F.biUnion pairEnds

theorem card_fictVerts_le (F : Finset (α × α)) : #(fictVerts F) ≤ 2 * #F := by
  unfold fictVerts
  have h := card_biUnion_le (s := F) (t := pairEnds)
  have h2 : ∑ c ∈ F, #(pairEnds c) ≤ ∑ _c ∈ F, 2 := sum_le_sum (fun c _ => card_le_two)
  rw [sum_const, smul_eq_mul] at h2
  omega

theorem pairEnds_subset_fictVerts {F : Finset (α × α)} {c : α × α} (hc : c ∈ F) :
    pairEnds c ⊆ fictVerts F :=
  subset_biUnion_of_mem pairEnds hc

/-- In a matching of pairs, at most one pair has a given start (resp. end). -/
theorem slotRow_fst_card_le_one {F : Finset (α × α)}
    (hFm : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (pairEnds c) (pairEnds d)) (a : α) :
    #(F.filter fun d => d.1 = a) ≤ 1 := by
  apply card_le_one.mpr
  intro c hc d hd
  by_contra hne
  rw [mem_filter] at hc hd
  exact disjoint_left.mp (hFm c hc.1 d hd.1 hne) (mem_pairEnds.mpr (Or.inl rfl))
    (mem_pairEnds.mpr (Or.inl (hc.2.trans hd.2.symm)))

theorem slotRow_snd_card_le_one {F : Finset (α × α)}
    (hFm : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (pairEnds c) (pairEnds d)) (a : α) :
    #(F.filter fun d => d.2 = a) ≤ 1 := by
  apply card_le_one.mpr
  intro c hc d hd
  by_contra hne
  rw [mem_filter] at hc hd
  exact disjoint_left.mp (hFm c hc.1 d hd.1 hne) (mem_pairEnds.mpr (Or.inr rfl))
    (mem_pairEnds.mpr (Or.inr (hc.2.trans hd.2.symm)))

theorem filter_fst_eq_empty {F : Finset (α × α)} {a : α} (ha : a ∉ fictVerts F) :
    F.filter (fun d => d.1 = a) = ∅ := by
  ext d
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hd hda
  exact ha (pairEnds_subset_fictVerts hd (mem_pairEnds.mpr (Or.inl hda.symm)))

theorem filter_snd_eq_empty {F : Finset (α × α)} {a : α} (ha : a ∉ fictVerts F) :
    F.filter (fun d => d.2 = a) = ∅ := by
  ext d
  simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hd hda
  exact ha (pairEnds_subset_fictVerts hd (mem_pairEnds.mpr (Or.inr hda.symm)))

/-- The number of pieces among `Q` whose matching contains a pair with start `a`. -/
theorem sum_card_filter_fst_le {P : ℕ} (F : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (Q : Finset (Fin P)) (a : α) :
    ∑ q ∈ Q, #((F q).filter fun d => d.1 = a) ≤ #(univ.filter fun q => a ∈ fictVerts (F q)) := by
  calc ∑ q ∈ Q, #((F q).filter fun d => d.1 = a)
      ≤ ∑ q, #((F q).filter fun d => d.1 = a) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ q, if a ∈ fictVerts (F q) then 1 else 0 := by
        refine sum_le_sum fun q _ => ?_
        split_ifs with h
        · exact slotRow_fst_card_le_one (hFm q) a
        · rw [filter_fst_eq_empty h]; simp
    _ = #(univ.filter fun q => a ∈ fictVerts (F q)) := by rw [card_filter]

theorem sum_card_filter_snd_le {P : ℕ} (F : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (Q : Finset (Fin P)) (a : α) :
    ∑ q ∈ Q, #((F q).filter fun d => d.2 = a) ≤ #(univ.filter fun q => a ∈ fictVerts (F q)) := by
  calc ∑ q ∈ Q, #((F q).filter fun d => d.2 = a)
      ≤ ∑ q, #((F q).filter fun d => d.2 = a) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ q, if a ∈ fictVerts (F q) then 1 else 0 := by
        refine sum_le_sum fun q _ => ?_
        split_ifs with h
        · exact slotRow_snd_card_le_one (hFm q) a
        · rw [filter_snd_eq_empty h]; simp
    _ = #(univ.filter fun q => a ∈ fictVerts (F q)) := by rw [card_filter]

/-- **Phase 1: slots for the fictive pairs.** -/
theorem exists_fictive_slots {P T R : ℕ} (F : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hR : ∀ a, #(univ.filter fun q => a ∈ fictVerts (F q)) ≤ R)
    (hT : ∀ p, #(F p) + 2 * R ≤ T) (hT0 : 0 < T) :
    ∃ σ : Fin P → α × α → Fin T,
      (∀ p, ∀ c ∈ F p, ∀ d ∈ F p, σ p c = σ p d → c = d) ∧
      (∀ p q, p ≠ q → ∀ c ∈ F p, ∀ d ∈ F q, σ p c = σ q d → c.1 ≠ d.1 ∧ c.2 ≠ d.2) := by
  classical
  have hPrefix : ∀ t ≤ P, ∃ σ : Fin P → α × α → Fin T,
      (∀ p : Fin P, p.val < t → ∀ c ∈ F p, ∀ d ∈ F p, σ p c = σ p d → c = d) ∧
      (∀ p q : Fin P, p.val < t → q.val < t → p ≠ q → ∀ c ∈ F p, ∀ d ∈ F q,
        σ p c = σ q d → c.1 ≠ d.1 ∧ c.2 ≠ d.2) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ _ => ⟨0, hT0⟩, fun p hp => absurd hp (by omega),
        fun p _ hp => absurd hp (by omega)⟩
    | succ t ih =>
      intro ht
      obtain ⟨σ, hinj, hsep⟩ := ih (Nat.le_of_succ_le ht)
      let p₀ : Fin P := ⟨t, ht⟩
      let Q : Finset (Fin P) := univ.filter fun q => q.val < t
      let forb (c : ↥(F p₀)) : Finset (Fin T) :=
        Q.biUnion fun q => ((F q).filter fun d => d.1 = c.val.1 ∨ d.2 = c.val.2).image (σ q)
      have hforb (c : ↥(F p₀)) : #(forb c) ≤ 2 * R := by
        have h1 : #(forb c) ≤ ∑ q ∈ Q, #(((F q).filter fun d => d.1 = c.val.1 ∨ d.2 = c.val.2).image
            (σ q)) := card_biUnion_le
        have h2 : ∀ q ∈ Q, #(((F q).filter fun d => d.1 = c.val.1 ∨ d.2 = c.val.2).image (σ q)) ≤
            #((F q).filter fun d => d.1 = c.val.1) + #((F q).filter fun d => d.2 = c.val.2) := by
          intro q _
          refine card_image_le.trans ?_
          rw [filter_or]
          exact card_union_le _ _
        have h3 := sum_le_sum h2
        rw [sum_add_distrib] at h3
        have h4 := sum_card_filter_fst_le F hFm Q c.val.1
        have h5 := sum_card_filter_snd_le F hFm Q c.val.2
        have h6 := hR c.val.1
        have h7 := hR c.val.2
        omega
      obtain ⟨g, hg, hgf⟩ := exists_injective_avoiding forb hforb (by
        rw [Fintype.card_coe]; exact hT p₀)
      let σ' : Fin P → α × α → Fin T := fun q c =>
        if hq : q = p₀ then (if hc : c ∈ F p₀ then g ⟨c, hc⟩ else σ q c) else σ q c
      have hσ'0 : ∀ c (hc : c ∈ F p₀), σ' p₀ c = g ⟨c, hc⟩ := by
        intro c hc; simp only [σ', dif_pos rfl, dif_pos hc]
      have hσ'q : ∀ q, q ≠ p₀ → ∀ c, σ' q c = σ q c := by
        intro q hq c; simp only [σ', dif_neg hq]
      have hlt : ∀ q : Fin P, q.val < t + 1 → q.val < t ∨ q = p₀ := by
        intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
        · exact Or.inl h
        · exact Or.inr (Fin.ext h)
      have hne : ∀ q : Fin P, q.val < t → q ≠ p₀ := fun q hq h => by
        rw [h] at hq; exact lt_irrefl _ hq
      -- a pair of `p₀` and a pair of an earlier piece in the same slot
      have hcross : ∀ q : Fin P, q.val < t → ∀ c ∈ F p₀, ∀ d ∈ F q, σ' p₀ c = σ' q d →
          c.1 ≠ d.1 ∧ c.2 ≠ d.2 := by
        intro q hq c hc d hd heq
        rw [hσ'0 c hc, hσ'q q (hne q hq)] at heq
        have hf := hgf ⟨c, hc⟩
        constructor
        · intro h1
          apply hf
          refine mem_biUnion.mpr ⟨q, by simp [Q, hq], mem_image.mpr ⟨d, ?_, heq.symm⟩⟩
          simp [hd, h1]
        · intro h2
          apply hf
          refine mem_biUnion.mpr ⟨q, by simp [Q, hq], mem_image.mpr ⟨d, ?_, heq.symm⟩⟩
          simp [hd, h2]
      refine ⟨σ', ?_, ?_⟩
      · intro p hp c hc d hd heq
        rcases hlt p hp with hp' | rfl
        · rw [hσ'q p (hne p hp'), hσ'q p (hne p hp')] at heq
          exact hinj p hp' c hc d hd heq
        · rw [hσ'0 c hc, hσ'0 d hd] at heq
          exact congrArg Subtype.val (hg heq)
      · intro p q hp hq hpq c hc d hd heq
        rcases hlt p hp with hp' | rfl <;> rcases hlt q hq with hq' | rfl
        · rw [hσ'q p (hne p hp'), hσ'q q (hne q hq')] at heq
          exact hsep p q hp' hq' hpq c hc d hd heq
        · have h := hcross p hp' d hd c hc heq.symm
          exact ⟨fun h1 => h.1 h1.symm, fun h2 => h.2 h2.symm⟩
        · exact hcross q hq' c hc d hd heq
        · exact absurd rfl hpq
  obtain ⟨σ, h1, h2⟩ := hPrefix P le_rfl
  exact ⟨σ, fun p => h1 p p.isLt, fun p q hpq => h2 p q p.isLt q.isLt hpq⟩

/-- The invariant of the second phase after the first `t` pieces received their padding. -/
def PadInv {P T : ℕ} (F Cand : Fin P → Finset (α × α)) (fic : Fin P → Fin T → Prop)
    (ficEnds : Fin P → Fin T → Finset α) (lam t : ℕ) (pad : Fin P → Fin T → α × α) : Prop :=
  (∀ q : Fin P, q.val < t → ∀ k, ¬ fic q k → pad q k ∈ Cand q ∧ (pad q k).1 ≠ (pad q k).2 ∧
    Disjoint (pairEnds (pad q k)) (fictVerts (F q))) ∧
  (∀ q : Fin P, q.val < t → ∀ k l, ¬ fic q k → ¬ fic q l → k ≠ l →
    Disjoint (pairEnds (pad q k)) (pairEnds (pad q l))) ∧
  (∀ q q' : Fin P, q.val < t → q ≠ q' → ∀ k, ¬ fic q k →
    Disjoint (pairEnds (pad q k)) (ficEnds q' k) ∧
    (q'.val < t → ¬ fic q' k → Disjoint (pairEnds (pad q k)) (pairEnds (pad q' k)))) ∧
  (∀ x y : Fin P × Fin T, x.1.val < t → y.1.val < t → ¬ fic x.1 x.2 → ¬ fic y.1 y.2 →
    s((pad x.1 x.2).1, (pad x.1 x.2).2) = s((pad y.1 y.2).1, (pad y.1 y.2).2) → x = y) ∧
  (∀ a, #(univ.filter fun x : Fin P × Fin T =>
    x.1.val < t ∧ ¬ fic x.1 x.2 ∧ a ∈ pairEnds (pad x.1 x.2)) ≤ lam)

/-- Double counting: the total load of the vertices is at most twice the number of pairs. -/
theorem sum_load_le {ι : Type*} [Fintype ι] (S : Finset ι) (f : ι → α × α) (U : Finset α) :
    ∑ a ∈ U, #(S.filter fun x => a ∈ pairEnds (f x)) ≤ 2 * #S := by
  have h1 : ∑ a ∈ U, #(S.filter fun x => a ∈ pairEnds (f x)) =
      ∑ x ∈ S, #(U.filter fun a => a ∈ pairEnds (f x)) := by
    simp only [card_filter]
    exact sum_comm
  rw [h1]
  calc ∑ x ∈ S, #(U.filter fun a => a ∈ pairEnds (f x)) ≤ ∑ _x ∈ S, 2 := by
        refine sum_le_sum fun x _ => ?_
        calc #(U.filter fun a => a ∈ pairEnds (f x)) ≤ #(pairEnds (f x)) := by
              apply card_le_card
              intro a ha
              exact (mem_filter.mp ha).2
          _ ≤ 2 := card_le_two
    _ = 2 * #S := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Phase 2: rows with padding.** -/
theorem exists_two_phase_rows {P T R H₀ lam : ℕ} (F Cand : Fin P → Finset (α × α))
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hFl : ∀ p, ∀ c ∈ F p, c.1 ≠ c.2)
    (hR : ∀ a, #(univ.filter fun q => a ∈ fictVerts (F q)) ≤ R)
    (hT : ∀ p, #(F p) + 2 * R ≤ T) (hT0 : 0 < T)
    (hlam : 0 < lam) (hH : 2 * (P * T) ≤ lam * H₀)
    (hCand : ∀ p (W : Finset α) (X : Finset (Sym2 α)), #W ≤ 4 * T + 4 * P + H₀ → #X ≤ P * T →
      ∃ c ∈ Cand p, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2 ∧ s(c.1, c.2) ∉ X) :
    ∃ row : Fin P → Fin T → α × α,
      (∀ p k, row p k ∈ F p ∪ Cand p) ∧ (∀ p, ∀ c ∈ F p, ∃ k, row p k = c) ∧
      (∀ p k, (row p k).1 ≠ (row p k).2) ∧
      (∀ p k l, k ≠ l → Disjoint (pairEnds (row p k)) (pairEnds (row p l))) ∧
      (∀ k p q, p ≠ q → (row p k).1 ≠ (row q k).1 ∧ (row p k).2 ≠ (row q k).2) ∧
      (∀ p k, row p k ∉ F p → Disjoint (pairEnds (row p k)) (fictVerts (F p))) ∧
      (∀ p k p' k', row p k ∉ F p → row p' k' ∉ F p' →
        s((row p k).1, (row p k).2) = s((row p' k').1, (row p' k').2) → p = p' ∧ k = k') ∧
      ∀ a, #(univ.filter fun x : Fin P × Fin T =>
        row x.1 x.2 ∉ F x.1 ∧ a ∈ pairEnds (row x.1 x.2)) ≤ lam := by
  classical
  obtain ⟨σ, hσinj, hσsep⟩ := exists_fictive_slots F hFm hR hT hT0
  let fic : Fin P → Fin T → Prop := fun p k => ∃ c ∈ F p, σ p c = k
  let ficEnds : Fin P → Fin T → Finset α := fun p k =>
    ((F p).filter fun c => σ p c = k).biUnion pairEnds
  have hficOne : ∀ p k, #((F p).filter fun c => σ p c = k) ≤ 1 := by
    intro p k
    apply card_le_one.mpr
    intro c hc d hd
    rw [mem_filter] at hc hd
    exact hσinj p c hc.1 d hd.1 (hc.2.trans hd.2.symm)
  have hficEnds2 : ∀ p k, #(ficEnds p k) ≤ 2 := by
    intro p k
    refine card_biUnion_le.trans ?_
    calc ∑ c ∈ (F p).filter (fun c => σ p c = k), #(pairEnds c)
        ≤ ∑ _c ∈ (F p).filter (fun c => σ p c = k), 2 := sum_le_sum fun c _ => card_le_two
      _ ≤ 2 := by rw [sum_const, smul_eq_mul]; have := hficOne p k; omega
  have hcardPT : #(univ : Finset (Fin P × Fin T)) = P * T := by simp
  have hPrefix : ∀ t ≤ P, ∃ pad : Fin P → Fin T → α × α,
      PadInv F Cand fic ficEnds lam t pad := by
    intro t
    induction t with
    | zero =>
      intro _
      have hvac : ∀ pad : Fin P → Fin T → α × α, PadInv F Cand fic ficEnds lam 0 pad := by
        intro pad
        refine ⟨fun q hq => absurd hq (by omega), fun q hq => absurd hq (by omega),
          fun q _ hq => absurd hq (by omega), fun x _ hx => absurd hx (by omega), fun a => ?_⟩
        simp
      rcases Nat.eq_zero_or_pos P with hP | hP
      · subst hP
        exact ⟨fun p => p.elim0, hvac _⟩
      · obtain ⟨c, -⟩ := hCand ⟨0, hP⟩ ∅ ∅ (by simp) (by simp)
        exact ⟨fun _ _ => c, hvac _⟩
    | succ t ih =>
      intro ht
      obtain ⟨pad, I1, I2, I3, I4, I5⟩ := ih (Nat.le_of_succ_le ht)
      let p₀ : Fin P := ⟨t, ht⟩
      have hlt : ∀ q : Fin P, q.val < t + 1 → q.val < t ∨ q = p₀ := by
        intro q hq
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | h
        · exact Or.inl h
        · exact Or.inr (Fin.ext h)
      have hne : ∀ q : Fin P, q.val < t → q ≠ p₀ := fun q hq h => by
        rw [h] at hq; exact lt_irrefl _ hq
      -- the earlier padding cells, edges, and loads
      let prev : Finset (Fin P × Fin T) := univ.filter fun x => x.1.val < t ∧ ¬ fic x.1 x.2
      let Xprev : Finset (Sym2 α) :=
        prev.image fun x => s((pad x.1 x.2).1, (pad x.1 x.2).2)
      let U : Finset α := prev.biUnion fun x => pairEnds (pad x.1 x.2)
      let load : α → ℕ := fun a => #(prev.filter fun x => a ∈ pairEnds (pad x.1 x.2))
      let Hv : Finset α := U.filter fun a => lam ≤ load a
      have hprevPT : #prev ≤ P * T := (card_le_univ _).trans (by simp)
      have hXprev : #Xprev ≤ P * T := card_image_le.trans hprevPT
      have hHv : #Hv ≤ H₀ := by
        have h1 : lam * #Hv ≤ ∑ a ∈ Hv, load a := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun a ha => (mem_filter.mp ha).2
        have h2 : ∑ a ∈ Hv, load a ≤ ∑ a ∈ U, load a :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        have h3 : ∑ a ∈ U, load a ≤ 2 * #prev := sum_load_le prev (fun x => pad x.1 x.2) U
        have h4 : lam * #Hv ≤ lam * H₀ := by
          have : 2 * #prev ≤ 2 * (P * T) := by omega
          omega
        exact Nat.le_of_mul_le_mul_left h4 hlam
      have hloadI : ∀ a, load a = #(univ.filter fun x : Fin P × Fin T =>
          x.1.val < t ∧ ¬ fic x.1 x.2 ∧ a ∈ pairEnds (pad x.1 x.2)) := by
        intro a
        simp only [load, prev, filter_filter, and_assoc]
      -- the padding of piece `p₀`
      let S : Finset (Fin T) := univ.filter fun k => ¬ fic p₀ k
      let base : Finset α := fictVerts (F p₀)
      let avoid : Fin T → Finset α := fun k =>
        ((univ.filter fun q : Fin P => q ≠ p₀).biUnion fun q => ficEnds q k) ∪
        ((univ.filter fun q : Fin P => q ≠ p₀ ∧ q.val < t ∧ ¬ fic q k).biUnion
          fun q => pairEnds (pad q k))
      have havoid : ∀ k, #(avoid k) ≤ 4 * P := by
        intro k
        have h1 := card_union_le ((univ.filter fun q : Fin P => q ≠ p₀).biUnion fun q => ficEnds q k)
          ((univ.filter fun q : Fin P => q ≠ p₀ ∧ q.val < t ∧ ¬ fic q k).biUnion
            fun q => pairEnds (pad q k))
        have h2 : #((univ.filter fun q : Fin P => q ≠ p₀).biUnion fun q => ficEnds q k) ≤ 2 * P := by
          refine card_biUnion_le.trans ?_
          calc ∑ q ∈ univ.filter (fun q : Fin P => q ≠ p₀), #(ficEnds q k)
              ≤ ∑ _q ∈ univ.filter (fun q : Fin P => q ≠ p₀), 2 :=
                sum_le_sum fun q _ => hficEnds2 q k
            _ ≤ ∑ _q : Fin P, 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => Nat.zero_le _)
            _ = 2 * P := by simp [mul_comm]
        have h3 : #((univ.filter fun q : Fin P => q ≠ p₀ ∧ q.val < t ∧ ¬ fic q k).biUnion
            fun q => pairEnds (pad q k)) ≤ 2 * P := by
          refine card_biUnion_le.trans ?_
          calc ∑ q ∈ univ.filter (fun q : Fin P => q ≠ p₀ ∧ q.val < t ∧ ¬ fic q k),
                #(pairEnds (pad q k))
              ≤ ∑ _q ∈ univ.filter (fun q : Fin P => q ≠ p₀ ∧ q.val < t ∧ ¬ fic q k), 2 :=
                sum_le_sum fun q _ => card_le_two
            _ ≤ ∑ _q : Fin P, 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                (fun _ _ _ => Nat.zero_le _)
            _ = 2 * P := by simp [mul_comm]
        change #(_ ∪ _) ≤ 4 * P
        omega
      let Cand' : Finset (α × α) :=
        (Cand p₀).filter fun c => s(c.1, c.2) ∉ Xprev ∧ c.1 ∉ Hv ∧ c.2 ∉ Hv
      obtain ⟨np, hnp⟩ := exists_padding (B := 4 * T + 4 * P) S Cand' avoid base (by
        intro k
        have h1 : #base ≤ 2 * #(F p₀) := card_fictVerts_le _
        have h2 : #S ≤ T := (card_le_univ _).trans (by simp)
        have h3 := havoid k
        have h4 := hT p₀
        omega) (by
        intro W hW
        obtain ⟨c, hc, hc1, hc2, hc12, hcX⟩ := hCand p₀ (W ∪ Hv) Xprev
          ((card_union_le _ _).trans (by omega)) hXprev
        refine ⟨c, mem_filter.mpr ⟨hc, hcX, fun h => hc1 (mem_union_right _ h),
          fun h => hc2 (mem_union_right _ h)⟩, fun h => hc1 (mem_union_left _ h),
          fun h => hc2 (mem_union_left _ h), hc12⟩)
      let pad' : Fin P → Fin T → α × α := fun q k => if q = p₀ then np k else pad q k
      have hp'0 : ∀ k, pad' p₀ k = np k := fun k => if_pos rfl
      have hp'q : ∀ q, q ≠ p₀ → ∀ k, pad' q k = pad q k := fun q hq k => if_neg hq
      have hkS : ∀ k, ¬ fic p₀ k → k ∈ S := fun k hk => mem_filter.mpr ⟨mem_univ _, hk⟩
      have hnpAvoid : ∀ k, ¬ fic p₀ k → Disjoint (pairEnds (np k)) (base ∪ avoid k) :=
        fun k hk => (hnp k (hkS k hk)).2.2.1
      refine ⟨pad', ?_, ?_, ?_, ?_, ?_⟩
      · -- I1
        intro q hq k hk
        rcases hlt q hq with hq' | rfl
        · rw [hp'q q (hne q hq')]; exact I1 q hq' k hk
        · rw [hp'0]
          obtain ⟨hc, hc12, hdis, -⟩ := hnp k (hkS k hk)
          exact ⟨(mem_filter.mp hc).1, hc12, hdis.mono_right subset_union_left⟩
      · -- I2
        intro q hq k l hk hl hkl
        rcases hlt q hq with hq' | rfl
        · rw [hp'q q (hne q hq'), hp'q q (hne q hq')]; exact I2 q hq' k l hk hl hkl
        · rw [hp'0, hp'0]
          exact (hnp k (hkS k hk)).2.2.2 l (hkS l hl) hkl
      · -- I3
        intro q q' hq hqq' k hk
        rcases hlt q hq with hq' | rfl
        · rw [hp'q q (hne q hq')]
          refine ⟨(I3 q q' hq' hqq' k hk).1, fun hq'' hk' => ?_⟩
          rcases hlt q' hq'' with hq''' | rfl
          · rw [hp'q q' (hne q' hq''')]; exact (I3 q q' hq' hqq' k hk).2 hq''' hk'
          · rw [hp'0]
            have h := hnpAvoid k hk'
            refine (h.mono_right (Finset.Subset.trans ?_ subset_union_right)).symm
            intro a ha
            refine mem_union_right _ (mem_biUnion.mpr ⟨q, ?_, ha⟩)
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨hqq', hq', hk⟩
        · rw [hp'0]
          have h := hnpAvoid k hk
          refine ⟨h.mono_right (Finset.Subset.trans ?_ subset_union_right), fun hq'' hk' => ?_⟩
          · intro a ha
            refine mem_union_left _ (mem_biUnion.mpr ⟨q', ?_, ha⟩)
            simp only [mem_filter, mem_univ, true_and]
            exact fun h' => hqq' h'.symm
          · rcases hlt q' hq'' with hq''' | rfl
            · rw [hp'q q' (hne q' hq''')]
              refine h.mono_right (Finset.Subset.trans ?_ subset_union_right)
              intro a ha
              refine mem_union_right _ (mem_biUnion.mpr ⟨q', ?_, ha⟩)
              simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h' => hqq' h'.symm, hq''', hk'⟩
            · exact absurd rfl hqq'
      · -- I4
        rintro ⟨q, k⟩ ⟨q', k'⟩ hq hq' hk hk' heq
        simp only at hq hq' hk hk' heq
        rcases hlt q hq with hq1 | rfl <;> rcases hlt q' hq' with hq2 | rfl
        · rw [hp'q q (hne q hq1), hp'q q' (hne q' hq2)] at heq
          exact I4 (q, k) (q', k') hq1 hq2 hk hk' heq
        · exfalso
          rw [hp'q q (hne q hq1), hp'0] at heq
          have hc := (mem_filter.mp (hnp k' (hkS k' hk')).1).2.1
          apply hc
          rw [← heq]
          exact mem_image.mpr ⟨(q, k), mem_filter.mpr ⟨mem_univ _, hq1, hk⟩, rfl⟩
        · exfalso
          rw [hp'0, hp'q q' (hne q' hq2)] at heq
          have hc := (mem_filter.mp (hnp k (hkS k hk)).1).2.1
          apply hc
          rw [heq]
          exact mem_image.mpr ⟨(q', k'), mem_filter.mpr ⟨mem_univ _, hq2, hk'⟩, rfl⟩
        · rw [hp'0, hp'0] at heq
          by_cases hkk : k = k'
          · rw [hkk]
          · exact absurd ((hnp k (hkS k hk)).2.2.2 k' (hkS k' hk') hkk)
              (not_disjoint_pairEnds_of_eq heq)
      · -- I5
        intro a
        let new : Finset (Fin P × Fin T) := univ.filter fun x =>
          x.1 = p₀ ∧ ¬ fic x.1 x.2 ∧ a ∈ pairEnds (pad' x.1 x.2)
        have hsplit : (univ.filter fun x : Fin P × Fin T =>
            x.1.val < t + 1 ∧ ¬ fic x.1 x.2 ∧ a ∈ pairEnds (pad' x.1 x.2)) ⊆
            (prev.filter fun x => a ∈ pairEnds (pad x.1 x.2)) ∪ new := by
          intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          rcases hlt x.1 hx.1 with h1 | h1
          · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1, hx.2.1⟩, ?_⟩)
            rw [← hp'q x.1 (hne x.1 h1)]; exact hx.2.2
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h1, hx.2⟩)
        have hnew1 : #new ≤ 1 := by
          apply card_le_one.mpr
          rintro ⟨q, k⟩ hx ⟨q', l⟩ hy
          simp only [new, mem_filter, mem_univ, true_and] at hx hy
          obtain ⟨rfl, hk, hak⟩ := hx
          obtain ⟨rfl, hl, hal⟩ := hy
          by_contra hkl
          have hkl' : k ≠ l := fun h => hkl (by rw [h])
          rw [hp'0] at hak hal
          exact disjoint_left.mp ((hnp k (hkS k hk)).2.2.2 l (hkS l hl) hkl') hak hal
        have hnewHv : new.Nonempty → load a < lam := by
          rintro ⟨⟨q, k⟩, hx⟩
          simp only [new, mem_filter, mem_univ, true_and] at hx
          obtain ⟨rfl, hk, hak⟩ := hx
          rw [hp'0] at hak
          have hnot : a ∉ Hv := by
            have hc := (mem_filter.mp (hnp k (hkS k hk)).1).2
            rcases mem_pairEnds.mp hak with rfl | rfl
            · exact hc.2.1
            · exact hc.2.2
          by_contra hge
          push Not at hge
          apply hnot
          refine mem_filter.mpr ⟨?_, hge⟩
          have : 0 < load a := lt_of_lt_of_le hlam hge
          obtain ⟨x, hx⟩ := card_pos.mp this
          exact mem_biUnion.mpr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
        have hle := (card_le_card hsplit).trans (card_union_le _ _)
        have hload : load a ≤ lam := (hloadI a).le.trans (by
          convert I5 a using 2
          all_goals (ext x; simp only [mem_filter]))
        have hfin : #(univ.filter fun x : Fin P × Fin T =>
            x.1.val < t + 1 ∧ ¬ fic x.1 x.2 ∧ a ∈ pairEnds (pad' x.1 x.2)) ≤ lam := by
          rcases new.eq_empty_or_nonempty with h0 | hne'
          · rw [h0, card_empty] at hle
            change _ ≤ load a + 0 at hle
            omega
          · have := hnewHv hne'
            change _ ≤ load a + #new at hle
            omega
        convert hfin using 2
        all_goals (ext x; simp only [mem_filter])
  obtain ⟨pad, I1, I2, I3, I4, I5⟩ := hPrefix P le_rfl
  -- the rows
  have hficChoose : ∀ p k, fic p k → ∃ c, c ∈ F p ∧ σ p c = k := fun p k h => h
  let row : Fin P → Fin T → α × α := fun p k =>
    if h : fic p k then Classical.choose (hficChoose p k h) else pad p k
  have hrowF : ∀ p k (h : fic p k), row p k ∈ F p ∧ σ p (row p k) = k := by
    intro p k h
    simp only [row, dif_pos h]
    exact Classical.choose_spec (hficChoose p k h)
  have hrowP : ∀ p k, ¬ fic p k → row p k = pad p k := by
    intro p k h; simp only [row, dif_neg h]
  have hpadNotF : ∀ p k, ¬ fic p k → pad p k ∉ F p := by
    intro p k h hF
    obtain ⟨-, -, hdis⟩ := I1 p p.isLt k h
    exact disjoint_left.mp hdis (mem_pairEnds.mpr (Or.inl rfl))
      (pairEnds_subset_fictVerts hF (mem_pairEnds.mpr (Or.inl rfl)))
  have hnotF : ∀ p k, row p k ∉ F p → ¬ fic p k := by
    intro p k h hf
    exact h (hrowF p k hf).1
  refine ⟨row, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k
    by_cases h : fic p k
    · exact mem_union_left _ (hrowF p k h).1
    · rw [hrowP p k h]; exact mem_union_right _ (I1 p p.isLt k h).1
  · intro p c hc
    refine ⟨σ p c, ?_⟩
    have h : fic p (σ p c) := ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := hrowF p (σ p c) h
    exact hσinj p _ h1 c hc h2
  · intro p k
    by_cases h : fic p k
    · exact hFl p _ (hrowF p k h).1
    · rw [hrowP p k h]; exact (I1 p p.isLt k h).2.1
  · intro p k l hkl
    by_cases hk : fic p k <;> by_cases hl : fic p l
    · obtain ⟨c1, c2⟩ := hrowF p k hk
      obtain ⟨d1, d2⟩ := hrowF p l hl
      exact hFm p _ c1 _ d1 (fun h => hkl (by rw [← c2, ← d2, h]))
    · rw [hrowP p l hl]
      exact ((I1 p p.isLt l hl).2.2.mono_right
        (pairEnds_subset_fictVerts (hrowF p k hk).1)).symm
    · rw [hrowP p k hk]
      exact (I1 p p.isLt k hk).2.2.mono_right (pairEnds_subset_fictVerts (hrowF p l hl).1)
    · rw [hrowP p k hk, hrowP p l hl]
      exact I2 p p.isLt k l hk hl hkl
  · intro k p q hpq
    have hdisj : Disjoint (pairEnds (row p k)) (pairEnds (row q k)) ∨
        ((row p k).1 ≠ (row q k).1 ∧ (row p k).2 ≠ (row q k).2) := by
      by_cases hp : fic p k <;> by_cases hq : fic q k
      · obtain ⟨c1, c2⟩ := hrowF p k hp
        obtain ⟨d1, d2⟩ := hrowF q k hq
        exact Or.inr (hσsep p q hpq _ c1 _ d1 (c2.trans d2.symm))
      · left
        rw [hrowP q k hq]
        refine ((I3 q p q.isLt (fun h => hpq h.symm) k hq).1.mono_right ?_).symm
        intro a ha
        exact mem_biUnion.mpr ⟨row p k, mem_filter.mpr (hrowF p k hp), ha⟩
      · left
        rw [hrowP p k hp]
        refine (I3 p q p.isLt hpq k hp).1.mono_right ?_
        intro a ha
        exact mem_biUnion.mpr ⟨row q k, mem_filter.mpr (hrowF q k hq), ha⟩
      · left
        rw [hrowP p k hp, hrowP q k hq]
        exact (I3 p q p.isLt hpq k hp).2 q.isLt hq
    rcases hdisj with h | h
    · constructor
      · intro he
        exact disjoint_left.mp h (mem_pairEnds.mpr (Or.inl rfl))
          (mem_pairEnds.mpr (Or.inl he))
      · intro he
        exact disjoint_left.mp h (mem_pairEnds.mpr (Or.inr rfl))
          (mem_pairEnds.mpr (Or.inr he))
    · exact h
  · intro p k h
    have h' := hnotF p k h
    rw [hrowP p k h']
    exact (I1 p p.isLt k h').2.2
  · intro p k p' k' h h' heq
    have hk := hnotF p k h
    have hk' := hnotF p' k' h'
    rw [hrowP p k hk, hrowP p' k' hk'] at heq
    have := I4 (p, k) (p', k') p.isLt p'.isLt hk hk' heq
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · intro a
    refine le_trans (card_le_card ?_) (I5 a)
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hx' := hnotF x.1 x.2 hx.1
    refine ⟨x.1.isLt, hx', ?_⟩
    all_goals (simpa [hrowP x.1 x.2 hx'] using hx.2)

end CKLOT
