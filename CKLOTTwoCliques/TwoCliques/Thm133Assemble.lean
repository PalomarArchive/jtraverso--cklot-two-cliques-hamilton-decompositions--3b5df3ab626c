/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Statement

@[expose] public section

/-!
# Theorem 1.3.3: assembling the final decomposition

The pieces of the proof of Theorem 1.3.3 are Hamilton cycles of `G` (from Hamilton exceptional
systems), pairs of cycles on `A' = A ∪ A₀` and on `B' = B ∪ B₀` (from matching exceptional systems,
Proposition 2.3.1(ii)) and perfect matchings (Lemma 2.6.3). A cycle of even length is the union of
two perfect matchings of its vertex set; so a pair of even cycles on `X` and on `V ∖ X` gives two
perfect matchings of `G`.

* `cycMate L b v`: the partner of `v` in the `b`-th perfect matching (`b = 0, 1`) of the even cyclic
  list `L`; `cycMate_cycMate`, `cycMate_ne`, `cycAdj_iff_cycMate`, `cycMate_zero_ne_one`.
* `hamMatchDecomp_of_pieces`: Hamilton cycles `T`, pairs of even cycles `TA`, `TB` on `X` and on
  `V ∖ X`, and perfect matchings `M`, with pairwise disjoint edge sets (`pieceRel`) covering exactly
  the edges of `G`, form a `HamMatchDecomp` with `#ι₁` Hamilton cycles and `2·#ι₂ + #ι₃` perfect
  matchings.
-/

namespace CKLOT

open Finset
open scoped Classical

section Mate

variable {α : Type*}

/-- The alternating index map of a cycle of even length: the successor for indices of one parity
and the predecessor for the others. -/
def altIdx (n b : ℕ) (i : Fin n) : Fin n :=
  if ((i : ℕ) + b) % 2 = 0 then finRotate n i else (finRotate n).symm i

theorem val_finRotate_symm {n : ℕ} (i : Fin n) :
    ((finRotate n).symm i : ℕ) = if (i : ℕ) = 0 then n - 1 else (i : ℕ) - 1 := by
  have h := val_finRotate ((finRotate n).symm i)
  rw [Equiv.apply_symm_apply] at h
  have hi := i.isLt
  have hj := ((finRotate n).symm i).isLt
  split_ifs at h ⊢ <;> omega

theorem altIdx_altIdx {n b : ℕ} (hn : Even n) (i : Fin n) : altIdx n b (altIdx n b i) = i := by
  obtain ⟨k, hk⟩ := hn
  apply Fin.ext
  have hi := i.isLt
  unfold altIdx
  by_cases h : ((i : ℕ) + b) % 2 = 0
  · rw [if_pos h]
    have hv := val_finRotate i
    have hnext : (((finRotate n i : Fin n) : ℕ) + b) % 2 ≠ 0 := by
      rw [hv]; split_ifs <;> omega
    rw [if_neg hnext, Equiv.symm_apply_apply]
  · rw [if_neg h]
    have hv := val_finRotate_symm i
    have hprev : ((((finRotate n).symm i : Fin n) : ℕ) + b) % 2 = 0 := by
      rw [hv]; split_ifs <;> omega
    rw [if_pos hprev, Equiv.apply_symm_apply]

theorem altIdx_ne {n b : ℕ} (hn : 2 ≤ n) (i : Fin n) : altIdx n b i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  unfold altIdx at h'
  have hi := i.isLt
  split_ifs at h'
  · rw [val_finRotate] at h'; split_ifs at h' <;> omega
  · rw [val_finRotate_symm] at h'; split_ifs at h' <;> omega

theorem altIdx_zero_ne_one {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : altIdx n 0 i ≠ altIdx n 1 i := by
  intro h
  have hi := i.isLt
  have v1 := val_finRotate i
  have v2 := val_finRotate_symm i
  unfold altIdx at h
  split_ifs at h with h0 h1 h1 <;> have h' := congrArg Fin.val h <;> split_ifs at v1 v2 <;>
    omega

theorem altIdx_cases {n : ℕ} (i : Fin n) :
    (altIdx n 0 i = finRotate n i ∧ altIdx n 1 i = (finRotate n).symm i) ∨
    (altIdx n 0 i = (finRotate n).symm i ∧ altIdx n 1 i = finRotate n i) := by
  unfold altIdx
  rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h | h
  · left
    have h0 : ((i : ℕ) + 0) % 2 = 0 := by omega
    have h1 : ¬ ((i : ℕ) + 1) % 2 = 0 := by omega
    rw [if_pos h0, if_neg h1]
    exact ⟨rfl, rfl⟩
  · right
    have h0 : ¬ ((i : ℕ) + 0) % 2 = 0 := by omega
    have h1 : ((i : ℕ) + 1) % 2 = 0 := by omega
    rw [if_neg h0, if_pos h1]
    exact ⟨rfl, rfl⟩

/-- An index of an element of a list. -/
noncomputable def listPos (L : List α) (v : α) (hv : v ∈ L) : Fin L.length :=
  Classical.choose (List.mem_iff_get.mp hv)

theorem get_listPos (L : List α) (v : α) (hv : v ∈ L) : L.get (listPos L v hv) = v :=
  Classical.choose_spec (List.mem_iff_get.mp hv)

theorem listPos_get {L : List α} (hL : L.Nodup) (i : Fin L.length) (h : L.get i ∈ L) :
    listPos L (L.get i) h = i :=
  List.nodup_iff_injective_get.mp hL (get_listPos L _ h)

/-- The partner of `v` in the `b`-th perfect matching of the even cyclic list `L`. -/
noncomputable def cycMate (L : List α) (b : ℕ) (v : α) : α :=
  if hv : v ∈ L then L.get (altIdx L.length b (listPos L v hv)) else v

theorem cycMate_mem {L : List α} {b : ℕ} {v : α} (hv : v ∈ L) : cycMate L b v ∈ L := by
  unfold cycMate; rw [dif_pos hv]; exact List.get_mem _ _

theorem cycMate_get {L : List α} (hL : L.Nodup) (b : ℕ) (i : Fin L.length) :
    cycMate L b (L.get i) = L.get (altIdx L.length b i) := by
  unfold cycMate
  rw [dif_pos (List.get_mem _ _), listPos_get hL]

theorem cycMate_cycMate {L : List α} (hL : L.Nodup) (he : Even L.length) (b : ℕ) (v : α) :
    cycMate L b (cycMate L b v) = v := by
  by_cases hv : v ∈ L
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [cycMate_get hL, cycMate_get hL, altIdx_altIdx he]
  · unfold cycMate; rw [dif_neg hv, dif_neg hv]

theorem cycMate_ne {L : List α} (hL : L.Nodup) (hlen : 2 ≤ L.length) (b : ℕ) {v : α}
    (hv : v ∈ L) : cycMate L b v ≠ v := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  rw [cycMate_get hL]
  intro h
  exact altIdx_ne hlen i (List.nodup_iff_injective_get.mp hL h)

theorem cycMate_zero_ne_one {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length) {v : α}
    (hv : v ∈ L) : cycMate L 0 v ≠ cycMate L 1 v := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  rw [cycMate_get hL, cycMate_get hL]
  intro h
  exact altIdx_zero_ne_one hlen i (List.nodup_iff_injective_get.mp hL h)

theorem cycAdj_mem_left_list {L : List α} {u v : α} (h : CycAdj L u v) : u ∈ L := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ := h
  · exact List.get_mem _ _
  · exact List.get_mem _ _

theorem cycAdj_iff_cycMate {L : List α} (hL : L.Nodup) (u v : α) :
    CycAdj L u v ↔ u ∈ L ∧ (cycMate L 0 u = v ∨ cycMate L 1 u = v) := by
  constructor
  · intro h
    have hu := cycAdj_mem_left_list h
    refine ⟨hu, ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
    rw [cycMate_get hL, cycMate_get hL]
    rcases (cycAdj_get_iff hL i v).mp h with rfl | rfl <;>
      rcases altIdx_cases i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  · rintro ⟨hu, h⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
    rw [cycMate_get hL, cycMate_get hL] at h
    rw [cycAdj_get_iff hL i v]
    rcases altIdx_cases i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at h <;>
      rcases h with h | h <;> simp [← h]

end Mate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge relation of a piece: a Hamilton cycle, a pair of side cycles, or a perfect
matching. -/
def pieceRel {ι₁ ι₂ ι₃ : Type*} (T : ι₁ → List V) (TA TB : ι₂ → List V) (M : ι₃ → V → V) :
    ι₁ ⊕ ι₂ ⊕ ι₃ → V → V → Prop
  | Sum.inl i => CycAdj (T i)
  | Sum.inr (Sum.inl i) => fun u v => CycAdj (TA i) u v ∨ CycAdj (TB i) u v
  | Sum.inr (Sum.inr t) => fun u v => M t u = v

/-- **Assembly.** Hamilton cycles `T i`, pairs of even cycles `TA i` (on `X`) and `TB i` (on
`V ∖ X`) and perfect matchings `M t`, with pairwise disjoint edge relations whose union is the edge
set of `G`, form a decomposition of `G` into `#ι₁` Hamilton cycles and `2·#ι₂ + #ι₃` perfect
matchings. -/
theorem hamMatchDecomp_of_pieces {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (G : SimpleGraph V) (X : Finset V) (T : ι₁ → List V) (TA TB : ι₂ → List V)
    (M : ι₃ → V → V)
    (hT : ∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ 3 ≤ (T i).length)
    (hTA : ∀ i, (TA i).Nodup ∧ (∀ v, v ∈ TA i ↔ v ∈ X) ∧ 3 ≤ (TA i).length ∧
      Even (TA i).length)
    (hTB : ∀ i, (TB i).Nodup ∧ (∀ v, v ∈ TB i ↔ v ∉ X) ∧ 3 ≤ (TB i).length ∧
      Even (TB i).length)
    (hM : ∀ t v, M t (M t v) = v ∧ M t v ≠ v)
    (hadj : ∀ u v, G.Adj u v ↔ ∃ c, pieceRel T TA TB M c u v)
    (hdisj : ∀ c c' u v, c ≠ c' → pieceRel T TA TB M c u v → ¬ pieceRel T TA TB M c' u v) :
    HamMatchDecomp G (Fintype.card ι₁) (Fintype.card ι₂ * 2 + Fintype.card ι₃) := by
  let e₁ := (Fintype.equivFin ι₁).symm
  let e₂ : Fin (Fintype.card ι₂ * 2 + Fintype.card ι₃) ≃ (ι₂ × Fin 2) ⊕ ι₃ :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Fintype.equivFin ι₂).symm (Equiv.refl _))) (Fintype.equivFin ι₃).symm)
  let N : ι₂ × Fin 2 → V → V := fun x v =>
    if v ∈ X then cycMate (TA x.1) x.2 v else cycMate (TB x.1) x.2 v
  let Mall : (ι₂ × Fin 2) ⊕ ι₃ → V → V
    | Sum.inl x => N x
    | Sum.inr t => M t
  -- the matchings of a pair of side cycles
  have hNmem : ∀ x v, (N x v ∈ X ↔ v ∈ X) := by
    intro x v
    by_cases hv : v ∈ X
    · simp only [N, if_pos hv, hv, iff_true]
      exact ((hTA x.1).2.1 _).mp (cycMate_mem (((hTA x.1).2.1 v).mpr hv))
    · simp only [N, if_neg hv, hv, iff_false]
      exact ((hTB x.1).2.1 _).mp (cycMate_mem (((hTB x.1).2.1 v).mpr hv))
  have hNA : ∀ x v, v ∈ X → N x v = cycMate (TA x.1) x.2 v := fun x v hv => if_pos hv
  have hNB : ∀ x v, v ∉ X → N x v = cycMate (TB x.1) x.2 v := fun x v hv => if_neg hv
  have hNinv : ∀ x v, N x (N x v) = v ∧ N x v ≠ v := by
    intro x v
    by_cases hv : v ∈ X
    · have h1 : cycMate (TA x.1) x.2 v ∈ X := by
        rw [← hNA x v hv]; exact (hNmem x v).mpr hv
      rw [hNA x v hv, hNA x _ h1]
      have hvA := ((hTA x.1).2.1 v).mpr hv
      exact ⟨cycMate_cycMate (hTA x.1).1 (hTA x.1).2.2.2 _ v,
        cycMate_ne (hTA x.1).1 (by have := (hTA x.1).2.2.1; omega) _ hvA⟩
    · have h1 : cycMate (TB x.1) x.2 v ∉ X := by
        rw [← hNB x v hv]; exact fun h => hv ((hNmem x v).mp h)
      rw [hNB x v hv, hNB x _ h1]
      have hvB := ((hTB x.1).2.1 v).mpr hv
      exact ⟨cycMate_cycMate (hTB x.1).1 (hTB x.1).2.2.2 _ v,
        cycMate_ne (hTB x.1).1 (by have := (hTB x.1).2.2.1; omega) _ hvB⟩
  have hNrel : ∀ i u v, (CycAdj (TA i) u v ∨ CycAdj (TB i) u v) ↔ ∃ b, N (i, b) u = v := by
    intro i u v
    by_cases hu : u ∈ X
    · have hnB : ¬ CycAdj (TB i) u v := fun h =>
        ((hTB i).2.1 u).mp (cycAdj_mem_left_list h) hu
      simp only [N, if_pos hu, hnB, or_false, cycAdj_iff_cycMate (hTA i).1,
        ((hTA i).2.1 u).mpr hu, true_and]
      constructor
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · rintro ⟨b, hb⟩
        fin_cases b
        · exact Or.inl hb
        · exact Or.inr hb
    · have hnA : ¬ CycAdj (TA i) u v := fun h => hu (((hTA i).2.1 u).mp (cycAdj_mem_left_list h))
      simp only [N, if_neg hu, hnA, false_or, cycAdj_iff_cycMate (hTB i).1,
        ((hTB i).2.1 u).mpr hu, true_and]
      constructor
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · rintro ⟨b, hb⟩
        fin_cases b
        · exact Or.inl hb
        · exact Or.inr hb
  -- relation of every matching
  have hMallRel : ∀ y u v, Mall y u = v →
      ∃ c, pieceRel T TA TB M c u v ∧
        (∀ i, c ≠ Sum.inl i) ∧ (∀ i, (∃ b, y = Sum.inl (i, b)) ↔ c = Sum.inr (Sum.inl i)) := by
    rintro (⟨i, b⟩ | t) u v h
    · refine ⟨Sum.inr (Sum.inl i), (hNrel i u v).mpr ⟨b, h⟩, fun _ => Sum.inr_ne_inl, ?_⟩
      intro i'
      constructor
      · rintro ⟨b', hb'⟩
        cases hb'
        rfl
      · intro hc
        cases hc
        exact ⟨b, rfl⟩
    · refine ⟨Sum.inr (Sum.inr t), h, fun _ => Sum.inr_ne_inl, ?_⟩
      intro i'
      constructor
      · rintro ⟨b', hb'⟩; cases hb'
      · intro hc; cases hc
  have hMallInv : ∀ y v, Mall y (Mall y v) = v ∧ Mall y v ≠ v := by
    rintro (x | t) v
    · exact hNinv x v
    · exact hM t v
  refine ⟨fun s => T (e₁ s), fun t => Mall (e₂ t), fun s => hT _, ?_, ?_, ?_, ?_, ?_⟩
  · intro t v
    exact hMallInv (e₂ t) v
  · intro u v
    rw [hadj]
    constructor
    · rintro ⟨c, hc⟩
      rcases c with i | i | t
      · left
        refine ⟨e₁.symm i, ?_⟩
        show CycAdj (T (e₁ (e₁.symm i))) u v
        rw [Equiv.apply_symm_apply]
        exact hc
      · obtain ⟨b, hb⟩ := (hNrel i u v).mp hc
        right
        refine ⟨e₂.symm (Sum.inl (i, b)), ?_⟩
        show Mall (e₂ (e₂.symm (Sum.inl (i, b)))) u = v
        rw [Equiv.apply_symm_apply]
        exact hb
      · right
        refine ⟨e₂.symm (Sum.inr t), ?_⟩
        show Mall (e₂ (e₂.symm (Sum.inr t))) u = v
        rw [Equiv.apply_symm_apply]
        exact hc
    · rintro (⟨s, hs⟩ | ⟨t, ht⟩)
      · exact ⟨Sum.inl (e₁ s), hs⟩
      · obtain ⟨c, hc, -⟩ := hMallRel _ u v ht
        exact ⟨c, hc⟩
  · intro s s' u v hne h h'
    exact hdisj (Sum.inl (e₁ s)) (Sum.inl (e₁ s')) u v
      (fun heq => hne (e₁.injective (Sum.inl_injective heq))) h h'
  · intro t t' v hne heq
    beta_reduce at heq
    have hne' : e₂ t ≠ e₂ t' := fun h => hne (e₂.injective h)
    obtain ⟨c, hc, -, hci⟩ := hMallRel (e₂ t) v _ rfl
    obtain ⟨c', hc', -, hci'⟩ := hMallRel (e₂ t') v _ heq.symm
    by_cases hcc : c = c'
    · subst hcc
      -- both matchings come from the same piece: the same pair of side cycles
      rcases ht : e₂ t with ⟨i, b⟩ | t₁ <;> rcases ht' : e₂ t' with ⟨i', b'⟩ | t₁'
      · have h1 : c = Sum.inr (Sum.inl i) := (hci i).mp ⟨b, ht⟩
        have h2 : c = Sum.inr (Sum.inl i') := (hci' i').mp ⟨b', ht'⟩
        rw [h1] at h2
        cases h2
        have hbb : b ≠ b' := by
          intro hb; subst hb; exact hne' (ht.trans ht'.symm)
        rw [ht, ht'] at heq
        simp only [Mall, N] at heq
        have hb01 : ∀ (L : List V), L.Nodup → 3 ≤ L.length → v ∈ L →
            cycMate L b v ≠ cycMate L b' v := by
          intro L hL hl hv
          fin_cases b <;> fin_cases b'
          · exact absurd rfl hbb
          · exact cycMate_zero_ne_one hL hl hv
          · exact (cycMate_zero_ne_one hL hl hv).symm
          · exact absurd rfl hbb
        by_cases hv : v ∈ X
        · rw [if_pos hv, if_pos hv] at heq
          exact hb01 _ (hTA i).1 (hTA i).2.2.1 (((hTA i).2.1 v).mpr hv) heq
        · rw [if_neg hv, if_neg hv] at heq
          exact hb01 _ (hTB i).1 (hTB i).2.2.1 (((hTB i).2.1 v).mpr hv) heq
      · have h1 : c = Sum.inr (Sum.inl i) := (hci i).mp ⟨b, ht⟩
        obtain ⟨b'', hb''⟩ := (hci' i).mpr h1
        rw [ht'] at hb''
        cases hb''
      · have h1 : c = Sum.inr (Sum.inl i') := (hci' i').mp ⟨b', ht'⟩
        obtain ⟨b'', hb''⟩ := (hci i').mpr h1
        rw [ht] at hb''
        cases hb''
      · -- two perfect matchings of Lemma 2.6.3
        rw [ht, ht'] at heq
        have hne₁ : t₁ ≠ t₁' := by
          intro h; subst h; exact hne' (ht.trans ht'.symm)
        exact hdisj (Sum.inr (Sum.inr t₁)) (Sum.inr (Sum.inr t₁')) v _
          (fun h => hne₁ (Sum.inr_injective (Sum.inr_injective h))) rfl heq.symm
    · exact hdisj c c' v _ hcc hc hc'
  · intro s t v h
    obtain ⟨c, hc, hci, -⟩ := hMallRel (e₂ t) v _ rfl
    exact hdisj (Sum.inl (e₁ s)) c v _ (fun h' => hci _ h'.symm) h hc

end CKLOT
