/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.P4dSlotRows

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the rows of one side

`exists_side_rows`: `exists_two_phase_rows` for pieces indexed by any finite type `ι`, with the
padding candidates of a piece `p` the edges of a graph `Gs` inside a region `Reg p` in which every
vertex misses at most `e` vertices of the region (in the application: `Gs` the side graph of the
scheme, `Reg p` the eligible cells of the label, `e = ε₂ ·|Reg p|` from (Sch3)). The candidate
hypothesis of the two-phase lemma is discharged by counting (`exists_adj_avoiding`).

`padSet`: the padding pairs; every vertex lies in at most `λ` of them (`padSet_load`), so that
`isSparseDeletion_removePairs` applies to the orientation of `Gs` minus the padding.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Ordered pairs whose unordered pair lies in `X`: at most `2 |X|`. -/
theorem card_filter_sym2_mem_le (O : Finset (α × α)) (X : Finset (Sym2 α)) :
    #(O.filter fun x => s(x.1, x.2) ∈ X) ≤ 2 * #X := by
  have hsub : O.filter (fun x => s(x.1, x.2) ∈ X) ⊆
      X.biUnion fun z => ({z.out, z.out.swap} : Finset (α × α)) := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_biUnion]
    refine ⟨_, hx.2, ?_⟩
    obtain ⟨o, ho⟩ : ∃ o, o = (s(x.1, x.2) : Sym2 α).out := ⟨_, rfl⟩
    have h1 : s(o.1, o.2) = s(x.1, x.2) := by subst ho; exact Quot.out_eq _
    rw [← ho, mem_insert, mem_singleton]
    rcases Sym2.eq_iff.mp h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; exact Prod.ext e1.symm e2.symm
    · right; exact Prod.ext e2.symm e1.symm
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ X, #({z.out, z.out.swap} : Finset (α × α)) ≤ ∑ _z ∈ X, 2 :=
        sum_le_sum fun z _ => card_le_two
    _ = 2 * #X := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **An edge of `Gs` in `S`, avoiding the vertices `W` and the edges `X`.** -/
theorem exists_adj_avoiding (Gs : SimpleGraph α) [DecidableRel Gs.Adj]
    (S W : Finset α) (X : Finset (Sym2 α)) {e M : ℕ}
    (hdeg : ∀ v ∈ S, #S ≤ #(S.filter (Gs.Adj v)) + e)
    (hroom : #W + e + M ≤ #S) (hM : 2 * #X < M * M) :
    ∃ u ∈ S, ∃ v ∈ S, u ∉ W ∧ v ∉ W ∧ Gs.Adj u v ∧ s(u, v) ∉ X := by
  set S' := S \ W with hS'
  have hS'card : #S - #W ≤ #S' := le_card_sdiff W S
  set O := (S' ×ˢ S').filter fun x => Gs.Adj x.1 x.2 with hO
  have hOcard : #O = ∑ u ∈ S', #(S'.filter (Gs.Adj u)) := by
    rw [hO, card_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  have hrow : ∀ u ∈ S', M ≤ #(S'.filter (Gs.Adj u)) := by
    intro u hu
    have hu' : u ∈ S := (mem_sdiff.mp hu).1
    have h1 := hdeg u hu'
    have hsub : S.filter (Gs.Adj u) ⊆ S'.filter (Gs.Adj u) ∪ W := by
      intro v hv
      rw [mem_filter] at hv
      by_cases hvW : v ∈ W
      · exact mem_union_right _ hvW
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv.1, hvW⟩, hv.2⟩)
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hObig : M * M < #O + 1 := by
    have h1 : ∑ _u ∈ S', M ≤ #O := by rw [hOcard]; exact sum_le_sum hrow
    rw [sum_const, smul_eq_mul] at h1
    have h2 : M ≤ #S' := by omega
    have h3 : M * M ≤ #S' * M := Nat.mul_le_mul_right M h2
    omega
  have hbad := card_filter_sym2_mem_le O X
  have hlt : #(O.filter fun x => s(x.1, x.2) ∈ X) < #O := by omega
  obtain ⟨x, hxO, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [hO, mem_filter, mem_product] at hxO
  have hx1 := mem_sdiff.mp hxO.1.1
  have hx2 := mem_sdiff.mp hxO.1.2
  refine ⟨x.1, hx1.1, x.2, hx2.1, hx1.2, hx2.2, hxO.2, fun h => hxB ?_⟩
  exact mem_filter.mpr ⟨by rw [hO, mem_filter, mem_product]; exact hxO, h⟩

/-- **The rows of one side** for pieces indexed by `ι`. -/
theorem exists_side_rows {ι : Type*} [Fintype ι] (F : ι → Finset (α × α))
    (Reg : ι → Finset α) (Gs : SimpleGraph α) [DecidableRel Gs.Adj] {T R H₀ lam e M : ℕ}
    (hFm : ∀ p, ∀ c ∈ F p, ∀ d ∈ F p, c ≠ d → Disjoint (pairEnds c) (pairEnds d))
    (hFl : ∀ p, ∀ c ∈ F p, c.1 ≠ c.2)
    (hR : ∀ a, #(univ.filter fun q => a ∈ fictVerts (F q)) ≤ R)
    (hT : ∀ p, #(F p) + 2 * R ≤ T) (hT0 : 0 < T)
    (hlam : 0 < lam) (hH : 2 * (Fintype.card ι * T) ≤ lam * H₀)
    (hdeg : ∀ p, ∀ v ∈ Reg p, #(Reg p) ≤ #((Reg p).filter (Gs.Adj v)) + e)
    (hroom : ∀ p, 4 * T + 4 * Fintype.card ι + H₀ + e + M ≤ #(Reg p))
    (hM : 2 * (Fintype.card ι * T) < M * M) :
    ∃ row : ι → Fin T → α × α,
      (∀ p k, row p k ∉ F p →
        (row p k).1 ∈ Reg p ∧ (row p k).2 ∈ Reg p ∧ Gs.Adj (row p k).1 (row p k).2) ∧
      (∀ p, ∀ c ∈ F p, ∃ k, row p k = c) ∧
      (∀ p k, (row p k).1 ≠ (row p k).2) ∧
      (∀ p k l, k ≠ l → Disjoint (pairEnds (row p k)) (pairEnds (row p l))) ∧
      (∀ k p q, p ≠ q → (row p k).1 ≠ (row q k).1 ∧ (row p k).2 ≠ (row q k).2) ∧
      (∀ p k, row p k ∉ F p → Disjoint (pairEnds (row p k)) (fictVerts (F p))) ∧
      (∀ p k p' k', row p k ∉ F p → row p' k' ∉ F p' →
        s((row p k).1, (row p k).2) = s((row p' k').1, (row p' k').2) → p = p' ∧ k = k') ∧
      ∀ a, #(univ.filter fun x : ι × Fin T =>
        row x.1 x.2 ∉ F x.1 ∧ a ∈ pairEnds (row x.1 x.2)) ≤ lam := by
  set P := Fintype.card ι with hP
  let eq : ι ≃ Fin P := Fintype.equivFin ι
  let F' : Fin P → Finset (α × α) := fun p => F (eq.symm p)
  let Cand' : Fin P → Finset (α × α) := fun p =>
    (Reg (eq.symm p) ×ˢ Reg (eq.symm p)).filter fun c => Gs.Adj c.1 c.2
  have hR' : ∀ a, #(univ.filter fun q : Fin P => a ∈ fictVerts (F' q)) ≤ R := by
    intro a
    refine le_trans ?_ (hR a)
    refine card_le_card_of_injOn eq.symm (fun q hq => ?_) (fun q _ q' _ h => eq.symm.injective h)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, F'] at hq ⊢
    exact hq
  have hCand : ∀ p (W : Finset α) (X : Finset (Sym2 α)), #W ≤ 4 * T + 4 * P + H₀ →
      #X ≤ P * T → ∃ c ∈ Cand' p, c.1 ∉ W ∧ c.2 ∉ W ∧ c.1 ≠ c.2 ∧ s(c.1, c.2) ∉ X := by
    intro p W X hW hX
    have hr := hroom (eq.symm p)
    obtain ⟨u, hu, v, hv, huW, hvW, hadj, hX'⟩ :=
      exists_adj_avoiding Gs (Reg (eq.symm p)) W X (e := e) (M := M) (hdeg _)
        (by omega) (by omega)
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, hadj⟩, huW, hvW, hadj.ne, hX'⟩
  obtain ⟨row', h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_two_phase_rows F' Cand'
    (fun p => hFm _) (fun p => hFl _) hR' (fun p => hT _) hT0 hlam hH hCand
  have hFF : ∀ p, F' (eq p) = F p := fun p => by simp [F']
  refine ⟨fun p k => row' (eq p) k, fun p k hk => ?_, fun p c hc => ?_, fun p k => h3 _ k,
    fun p k l hkl => h4 _ k l hkl, fun k p q hpq => h5 k _ _ (fun h => hpq (eq.injective h)),
    fun p k hk => ?_, fun p k p' k' hk hk' hs => ?_, fun a => ?_⟩
  · have hm := h1 (eq p) k
    rw [mem_union, hFF] at hm
    rcases hm with hm | hm
    · exact absurd hm hk
    · simp only [Cand', mem_filter, mem_product, Equiv.symm_apply_apply] at hm
      exact ⟨hm.1.1, hm.1.2, hm.2⟩
  · rw [← hFF] at hc
    exact h2 _ c hc
  · have := h6 (eq p) k (by rw [hFF]; exact hk)
    rwa [hFF] at this
  · obtain ⟨e1, e2⟩ := h7 (eq p) k (eq p') k' (by rw [hFF]; exact hk) (by rw [hFF]; exact hk') hs
    exact ⟨eq.injective e1, e2⟩
  · refine le_trans ?_ (h8 a)
    refine card_le_card_of_injOn (fun x => (eq x.1, x.2)) (fun x hx => ?_) (fun x _ y _ h => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [hFF]; exact hx
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (eq.injective h.1) h.2

/-- The padding pairs of the rows. -/
noncomputable def padSet {ι : Type*} [Fintype ι] {T : ℕ} (F : ι → Finset (α × α))
    (row : ι → Fin T → α × α) : Finset (α × α) :=
  (univ.filter fun x : ι × Fin T => row x.1 x.2 ∉ F x.1).image fun x => row x.1 x.2

theorem mem_padSet {ι : Type*} [Fintype ι] {T : ℕ} {F : ι → Finset (α × α)}
    {row : ι → Fin T → α × α} {p : ι} {k : Fin T} (hk : row p k ∉ F p) :
    row p k ∈ padSet F row :=
  mem_image.mpr ⟨(p, k), mem_filter.mpr ⟨mem_univ _, hk⟩, rfl⟩

theorem mem_padSet_iff {ι : Type*} [Fintype ι] {T : ℕ} {F : ι → Finset (α × α)}
    {row : ι → Fin T → α × α} {c : α × α} :
    c ∈ padSet F row ↔ ∃ p k, row p k ∉ F p ∧ row p k = c := by
  unfold padSet
  simp

theorem padSet_load {ι : Type*} [Fintype ι] {T lam : ℕ} {F : ι → Finset (α × α)}
    {row : ι → Fin T → α × α}
    (hload : ∀ a, #(univ.filter fun x : ι × Fin T =>
      row x.1 x.2 ∉ F x.1 ∧ a ∈ pairEnds (row x.1 x.2)) ≤ lam) (a : α) :
    #((padSet F row).filter fun c => a ∈ pairEnds c) ≤ lam := by
  unfold padSet
  rw [filter_image]
  refine card_image_le.trans (le_trans ?_ (hload a))
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx

end CKLOT
