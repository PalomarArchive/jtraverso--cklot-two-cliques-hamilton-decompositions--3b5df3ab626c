/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CycleSegments
public import CKLOTTwoCliques.TwoCliques.SideCycles
public import CKLOTTwoCliques.TwoCliques.LocalizedHES

/-!
# Approximate decomposition with prescribed exceptional systems (CKLOT, Lemma 2.5.4)

* `exists_ham_of_side_cycles`: a Hamilton exceptional system `J` with `ℓ = 1` together with
  directed Hamilton cycles on `A` and on `B` containing `J*_A` and `J*_B` gives a Hamilton cycle of
  the whole graph (Proposition 2.3.1(i) after re-enumerating the `AA`- and `BB`-paths of `J`).
* `ExcSys.not_both_of_mem_edges`: no edge of an exceptional system lies inside `A` or inside `B`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {V : Type*}

theorem IsConsistentCycle.mono {R R' : V → V → Prop} (h : ∀ a b, R a b → R' a b) {S : Finset V}
    {k : ℕ} {M : Fin k → V × V} {Q : Fin k → List V} (hQ : IsConsistentCycle R S M Q) :
    IsConsistentCycle R' S M Q :=
  ⟨hQ.seg.mono h, hQ.nodup, hQ.mem⟩

theorem isChain_and_mem_pathEdges {R : V → V → Prop} : ∀ {l : List V}, l.IsChain R →
    l.IsChain (fun u v => R u v ∧ s(u, v) ∈ pathEdges l)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨⟨h.1, by simp [pathEdges]⟩, ?_⟩
    have ih := isChain_and_mem_pathEdges h.2
    exact ih.imp fun u v huv => ⟨huv.1, by
      simp only [pathEdges, List.mem_cons]
      exact Or.inr huv.2⟩

theorem pathEdges_inner (tgt : V) : ∀ (inner : List V) (src : V) (e : Sym2 V),
    e ∈ pathEdges (src :: (inner ++ [tgt])) →
      (∃ x ∈ e, x ∈ inner) ∨ (inner = [] ∧ e = s(src, tgt))
  | [], src, e, h => by
    simp only [List.nil_append, pathEdges, List.mem_cons, List.not_mem_nil, or_false] at h
    exact Or.inr ⟨rfl, h⟩
  | x :: xs, src, e, h => by
    simp only [List.cons_append, pathEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl ⟨x, Sym2.mem_mk_right _ _, List.mem_cons_self⟩
    · have h' : e ∈ pathEdges (x :: (xs ++ [tgt])) := by
        rcases xs with _ | ⟨y, ys⟩
        · simpa [pathEdges] using h
        · simpa [pathEdges] using h
      rcases pathEdges_inner tgt xs x e h' with ⟨y, hy, hy'⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨y, hy, List.mem_cons_of_mem _ hy'⟩
      · exact Or.inl ⟨x, Sym2.mem_mk_left _ _, List.mem_cons_self⟩

/-- No edge of an exceptional system has both ends in `A`, or both ends in `B`. -/
theorem ExcSys.not_both_of_mem_edges [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hAB : Disjoint A B) (hA : Disjoint A (A₀ ∪ B₀))
    (hB : Disjoint B (A₀ ∪ B₀)) {u v : V} (he : s(u, v) ∈ J.edges) :
    ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  rcases pathEdges_inner q.tgt q.inner q.src _ he with ⟨x, hx, hxi⟩ | ⟨hnil, hst⟩
  · have hx0 := hJ.inner_mem q hq x hxi
    have hxA : x ∉ A := fun h => disjoint_left.mp hA h hx0
    have hxB : x ∉ B := fun h => disjoint_left.mp hB h hx0
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ⟨fun h => hxA h.1, fun h => hxB h.1⟩
    · exact ⟨fun h => hxA h.2, fun h => hxB h.2⟩
  · -- a path without interior vertices is an `AB`-path
    have hsrc : q.src ∈ A ∧ q.tgt ∈ B := by
      simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hq
      rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
      · exact ⟨hJ.pa_src j, hJ.pa_tgt j⟩
      · exact ⟨hJ.pb_src j, hJ.pb_tgt j⟩
      · exact absurd hnil (hJ.aa_inner k)
      · exact absurd hnil (hJ.bb_inner k)
    have hne : ∀ x, ¬ (x ∈ A ∧ x ∈ B) := fun x h => disjoint_left.mp hAB h.1 h.2
    rcases Sym2.eq_iff.mp hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun h => hne _ ⟨h.2, hsrc.2⟩, fun h => hne _ ⟨hsrc.1, h.1⟩⟩
    · exact ⟨fun h => hne _ ⟨h.1, hsrc.2⟩, fun h => hne _ ⟨hsrc.1, h.2⟩⟩

/-- Re-enumerating the `AA`- and `BB`-paths of an exceptional system. -/
def ExcSys.reorder (J : ExcSys V) (πA : Equiv.Perm (Fin J.na)) (πB : Equiv.Perm (Fin J.nb)) :
    ExcSys V :=
  ⟨J.ℓ, J.pa, J.pb, J.na, J.aa ∘ πA, J.nb, J.bb ∘ πB⟩

theorem ExcSys.reorder_paths (J : ExcSys V) (πA : Equiv.Perm (Fin J.na))
    (πB : Equiv.Perm (Fin J.nb)) : (J.reorder πA πB).paths.Perm J.paths := by
  unfold ExcSys.paths ExcSys.reorder
  exact ((List.Perm.refl _).append (Equiv.Perm.ofFn_comp_perm πA J.aa)).append
    (Equiv.Perm.ofFn_comp_perm πB J.bb)

theorem IsExcCover.reorder [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (πA : Equiv.Perm (Fin J.na)) (πB : Equiv.Perm (Fin J.nb)) :
    IsExcCover A A₀ B B₀ (J.reorder πA πB) := by
  have hp := J.reorder_paths πA πB
  refine ⟨?_, fun p hp' => hJ.inner_mem p (hp.subset hp'), fun v hv => ?_, hJ.pa_src,
    hJ.pa_tgt, hJ.pb_src, hJ.pb_tgt, fun k => hJ.aa_src (πA k), fun k => hJ.aa_tgt (πA k),
    fun k => hJ.aa_inner (πA k), fun k => hJ.bb_src (πB k), fun k => hJ.bb_tgt (πB k),
    fun k => hJ.bb_inner (πB k)⟩
  · unfold ExcSys.verts
    exact ((hp.map JPath.toList).flatten).nodup_iff.mpr hJ.nodup
  · obtain ⟨p, hp', hv'⟩ := hJ.cover v hv
    exact ⟨p, hp.symm.subset hp', hv'⟩

/-- **Gluing** (Proposition 2.3.1(i) for `ℓ = 1`): directed Hamilton cycles `σA` on `A` and `σB`
on `B` containing the fictive arcs `J*_A` and `J*_B` (in any order) give a Hamilton cycle on
`A ∪ B ∪ A₀ ∪ B₀` whose edges are real edges of `σA`, of `σB`, or edges of `J`. -/
theorem exists_ham_of_side_cycles [DecidableEq V] {A A₀ B B₀ : Finset V} (hAB : Disjoint A B)
    (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀)) (J : ExcSys V)
    (hJ : IsExcCover A A₀ B B₀ J) (hℓ : J.ℓ = 1) {Rj : V → V → Prop}
    (hRj : ∀ a b, Rj a b → Rj b a) (hlink : ∀ p ∈ J.paths, Link Rj p.src p.inner p.tgt)
    (σA : Equiv.Perm A) (hσA : ∀ x y, σA.SameCycle x y)
    (hSA : ∀ j, (J.starA j).1 ∈ A ∧ (J.starA j).2 ∈ A)
    (hMA : ∀ j, (σA ⟨_, (hSA j).1⟩ : V) = (J.starA j).2)
    (hinjA : Function.Injective fun j => (J.starA j).1)
    (σB : Equiv.Perm B) (hσB : ∀ x y, σB.SameCycle x y)
    (hSB : ∀ j, (J.starB j).1 ∈ B ∧ (J.starB j).2 ∈ B)
    (hMB : ∀ j, (σB ⟨_, (hSB j).1⟩ : V) = (J.starB j).2)
    (hinjB : Function.Injective fun j => (J.starB j).1) :
    ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
      CycChain (fun u v =>
        (∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u) ∨
        (∃ hv : v ∈ A, (σA ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starA j).1 ≠ v) ∨
        (∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u) ∨
        (∃ hv : v ∈ B, (σB ⟨v, hv⟩ : V) = u ∧ ∀ j, (J.starB j).1 ≠ v) ∨ Rj u v) T := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at hℓ
  subst hℓ
  obtain ⟨πA, Q, hQ⟩ := exists_consistent_append σA hσA (fun j : Fin 1 => ((pa j).src, (pb j).src))
    (fun k => ((aa k).src, (aa k).tgt)) hSA hMA hinjA
  obtain ⟨πB, P, hP⟩ := exists_consistent_append σB hσB
    (fun j : Fin 1 => ((pb j).tgt, (pa (finRotate 1 j)).tgt))
    (fun k => ((bb k).src, (bb k).tgt)) hSB hMB hinjB
  set J : ExcSys V := ⟨1, pa, pb, na, aa, nb, bb⟩ with hJdef
  have hJ' := hJ.reorder πA πB
  have hlink' : ∀ p ∈ (J.reorder πA πB).paths, Link Rj p.src p.inner p.tgt :=
    fun p hp => hlink p ((J.reorder_paths πA πB).subset hp)
  set RA : V → V → Prop := fun u v => ∃ hu : u ∈ A, (σA ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starA j).1 ≠ u
    with hRA
  set RB : V → V → Prop := fun u v => ∃ hu : u ∈ B, (σB ⟨u, hu⟩ : V) = v ∧ ∀ j, (J.starB j).1 ≠ u
    with hRB
  set R : V → V → Prop := fun u v => RA u v ∨ RA v u ∨ RB u v ∨ RB v u with hR
  have hRs : ∀ a b, R a b → R b a := by
    intro a b h
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  have hQ' : IsConsistentCycle R A (J.reorder πA πB).starA Q :=
    hQ.mono fun a b h => Or.inl h
  have hP' : IsConsistentCycle R B (J.reorder πA πB).starB P :=
    hP.mono fun a b h => Or.inr (Or.inr (Or.inl h))
  obtain ⟨T, h1, h2, h3⟩ := exists_hamiltonCycle_of_consistent hAB hA hB hJ' Nat.one_pos hRs hRj
    hlink' hQ' hP'
  refine ⟨T, h1, h2, ?_⟩
  unfold CycChain at h3 ⊢
  refine h3.imp fun u v h => ?_
  rcases h with (h | h | h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Arcs whose endpoints lie in pairwise disjoint "slots" form a matching. -/
theorem sep_of_slots {n : ℕ} (M : Fin n → V × V) (W : Fin n → List V)
    (hW : ∀ j, (M j).1 ∈ W j ∧ (M j).2 ∈ W j) (hdisj : ∀ j j', j ≠ j' → (W j).Disjoint (W j')) :
    ∀ j j', j ≠ j' → (M j).1 ≠ (M j').1 ∧ (M j).1 ≠ (M j').2 ∧ (M j).2 ≠ (M j').1 ∧
      (M j).2 ≠ (M j').2 := by
  intro j j' hjj
  have h := hdisj j j' hjj
  refine ⟨fun e => h (hW j).1 (e ▸ (hW j').1), fun e => h (hW j).1 (e ▸ (hW j').2),
    fun e => h (hW j).2 (e ▸ (hW j').1), fun e => h (hW j).2 (e ▸ (hW j').2)⟩

theorem JPath.src_mem (p : JPath V) : p.src ∈ p.toList := List.mem_cons_self

theorem JPath.tgt_mem (p : JPath V) : p.tgt ∈ p.toList :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem JPath.src_ne_tgt {p : JPath V} (h : p.toList.Nodup) : p.src ≠ p.tgt := by
  intro e
  unfold JPath.toList at h
  rw [List.nodup_cons] at h
  exact h.1 (e ▸ List.mem_append_right _ (List.mem_singleton_self _))

/-- For `ℓ = 1`, the fictive arcs `J*_A` form a loop-free matching. -/
theorem ExcSys.starA_sep (J : ExcSys V) (h : J.verts.Nodup) (hℓ : J.ℓ = 1) :
    (∀ j j', j ≠ j' → (J.starA j).1 ≠ (J.starA j').1 ∧ (J.starA j).1 ≠ (J.starA j').2 ∧
      (J.starA j).2 ≠ (J.starA j').1 ∧ (J.starA j).2 ≠ (J.starA j').2) ∧
    (∀ j, (J.starA j).1 ≠ (J.starA j).2) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at hℓ
  subst hℓ
  have h' := h
  unfold ExcSys.verts at h'
  obtain ⟨hnd, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hN : ∀ p ∈ (ExcSys.mk 1 pa pb na aa nb bb).paths, p.toList.Nodup :=
    fun p hp => hnd _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have D1 : ∀ i j, (pa i).toList.Disjoint (pb j).toList :=
    fun i j => hpw.1.1.2.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have D2 : ∀ i k, (pa i).toList.Disjoint (aa k).toList :=
    fun i k => hpw.1.2.2 _ (Or.inl ⟨i, rfl⟩) _ ⟨k, rfl⟩
  have D3 : ∀ i k, (pb i).toList.Disjoint (aa k).toList :=
    fun i k => hpw.1.2.2 _ (Or.inr ⟨i, rfl⟩) _ ⟨k, rfl⟩
  have D4 : ∀ k k', k ≠ k' → (aa k).toList.Disjoint (aa k').toList := by
    intro k k' hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact hpw.1.2.1 h1
    · exact (hpw.1.2.1 h1).symm
  set W : Fin (1 + na) → List V :=
    Fin.append (fun _ : Fin 1 => (pa 0).toList ++ (pb 0).toList) (fun k => (aa k).toList) with hWd
  have hW : ∀ j, ((ExcSys.mk 1 pa pb na aa nb bb).starA j).1 ∈ W j ∧
      ((ExcSys.mk 1 pa pb na aa nb bb).starA j).2 ∈ W j := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [ExcSys.starA, hWd, Fin.append_left]
      exact ⟨List.mem_append_left _ (pa 0).src_mem, List.mem_append_right _ (pb 0).src_mem⟩
    · simp only [ExcSys.starA, hWd, Fin.append_right]
      exact ⟨(aa k).src_mem, (aa k).tgt_mem⟩
  have hdisj : ∀ j j', j ≠ j' → (W j).Disjoint (W j') := by
    intro j j' hjj
    revert hjj
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j <;>
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) j' <;> intro hjj
    · exact absurd (by rw [Subsingleton.elim i i']) hjj
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_left.mpr ⟨D2 0 k', D3 0 k'⟩
    · obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_right.mpr ⟨(D2 0 k).symm, (D3 0 k).symm⟩
    · simp only [hWd, Fin.append_right]
      exact D4 k k' (fun e => hjj (by rw [e]))
  refine ⟨sep_of_slots _ W hW hdisj, fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [ExcSys.starA, Fin.append_left]
    exact fun e => D1 0 0 (pa 0).src_mem (e ▸ (pb 0).src_mem)
  · simp only [ExcSys.starA, Fin.append_right]
    exact JPath.src_ne_tgt (hN _ (ExcSys.mem_paths_aa _ k))

/-- For `ℓ = 1`, the fictive arcs `J*_B` form a loop-free matching. -/
theorem ExcSys.starB_sep (J : ExcSys V) (h : J.verts.Nodup) (hℓ : J.ℓ = 1) :
    (∀ j j', j ≠ j' → (J.starB j).1 ≠ (J.starB j').1 ∧ (J.starB j).1 ≠ (J.starB j').2 ∧
      (J.starB j).2 ≠ (J.starB j').1 ∧ (J.starB j).2 ≠ (J.starB j').2) ∧
    (∀ j, (J.starB j).1 ≠ (J.starB j).2) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  simp only at hℓ
  subst hℓ
  have h' := h
  unfold ExcSys.verts at h'
  obtain ⟨hnd, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hN : ∀ p ∈ (ExcSys.mk 1 pa pb na aa nb bb).paths, p.toList.Nodup :=
    fun p hp => hnd _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have D1 : ∀ i j, (pa i).toList.Disjoint (pb j).toList :=
    fun i j => hpw.1.1.2.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have D2 : ∀ i k, (pa i).toList.Disjoint (bb k).toList :=
    fun i k => hpw.2.2 _ (Or.inl (Or.inl ⟨i, rfl⟩)) _ ⟨k, rfl⟩
  have D3 : ∀ i k, (pb i).toList.Disjoint (bb k).toList :=
    fun i k => hpw.2.2 _ (Or.inl (Or.inr ⟨i, rfl⟩)) _ ⟨k, rfl⟩
  have D4 : ∀ k k', k ≠ k' → (bb k).toList.Disjoint (bb k').toList := by
    intro k k' hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact hpw.2.1 h1
    · exact (hpw.2.1 h1).symm
  have hrot : finRotate 1 0 = 0 := Subsingleton.elim _ _
  set W : Fin (1 + nb) → List V :=
    Fin.append (fun _ : Fin 1 => (pb 0).toList ++ (pa 0).toList) (fun k => (bb k).toList) with hWd
  have hW : ∀ j, ((ExcSys.mk 1 pa pb na aa nb bb).starB j).1 ∈ W j ∧
      ((ExcSys.mk 1 pa pb na aa nb bb).starB j).2 ∈ W j := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [ExcSys.starB, hWd, Fin.append_left, hrot]
      exact ⟨List.mem_append_left _ (pb 0).tgt_mem, List.mem_append_right _ (pa 0).tgt_mem⟩
    · simp only [ExcSys.starB, hWd, Fin.append_right]
      exact ⟨(bb k).src_mem, (bb k).tgt_mem⟩
  have hdisj : ∀ j j', j ≠ j' → (W j).Disjoint (W j') := by
    intro j j' hjj
    revert hjj
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j <;>
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) j' <;> intro hjj
    · exact absurd (by rw [Subsingleton.elim i i']) hjj
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_left.mpr ⟨D3 0 k', D2 0 k'⟩
    · obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_right.mpr ⟨(D3 0 k).symm, (D2 0 k).symm⟩
    · simp only [hWd, Fin.append_right]
      exact D4 k k' (fun e => hjj (by rw [e]))
  refine ⟨sep_of_slots _ W hW hdisj, fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp only [ExcSys.starB, Fin.append_left, hrot]
    exact fun e => D1 0 0 (pa 0).tgt_mem (e ▸ (pb 0).tgt_mem)
  · simp only [ExcSys.starB, Fin.append_right]
    exact JPath.src_ne_tgt (hN _ (ExcSys.mem_paths_bb _ k))

/-- The fictive arcs `J*_A` have both ends in `A`, and in the cluster of a localized system. -/
theorem ExcSys.starA_mem [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (j : Fin (J.ℓ + J.na)) :
    ((J.starA j).1 ∈ A ∧ (J.starA j).2 ∈ A) ∧ (J.starA j).1 ∈ J.verts ∧ (J.starA j).2 ∈ J.verts := by
  have hv : ∀ p ∈ J.paths, ∀ x ∈ p.toList, x ∈ J.verts := fun p hp x hx => by
    unfold ExcSys.verts
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ExcSys.starA, Fin.append_left]
    exact ⟨⟨hJ.pa_src i, hJ.pb_src i⟩, hv _ (J.mem_paths_pa i) _ (J.pa i).src_mem,
      hv _ (J.mem_paths_pb i) _ (J.pb i).src_mem⟩
  · simp only [ExcSys.starA, Fin.append_right]
    exact ⟨⟨hJ.aa_src k, hJ.aa_tgt k⟩, hv _ (J.mem_paths_aa k) _ (J.aa k).src_mem,
      hv _ (J.mem_paths_aa k) _ (J.aa k).tgt_mem⟩

theorem ExcSys.starB_mem [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (j : Fin (J.ℓ + J.nb)) :
    ((J.starB j).1 ∈ B ∧ (J.starB j).2 ∈ B) ∧ (J.starB j).1 ∈ J.verts ∧ (J.starB j).2 ∈ J.verts := by
  have hv : ∀ p ∈ J.paths, ∀ x ∈ p.toList, x ∈ J.verts := fun p hp x hx => by
    unfold ExcSys.verts
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ExcSys.starB, Fin.append_left]
    exact ⟨⟨hJ.pb_tgt i, hJ.pa_tgt _⟩, hv _ (J.mem_paths_pb i) _ (J.pb i).tgt_mem,
      hv _ (J.mem_paths_pa _) _ (J.pa _).tgt_mem⟩
  · simp only [ExcSys.starB, Fin.append_right]
    exact ⟨⟨hJ.bb_src k, hJ.bb_tgt k⟩, hv _ (J.mem_paths_bb k) _ (J.bb k).src_mem,
      hv _ (J.mem_paths_bb k) _ (J.bb k).tgt_mem⟩

theorem card_filter_subtype_val [DecidableEq V] {S T : Finset V} (hS : S ⊆ T) {P : V → Prop} [DecidablePred P]
    {Q : T → Prop} [DecidablePred Q] (hQ : ∀ x, Q x ↔ P x.1) :
    #((S.subtype (· ∈ T)).filter Q) = #(S.filter P) := by
  refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    (fun v hv => ?_)
  · rw [mem_filter, mem_subtype] at hx
    exact mem_filter.mpr ⟨hx.1, (hQ x).mp hx.2⟩
  · rw [mem_filter] at hv
    exact ⟨⟨v, hS hv.1⟩, mem_filter.mpr ⟨mem_subtype.mpr hv.1, (hQ _).mpr hv.2⟩, rfl⟩

/-- **Lemma 2.5.4** (for Hamilton exceptional systems with `ℓ = 1`): every exceptional system
`J s` of a family of edge-disjoint localized Hamilton exceptional systems is extended to a
Hamilton cycle `T s` of `G`, and these Hamilton cycles are edge-disjoint. Their edges are
recorded by symmetric relations `E s ≤ G` (consecutive vertices of `T s` are `E s`-related), which
are pairwise disjoint. -/
theorem exists_approx_decomposition (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (m Nq P L r : ℕ) (ε₀ θ ρ : ℝ) (A₀ B₀ : Finset V) (Acl Bcl : Fin (2 * K' + 1) → Finset V)
      (J : Fin Nq → ExcSys V) (cA cB : Fin Nq → Fin (2 * K' + 1)) (grp : Fin Nq → Fin K'),
      N ≤ m → IsKMPartition (2 * K' + 1) m ε₀ A₀ B₀ Acl Bcl →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - θ) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ)) →
      (∀ a b, a ≠ b → ∀ v ∈ Bcl a, (1 - θ) * m ≤ (#((Bcl b).filter (G.Adj v ·)) : ℝ)) →
      (∀ s, IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J s) ∧
        (J s).IsLocalized A₀ B₀ (Acl (cA s)) (Bcl (cB s)) ∧ (J s).ℓ = 1) →
      (∀ s, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s t, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      (∀ s, (J s).ℓ + (J s).na ≤ L ∧ (J s).ℓ + (J s).nb ≤ L) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cA s = i) ≤ P) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cB s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ θ → θ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 → ((2 * L : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤ (1 - ((K' * r : ℕ) : ℝ) / m - ρ) * m) →
      256 / p ^ 2 ≤ m →
      ∃ T : Fin Nq → List V, ∃ E : Fin Nq → V → V → Prop,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
        (∀ s u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) := by
  obtain ⟨N, hN⟩ := exists_side_cycles.{u} K' hK' p hp hp1
  refine ⟨N, ?_⟩
  intro V _ _ G _ m Nq P L r ε₀ θ ρ A₀ B₀ Acl Bcl J cA cB grp hNm hKM hdegA hdegB hJ hlink
    hJdisj hL hPA hPB hPr hθ hθr hPε hLm hρ hρ8 hq hm
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  have hAclA : ∀ a, Acl a ⊆ A := fun a v hv => mem_biUnion.mpr ⟨a, mem_univ _, hv⟩
  have hBclB : ∀ a, Bcl a ⊆ B := fun a v hv => mem_biUnion.mpr ⟨a, mem_univ _, hv⟩
  have hmemA : ∀ v ∈ A, ∃ a, v ∈ Acl a := fun v hv => by
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hv; exact ⟨a, ha⟩
  have hmemB : ∀ v ∈ B, ∃ a, v ∈ Bcl a := fun v hv => by
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hv; exact ⟨a, ha⟩
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    obtain ⟨a, ha⟩ := hmemA v hvA
    obtain ⟨b, hb⟩ := hmemB v hvB
    exact disjoint_left.mp (hKM.disj_AB a b) ha hb
  have hA0 : Disjoint A (A₀ ∪ B₀) := by
    rw [disjoint_left]
    intro v hvA hv0
    obtain ⟨a, ha⟩ := hmemA v hvA
    exact disjoint_left.mp (hKM.disj_A_exc a) ha hv0
  have hB0 : Disjoint B (A₀ ∪ B₀) := by
    rw [disjoint_left]
    intro v hvB hv0
    obtain ⟨a, ha⟩ := hmemB v hvB
    exact disjoint_left.mp (hKM.disj_B_exc a) ha hv0
  -- the fictive arcs lie in the home clusters
  have hlocA : ∀ s, ∀ v ∈ (J s).verts, v ∈ A → v ∈ Acl (cA s) := by
    intro s v hv hvA
    have h := (hJ s).2.1 v hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp hA0 hvA)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp hA0 hvA)
    · exact h
    · exact absurd (hBclB _ h) (disjoint_left.mp hAB hvA)
  have hlocB : ∀ s, ∀ v ∈ (J s).verts, v ∈ B → v ∈ Bcl (cB s) := by
    intro s v hv hvB
    have h := (hJ s).2.1 v hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp hB0 hvB)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp hB0 hvB)
    · exact absurd (hAclA _ h) (disjoint_left.mp hAB.symm hvB)
    · exact h
  have hSA := fun s j => (ExcSys.starA_mem (hJ s).1 j).1
  have hSB := fun s j => (ExcSys.starB_mem (hJ s).1 j).1
  have hsepA := fun s => ExcSys.starA_sep (J s) (hJ s).1.nodup (hJ s).2.2
  have hsepB := fun s => ExcSys.starB_sep (J s) (hJ s).1.nodup (hJ s).2.2
  -- the side `A`
  set AclA : Fin (2 * K' + 1) → Finset A := fun a => (Acl a).subtype (· ∈ A) with hAclAdef
  set GA : SimpleGraph A := G.comap Subtype.val with hGA
  set arcA : ∀ s, Fin ((J s).ℓ + (J s).na) → A × A :=
    fun s j => (⟨_, (hSA s j).1⟩, ⟨_, (hSA s j).2⟩) with harcA
  set FA : Fin Nq → Finset (A × A) := fun s => univ.image (arcA s) with hFA
  have hmemFA : ∀ s e, e ∈ FA s ↔ ∃ j, arcA s j = e := fun s e => by
    simp only [hFA, mem_image, mem_univ, true_and]
  have hntA : ∀ s (x : A), (∀ j, ((J s).starA j).1 ≠ x) → ∀ e ∈ FA s, e.1 ≠ x := by
    intro s x hx e he h
    obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
    exact hx j (congrArg Subtype.val h)
  obtain ⟨τA, hA1, hA2, hA3, hA4⟩ := hN GA m Nq P L r θ ρ AclA FA cA grp hNm
    (fun a => by
      rw [hAclAdef, card_subtype, filter_true_of_mem (fun v hv => hAclA a hv)]
      exact hKM.card_A a)
    (fun a b hab => by
      show Disjoint (AclA a) (AclA b)
      rw [disjoint_left]
      intro x hxa hxb
      rw [mem_subtype] at hxa hxb
      exact disjoint_left.mp (hKM.disj_A hab) hxa hxb)
    (fun x => by
      obtain ⟨a, ha⟩ := hmemA x.1 x.2
      exact ⟨a, mem_subtype.mpr ha⟩)
    (fun a b hab v hv => by
      rw [mem_subtype] at hv
      have h := card_filter_subtype_val (hAclA b) (P := (G.Adj v.1 ·)) (Q := (GA.Adj v ·))
        (fun x => Iff.rfl)
      have h' : (#((AclA b).filter (GA.Adj v ·)) : ℝ) = #((Acl b).filter (G.Adj v.1 ·)) := by
        have h2 := congrArg (fun n : ℕ => (n : ℝ)) h
        convert h2 using 3
      rw [h']
      exact hdegA a b hab v.1 hv)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      have h := ExcSys.starA_mem (hJ s).1 j
      exact ⟨mem_subtype.mpr (hlocA s _ h.2.1 h.1.1),
        mem_subtype.mpr (hlocA s _ h.2.2 h.1.2)⟩)
    (fun s e he e' he' hne => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      obtain ⟨j', rfl⟩ := (hmemFA s e').mp he'
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      obtain ⟨k1, k2, k3, k4⟩ := (hsepA s).1 j j' hjj
      exact ⟨fun h => k1 (congrArg Subtype.val h), fun h => k2 (congrArg Subtype.val h),
        fun h => k3 (congrArg Subtype.val h), fun h => k4 (congrArg Subtype.val h)⟩)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      exact fun h => (hsepA s).2 j (congrArg Subtype.val h))
    (fun s => card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact (hL s).1))
    hPA hPr hθ hθr hPε hLm hρ hρ8 hq hm
  -- the side `B`
  set BclB : Fin (2 * K' + 1) → Finset B := fun a => (Bcl a).subtype (· ∈ B) with hBclBdef
  set GB : SimpleGraph B := G.comap Subtype.val with hGB
  set arcB : ∀ s, Fin ((J s).ℓ + (J s).nb) → B × B :=
    fun s j => (⟨_, (hSB s j).1⟩, ⟨_, (hSB s j).2⟩) with harcB
  set FB : Fin Nq → Finset (B × B) := fun s => univ.image (arcB s) with hFB
  have hmemFB : ∀ s e, e ∈ FB s ↔ ∃ j, arcB s j = e := fun s e => by
    simp only [hFB, mem_image, mem_univ, true_and]
  have hntB : ∀ s (x : B), (∀ j, ((J s).starB j).1 ≠ x) → ∀ e ∈ FB s, e.1 ≠ x := by
    intro s x hx e he h
    obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
    exact hx j (congrArg Subtype.val h)
  obtain ⟨τB, hB1, hB2, hB3, hB4⟩ := hN GB m Nq P L r θ ρ BclB FB cB grp hNm
    (fun a => by
      rw [hBclBdef, card_subtype, filter_true_of_mem (fun v hv => hBclB a hv)]
      exact hKM.card_B a)
    (fun a b hab => by
      show Disjoint (BclB a) (BclB b)
      rw [disjoint_left]
      intro x hxa hxb
      rw [mem_subtype] at hxa hxb
      exact disjoint_left.mp (hKM.disj_B hab) hxa hxb)
    (fun x => by
      obtain ⟨a, ha⟩ := hmemB x.1 x.2
      exact ⟨a, mem_subtype.mpr ha⟩)
    (fun a b hab v hv => by
      rw [mem_subtype] at hv
      have h := card_filter_subtype_val (hBclB b) (P := (G.Adj v.1 ·)) (Q := (GB.Adj v ·))
        (fun x => Iff.rfl)
      have h' : (#((BclB b).filter (GB.Adj v ·)) : ℝ) = #((Bcl b).filter (G.Adj v.1 ·)) := by
        have h2 := congrArg (fun n : ℕ => (n : ℝ)) h
        convert h2 using 3
      rw [h']
      exact hdegB a b hab v.1 hv)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      have h := ExcSys.starB_mem (hJ s).1 j
      exact ⟨mem_subtype.mpr (hlocB s _ h.2.1 h.1.1),
        mem_subtype.mpr (hlocB s _ h.2.2 h.1.2)⟩)
    (fun s e he e' he' hne => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      obtain ⟨j', rfl⟩ := (hmemFB s e').mp he'
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      obtain ⟨k1, k2, k3, k4⟩ := (hsepB s).1 j j' hjj
      exact ⟨fun h => k1 (congrArg Subtype.val h), fun h => k2 (congrArg Subtype.val h),
        fun h => k3 (congrArg Subtype.val h), fun h => k4 (congrArg Subtype.val h)⟩)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      exact fun h => (hsepB s).2 j (congrArg Subtype.val h))
    (fun s => card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact (hL s).2))
    hPB hPr hθ hθr hPε hLm hρ hρ8 hq hm
  -- gluing the two sides along every exceptional system
  set Rj : Fin Nq → V → V → Prop := fun s u v => G.Adj u v ∧ s(u, v) ∈ (J s).edges with hRjdef
  have hRjs : ∀ s a b, Rj s a b → Rj s b a := fun s a b h =>
    ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  have hlinkJ : ∀ s, ∀ q ∈ (J s).paths, Link (Rj s) q.src q.inner q.tgt := by
    intro s q hq
    have h := isChain_and_mem_pathEdges (hlink s q hq)
    exact h.imp fun u v huv => ⟨huv.1, ExcSys.mem_edges.mpr ⟨q, hq, huv.2⟩⟩
  have hMA : ∀ s j, (τA s ⟨_, (hSA s j).1⟩ : V) = ((J s).starA j).2 := fun s j =>
    congrArg Subtype.val (hA2 s (arcA s j) ((hmemFA s _).mpr ⟨j, rfl⟩))
  have hMB : ∀ s j, (τB s ⟨_, (hSB s j).1⟩ : V) = ((J s).starB j).2 := fun s j =>
    congrArg Subtype.val (hB2 s (arcB s j) ((hmemFB s _).mpr ⟨j, rfl⟩))
  have hinjA : ∀ s, Function.Injective fun j => ((J s).starA j).1 := fun s j j' h => by
    by_contra hne
    exact ((hsepA s).1 j j' hne).1 h
  have hinjB : ∀ s, Function.Injective fun j => ((J s).starB j).1 := fun s j j' h => by
    by_contra hne
    exact ((hsepB s).1 j j' hne).1 h
  have hglue := fun s => exists_ham_of_side_cycles hAB hA0 hB0 (J s) (hJ s).1 (hJ s).2.2
    (hRjs s) (hlinkJ s) (τA s) (hA1 s) (hSA s) (hMA s) (hinjA s) (τB s) (hB1 s) (hSB s)
    (hMB s) (hinjB s)
  choose T hT1 hT2 hT3 using hglue
  set AR : Fin Nq → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ A, (τA s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starA j).1 ≠ u with hAR
  set BR : Fin Nq → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ B, (τB s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starB j).1 ≠ u with hBR
  have hcover : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro v
    simp only [mem_union]
    rcases hKM.cover v with h | h | ⟨i, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl (hAclA i h))
    · exact Or.inl (Or.inr (hBclB i h))
  have hAadj : ∀ s u v, AR s u v → G.Adj u v := by
    rintro s u v ⟨hu, hτ, hnt⟩
    have h := hA3 s ⟨u, hu⟩ (hntA s ⟨u, hu⟩ hnt)
    rw [← hτ]
    exact h
  have hBadj : ∀ s u v, BR s u v → G.Adj u v := by
    rintro s u v ⟨hu, hτ, hnt⟩
    have h := hB3 s ⟨u, hu⟩ (hntB s ⟨u, hu⟩ hnt)
    rw [← hτ]
    exact h
  have hAm : ∀ s u v, AR s u v ∨ AR s v u → u ∈ A ∧ v ∈ A := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (τA s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (τA s ⟨v, hv⟩).2, hv⟩
  have hBm : ∀ s u v, BR s u v ∨ BR s v u → u ∈ B ∧ v ∈ B := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (τB s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (τB s ⟨v, hv⟩).2, hv⟩
  have hAA : ∀ s t u v, s ≠ t → AR s u v → ¬ AR t u v ∧ ¬ AR t v u := by
    rintro s t u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ A := by rw [← hτ]; exact (τA s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hA4 s t ⟨u, hu⟩ ⟨v, hv⟩ hst (hntA s ⟨u, hu⟩ hnt) (Subtype.ext hτ)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 (hntA t ⟨u, hu⟩ hntt) (Subtype.ext hτt)
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 (hntA t ⟨v, hv⟩ hntt) (Subtype.ext hτt)
  have hBB : ∀ s t u v, s ≠ t → BR s u v → ¬ BR t u v ∧ ¬ BR t v u := by
    rintro s t u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ B := by rw [← hτ]; exact (τB s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hB4 s t ⟨u, hu⟩ ⟨v, hv⟩ hst (hntB s ⟨u, hu⟩ hnt) (Subtype.ext hτ)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 (hntB t ⟨u, hu⟩ hntt) (Subtype.ext hτt)
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 (hntB t ⟨v, hv⟩ hntt) (Subtype.ext hτt)
  have hJm : ∀ s u v, Rj s u v → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := fun s u v h =>
    ExcSys.not_both_of_mem_edges (hJ s).1 hAB hA0 hB0 h.2
  refine ⟨T, fun s u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v,
    fun s => ⟨hT1 s, fun v => (hT2 s v).mpr (hcover v), hT3 s⟩, ?_, ?_, ?_⟩
  · rintro s u v (h | h | h | h | h)
    · exact hAadj s u v h
    · exact (hAadj s v u h).symm
    · exact hBadj s u v h
    · exact (hBadj s v u h).symm
    · exact h.1
  · rintro s u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs s u v h))))
  · intro s t u v hst h1 h2
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2
    all_goals first
      | exact (hAA s t u v hst h1).1 h2
      | exact (hAA s t u v hst h1).2 h2
      | exact (hAA s t v u hst h1).1 h2
      | exact (hAA s t v u hst h1).2 h2
      | exact (hBB s t u v hst h1).1 h2
      | exact (hBB s t u v hst h1).2 h2
      | exact (hBB s t v u hst h1).1 h2
      | exact (hBB s t v u hst h1).2 h2
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inr h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inr h1)).1
      | exact (hJm t u v h2).1 (hAm s u v (Or.inl h1))
      | exact (hJm t u v h2).1 (hAm s u v (Or.inr h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inl h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inr h1))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inl h2))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inr h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inl h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inr h2))
      | exact hst (hJdisj s t _ h1.2 h2.2)

end CKLOT
