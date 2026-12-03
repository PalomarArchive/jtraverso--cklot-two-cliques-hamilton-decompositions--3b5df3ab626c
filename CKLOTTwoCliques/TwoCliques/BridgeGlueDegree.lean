/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj
public import CKLOTTwoCliques.TwoCliques.BridgeMES
public import CKLOTTwoCliques.TwoCliques.Seq261

@[expose] public section

/-!
# The step relation of a glued cycle has degree at most two

The gluing lemmas (`exists_ham_of_side_cycles`, `exists_two_cycles_of_side_cycles`) produce cyclic
lists along the step relation "real arc of `σA`, of `σB` (either direction), or edge of `J`".
`card_glue_nbrs_le`: every vertex has at most two neighbours in this relation (for any `ℓ`).
`rel_iff_cycAdj_of_deg`: a cyclic list without repetitions (length `≥ 3`) along a symmetric relation
of degree `≤ 2` has exactly the relation as its consecutive pairs. Together: the step relation of
a glued cycle is exactly its cycle adjacency.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*}

theorem mem_pathEdges_reverse : ∀ {l : List V} {e : Sym2 V}, e ∈ pathEdges l →
    e ∈ pathEdges l.reverse
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: l, e, h => by
    simp only [pathEdges, List.mem_cons] at h
    rw [List.reverse_cons, List.reverse_cons]
    rcases h with rfl | h
    · have hinf : [b, a] <:+: l.reverse ++ [b] ++ [a] :=
        ⟨l.reverse, [], by simp⟩
      have he : s(a, b) ∈ pathEdges [b, a] := by
        rw [Sym2.eq_swap]
        simp [pathEdges]
      exact mem_pathEdges_of_infix hinf he
    · have ih := mem_pathEdges_reverse (l := b :: l) h
      rw [List.reverse_cons] at ih
      exact mem_pathEdges_append_left [a] ih

variable [DecidableEq V]

/-- An endpoint of a path of an exceptional system has at most one neighbour along the system. -/
theorem ExcSys.card_endpoint_nbrs_le [Fintype V] (J : ExcSys V) (h : J.verts.Nodup)
    {p : JPath V} (hp : p ∈ J.paths) {x : V} (hx : x = p.src ∨ x = p.tgt) :
    #(univ.filter fun y => s(x, y) ∈ J.edges) ≤ 1 := by
  have hxp : x ∈ p.toList := by
    rcases hx with rfl | rfl
    · exact p.src_mem
    · exact p.tgt_mem
  have hsub : (univ.filter fun y => s(x, y) ∈ J.edges) ⊆
      univ.filter fun y => s(x, y) ∈ pathEdges p.toList := by
    intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp hy
    have hxq : x ∈ q.toList := mem_of_mem_pathEdges he x (Sym2.mem_mk_left _ _)
    have heq : q.toList = p.toList := by
      by_contra hne
      have h' := h
      unfold ExcSys.verts at h'
      have hpw := (List.nodup_flatten.mp h').2
      haveI : Std.Symm (List.Disjoint : List V → List V → Prop) :=
        ⟨fun _ _ h => List.Disjoint.symm h⟩
      exact hpw.forall
        (List.mem_map.mpr ⟨q, hq, rfl⟩) (List.mem_map.mpr ⟨p, hp, rfl⟩) hne hxq hxp
    rw [← heq]
    exact he
  refine (card_le_card hsub).trans ?_
  have hnd : p.toList.Nodup := J.toList_nodup h hp
  rcases hx with rfl | rfl
  · exact (card_pathEdges_nbrs_le p.src p.toList hnd).2 (by simp [JPath.toList])
  · have hsub2 : (univ.filter fun y => s(p.tgt, y) ∈ pathEdges p.toList) ⊆
        univ.filter fun y => s(p.tgt, y) ∈ pathEdges p.toList.reverse := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact mem_pathEdges_reverse hy
    exact (card_le_card hsub2).trans
      ((card_pathEdges_nbrs_le p.tgt p.toList.reverse (List.nodup_reverse.mpr hnd)).2 (by simp [JPath.toList]))

/-- A side vertex on a path of an exceptional cover is an endpoint of that path. -/
theorem IsExcCover.endpoint_of_side {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀))
    {p : JPath V} (hp : p ∈ J.paths) {x : V} (hx : x ∈ p.toList) (hxs : x ∈ A ∨ x ∈ B) :
    x = p.src ∨ x = p.tgt := by
  unfold JPath.toList at hx
  rcases List.mem_cons.mp hx with h | hx
  · exact Or.inl h
  rcases List.mem_append.mp hx with hx | hx
  · have h0 := hJ.inner_mem p hp x hx
    rcases hxs with h | h
    · exact absurd h0 (disjoint_left.mp hA h)
    · exact absurd h0 (disjoint_left.mp hB h)
  · exact Or.inr (List.mem_singleton.mp hx)

/-- A vertex of `A` on an edge of an exceptional cover is an end of a fictive arc of `J*_A`. -/
theorem IsExcCover.starA_of_edge {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hAB : Disjoint A B) (hA : Disjoint A (A₀ ∪ B₀))
    (hB : Disjoint B (A₀ ∪ B₀)) {x y : V} (hx : x ∈ A) (he : s(x, y) ∈ J.edges) :
    (∃ i, (J.starA i).1 = x) ∨ (∃ i, (J.starA i).2 = x) := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  have hxq : x ∈ q.toList := mem_of_mem_pathEdges he x (Sym2.mem_mk_left _ _)
  have hend := hJ.endpoint_of_side hA hB hq hxq (Or.inl hx)
  have hnB : x ∉ B := fun h => disjoint_left.mp hAB hx h
  simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · rcases hend with rfl | rfl
    · exact Or.inl ⟨Fin.castAdd J.na j, by simp [ExcSys.starA]⟩
    · exact absurd (hJ.pa_tgt j) hnB
  · rcases hend with rfl | rfl
    · exact Or.inr ⟨Fin.castAdd J.na j, by simp [ExcSys.starA]⟩
    · exact absurd (hJ.pb_tgt j) hnB
  · rcases hend with rfl | rfl
    · exact Or.inl ⟨Fin.natAdd J.ℓ k, by simp [ExcSys.starA]⟩
    · exact Or.inr ⟨Fin.natAdd J.ℓ k, by simp [ExcSys.starA]⟩
  · rcases hend with rfl | rfl
    · exact absurd (hJ.bb_src k) hnB
    · exact absurd (hJ.bb_tgt k) hnB

/-- A vertex of `B` on an edge of an exceptional cover is an end of a fictive arc of `J*_B`. -/
theorem IsExcCover.starB_of_edge {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hAB : Disjoint A B) (hA : Disjoint A (A₀ ∪ B₀))
    (hB : Disjoint B (A₀ ∪ B₀)) {x y : V} (hx : x ∈ B) (he : s(x, y) ∈ J.edges) :
    (∃ i, (J.starB i).1 = x) ∨ (∃ i, (J.starB i).2 = x) := by
  obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
  have hxq : x ∈ q.toList := mem_of_mem_pathEdges he x (Sym2.mem_mk_left _ _)
  have hend := hJ.endpoint_of_side hA hB hq hxq (Or.inr hx)
  have hnA : x ∉ A := fun h => disjoint_left.mp hAB h hx
  simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · rcases hend with rfl | rfl
    · exact absurd (hJ.pa_src j) hnA
    · refine Or.inr ⟨Fin.castAdd J.nb ((finRotate J.ℓ).symm j), ?_⟩
      simp only [ExcSys.starB, Fin.append_left, Equiv.apply_symm_apply]
  · rcases hend with rfl | rfl
    · exact absurd (hJ.pb_src j) hnA
    · exact Or.inl ⟨Fin.castAdd J.nb j, by simp [ExcSys.starB]⟩
  · rcases hend with rfl | rfl
    · exact absurd (hJ.aa_src k) hnA
    · exact absurd (hJ.aa_tgt k) hnA
  · rcases hend with rfl | rfl
    · exact Or.inl ⟨Fin.natAdd J.ℓ k, by simp [ExcSys.starB]⟩
    · exact Or.inr ⟨Fin.natAdd J.ℓ k, by simp [ExcSys.starB]⟩

variable [Fintype V]

/-- **The step relation of the gluing has degree at most two.** -/
theorem card_glue_nbrs_le {A A₀ B B₀ : Finset V} (hAB : Disjoint A B)
    (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀)) (J : ExcSys V)
    (hJ : IsExcCover A A₀ B B₀ J) {Rj : V → V → Prop} (hRj : ∀ u v, Rj u v → s(u, v) ∈ J.edges)
    (σA : Equiv.Perm A) (hSA : ∀ j, (J.starA j).1 ∈ A ∧ (J.starA j).2 ∈ A)
    (hMA : ∀ j, (σA ⟨_, (hSA j).1⟩ : V) = (J.starA j).2)
    (σB : Equiv.Perm B) (hSB : ∀ j, (J.starB j).1 ∈ B ∧ (J.starB j).2 ∈ B)
    (hMB : ∀ j, (σB ⟨_, (hSB j).1⟩ : V) = (J.starB j).2) (x : V) :
    #(univ.filter fun y =>
        (∃ hu : x ∈ A, (σA ⟨x, hu⟩ : V) = y ∧ ∀ j, (J.starA j).1 ≠ x) ∨
        (∃ hv : y ∈ A, (σA ⟨y, hv⟩ : V) = x ∧ ∀ j, (J.starA j).1 ≠ y) ∨
        (∃ hu : x ∈ B, (σB ⟨x, hu⟩ : V) = y ∧ ∀ j, (J.starB j).1 ≠ x) ∨
        (∃ hv : y ∈ B, (σB ⟨y, hv⟩ : V) = x ∧ ∀ j, (J.starB j).1 ≠ y) ∨ Rj x y) ≤ 2 := by
  set Jn : Finset V := univ.filter fun y => s(x, y) ∈ J.edges with hJn
  have hJn2 : #Jn ≤ 2 := ExcSys.card_nbrs_le hJ.nodup x
  have hJn1 : x ∈ A ∨ x ∈ B → #Jn ≤ 1 := by
    intro hxs
    rcases Jn.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · rw [h0]; simp
    · rw [hJn, mem_filter] at hy
      obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp hy.2
      have hxq : x ∈ q.toList := mem_of_mem_pathEdges he x (Sym2.mem_mk_left _ _)
      exact J.card_endpoint_nbrs_le hJ.nodup hq (hJ.endpoint_of_side hA hB hq hxq hxs)
  have hmemJ : ∀ y, Rj x y → y ∈ Jn := fun y h => by
    rw [hJn, mem_filter]
    exact ⟨mem_univ _, hRj x y h⟩
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := fun h => disjoint_left.mp hAB hxA h
    set a1 : V := (σA ⟨x, hxA⟩ : V)
    set a0 : V := (σA.symm ⟨x, hxA⟩ : V)
    have hpre : ∀ y (hy : y ∈ A), (σA ⟨y, hy⟩ : V) = x → y = a0 := fun y hy h => by
      have : σA ⟨y, hy⟩ = ⟨x, hxA⟩ := Subtype.ext h
      rw [← Equiv.eq_symm_apply] at this
      exact congrArg Subtype.val this
    have hBno : ∀ y, ¬ ((∃ hu : x ∈ B, (σB ⟨x, hu⟩ : V) = y ∧ ∀ j, (J.starB j).1 ≠ x) ∨
        (∃ hv : y ∈ B, (σB ⟨y, hv⟩ : V) = x ∧ ∀ j, (J.starB j).1 ≠ y)) := by
      rintro y (⟨hu, -⟩ | ⟨hv, h, -⟩)
      · exact hxB hu
      · exact hxB (h ▸ (σB ⟨y, hv⟩).2)
    by_cases hs : ∃ i, (J.starA i).1 = x
    · refine (card_le_card (t := {a0} ∪ Jn) fun y hy => ?_).trans
        ((card_union_le _ _).trans (by rw [card_singleton]; have := hJn1 (Or.inl hxA); omega))
      rw [mem_filter] at hy
      rcases hy.2 with ⟨-, -, hn⟩ | ⟨hv, h, -⟩ | h | h | h
      · obtain ⟨i, hi⟩ := hs
        exact absurd hi (hn i)
      · exact mem_union_left _ (mem_singleton.mpr (hpre y hv h))
      · exact absurd (Or.inl h) (hBno y)
      · exact absurd (Or.inr h) (hBno y)
      · exact mem_union_right _ (hmemJ y h)
    · by_cases he : ∃ i, (J.starA i).2 = x
      · refine (card_le_card (t := {a1} ∪ Jn) fun y hy => ?_).trans
          ((card_union_le _ _).trans (by rw [card_singleton]; have := hJn1 (Or.inl hxA); omega))
        rw [mem_filter] at hy
        rcases hy.2 with ⟨_, h, -⟩ | ⟨hv, h, hn⟩ | h | h | h
        · exact mem_union_left _ (mem_singleton.mpr h.symm)
        · obtain ⟨i, hi⟩ := he
          have h1 : y = a0 := hpre y hv h
          have h2 : (J.starA i).1 = a0 := hpre _ (hSA i).1 ((hMA i).trans hi)
          exact absurd (h2.trans h1.symm) (hn i)
        · exact absurd (Or.inl h) (hBno y)
        · exact absurd (Or.inr h) (hBno y)
        · exact mem_union_right _ (hmemJ y h)
      · refine (card_le_card (t := {a1, a0}) fun y hy => ?_).trans card_le_two
        rw [mem_filter] at hy
        rcases hy.2 with ⟨_, h, -⟩ | ⟨hv, h, -⟩ | h | h | h
        · rw [mem_insert]; exact Or.inl h.symm
        · rw [mem_insert, mem_singleton]; exact Or.inr (hpre y hv h)
        · exact absurd (Or.inl h) (hBno y)
        · exact absurd (Or.inr h) (hBno y)
        · rcases hJ.starA_of_edge hAB hA hB hxA (hRj x y h) with h' | h'
          · exact absurd h' hs
          · exact absurd h' he
  · by_cases hxB : x ∈ B
    · set b1 : V := (σB ⟨x, hxB⟩ : V)
      set b0 : V := (σB.symm ⟨x, hxB⟩ : V)
      have hpre : ∀ y (hy : y ∈ B), (σB ⟨y, hy⟩ : V) = x → y = b0 := fun y hy h => by
        have : σB ⟨y, hy⟩ = ⟨x, hxB⟩ := Subtype.ext h
        rw [← Equiv.eq_symm_apply] at this
        exact congrArg Subtype.val this
      have hAno : ∀ y, ¬ ((∃ hu : x ∈ A, (σA ⟨x, hu⟩ : V) = y ∧ ∀ j, (J.starA j).1 ≠ x) ∨
          (∃ hv : y ∈ A, (σA ⟨y, hv⟩ : V) = x ∧ ∀ j, (J.starA j).1 ≠ y)) := by
        rintro y (⟨hu, -⟩ | ⟨hv, h, -⟩)
        · exact hxA hu
        · exact hxA (h ▸ (σA ⟨y, hv⟩).2)
      by_cases hs : ∃ i, (J.starB i).1 = x
      · refine (card_le_card (t := {b0} ∪ Jn) fun y hy => ?_).trans
          ((card_union_le _ _).trans (by rw [card_singleton]; have := hJn1 (Or.inr hxB); omega))
        rw [mem_filter] at hy
        rcases hy.2 with h | h | ⟨-, -, hn⟩ | ⟨hv, h, -⟩ | h
        · exact absurd (Or.inl h) (hAno y)
        · exact absurd (Or.inr h) (hAno y)
        · obtain ⟨i, hi⟩ := hs
          exact absurd hi (hn i)
        · exact mem_union_left _ (mem_singleton.mpr (hpre y hv h))
        · exact mem_union_right _ (hmemJ y h)
      · by_cases he : ∃ i, (J.starB i).2 = x
        · refine (card_le_card (t := {b1} ∪ Jn) fun y hy => ?_).trans
            ((card_union_le _ _).trans (by rw [card_singleton]; have := hJn1 (Or.inr hxB); omega))
          rw [mem_filter] at hy
          rcases hy.2 with h | h | ⟨_, h, -⟩ | ⟨hv, h, hn⟩ | h
          · exact absurd (Or.inl h) (hAno y)
          · exact absurd (Or.inr h) (hAno y)
          · exact mem_union_left _ (mem_singleton.mpr h.symm)
          · obtain ⟨i, hi⟩ := he
            have h1 : y = b0 := hpre y hv h
            have h2 : (J.starB i).1 = b0 := hpre _ (hSB i).1 ((hMB i).trans hi)
            exact absurd (h2.trans h1.symm) (hn i)
          · exact mem_union_right _ (hmemJ y h)
        · refine (card_le_card (t := {b1, b0}) fun y hy => ?_).trans card_le_two
          rw [mem_filter] at hy
          rcases hy.2 with h | h | ⟨_, h, -⟩ | ⟨hv, h, -⟩ | h
          · exact absurd (Or.inl h) (hAno y)
          · exact absurd (Or.inr h) (hAno y)
          · rw [mem_insert]; exact Or.inl h.symm
          · rw [mem_insert, mem_singleton]; exact Or.inr (hpre y hv h)
          · rcases hJ.starB_of_edge hAB hA hB hxB (hRj x y h) with h' | h'
            · exact absurd h' hs
            · exact absurd h' he
    · refine (card_le_card fun y hy => ?_).trans hJn2
      rw [mem_filter] at hy
      rcases hy.2 with ⟨hu, -⟩ | ⟨hv, h, -⟩ | ⟨hu, -⟩ | ⟨hv, h, -⟩ | h
      · exact absurd hu hxA
      · exact absurd (h ▸ (σA ⟨y, hv⟩).2) hxA
      · exact absurd hu hxB
      · exact absurd (h ▸ (σB ⟨y, hv⟩).2) hxB
      · exact hmemJ y h

/-- A cyclic list without repetitions of length at least `3` along a symmetric relation in which
every vertex of the list has at most two neighbours: the relation at the vertices of the list is
exactly the cycle adjacency. -/
theorem rel_iff_cycAdj_of_deg {T : List V} {R : V → V → Prop} (hR : ∀ a b, R a b → R b a)
    (hnd : T.Nodup) (hc : CycChain R T) (h3 : 3 ≤ T.length)
    (hdeg : ∀ u ∈ T, #(univ.filter (R u)) ≤ 2) {u v : V} (hu : u ∈ T) :
    R u v ↔ CycAdj T u v := by
  refine ⟨fun h => ?_, hc.cycAdj_le hR⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_cycAdj hnd h3 hu
  have hsub : ({a, b} : Finset V) ⊆ univ.filter (R u) := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨mem_univ _, hc.cycAdj_le hR ha⟩
    · exact ⟨mem_univ _, hc.cycAdj_le hR hb⟩
  have heq : univ.filter (R u) = {a, b} :=
    (eq_of_subset_of_card_le hsub (by rw [card_pair hab]; exact hdeg u hu)).symm
  have hv : v ∈ univ.filter (R u) := mem_filter.mpr ⟨mem_univ _, h⟩
  rw [heq, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ha
  · exact hb

theorem length_eq_card_of_nodup_mem {T : List V} {W : Finset V} (hnd : T.Nodup)
    (hmem : ∀ v, v ∈ T ↔ v ∈ W) : T.length = #W := by
  have : T.toFinset = W := by
    ext x
    rw [List.mem_toFinset]
    exact hmem x
  rw [← List.toFinset_card_of_nodup hnd, this]

end CKLOT
