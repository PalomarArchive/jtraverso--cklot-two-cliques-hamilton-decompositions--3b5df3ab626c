/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ApproxDecomp

/-!
# The fictive matchings `J*_A`, `J*_B` for any number of `AB`-paths

`ExcSys.starA_sep_ell`, `ExcSys.starB_sep_ell`: for every exceptional system whose paths are
vertex-disjoint, the fictive arcs `J*_{A,dir}` (and `J*_{B,dir}`) form a loop-free matching. This
generalizes `ExcSys.starA_sep`/`starB_sep` (`ℓ = 1`) and `starA_sep_zero`/`starB_sep_zero`
(`ℓ = 0`) to every `ℓ`.
-/

@[expose] public section

namespace CKLOT

variable {V : Type*}

/-- For every `ℓ`, the fictive arcs `J*_A` form a loop-free matching. -/
theorem ExcSys.starA_sep_ell (J : ExcSys V) (h : J.verts.Nodup) :
    (∀ j j', j ≠ j' → (J.starA j).1 ≠ (J.starA j').1 ∧ (J.starA j).1 ≠ (J.starA j').2 ∧
      (J.starA j).2 ≠ (J.starA j').1 ∧ (J.starA j).2 ≠ (J.starA j').2) ∧
    (∀ j, (J.starA j).1 ≠ (J.starA j).2) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  have h' := h
  unfold ExcSys.verts at h'
  obtain ⟨hnd, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hN : ∀ p ∈ (ExcSys.mk ℓ pa pb na aa nb bb).paths, p.toList.Nodup :=
    fun p hp => hnd _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have Da : ∀ i i', i ≠ i' → (pa i).toList.Disjoint (pa i').toList := by
    intro i i' hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · exact hpw.1.1.1 h1
    · exact (hpw.1.1.1 h1).symm
  have Db : ∀ i i', i ≠ i' → (pb i).toList.Disjoint (pb i').toList := by
    intro i i' hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · exact hpw.1.1.2.1 h1
    · exact (hpw.1.1.2.1 h1).symm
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
  set W : Fin (ℓ + na) → List V :=
    Fin.append (fun i => (pa i).toList ++ (pb i).toList) (fun k => (aa k).toList) with hWd
  have hW : ∀ j, ((ExcSys.mk ℓ pa pb na aa nb bb).starA j).1 ∈ W j ∧
      ((ExcSys.mk ℓ pa pb na aa nb bb).starA j).2 ∈ W j := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [ExcSys.starA, hWd, Fin.append_left]
      exact ⟨List.mem_append_left _ (pa i).src_mem, List.mem_append_right _ (pb i).src_mem⟩
    · simp only [ExcSys.starA, hWd, Fin.append_right]
      exact ⟨(aa k).src_mem, (aa k).tgt_mem⟩
  have hdisj : ∀ j j', j ≠ j' → (W j).Disjoint (W j') := by
    intro j j' hjj
    revert hjj
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j <;>
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) j' <;> intro hjj
    · have hii : i ≠ i' := fun e => hjj (by rw [e])
      simp only [hWd, Fin.append_left]
      exact List.disjoint_append_left.mpr
        ⟨List.disjoint_append_right.mpr ⟨Da i i' hii, D1 i i'⟩,
          List.disjoint_append_right.mpr ⟨(D1 i' i).symm, Db i i' hii⟩⟩
    · simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_left.mpr ⟨D2 i k', D3 i k'⟩
    · simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_right.mpr ⟨(D2 i' k).symm, (D3 i' k).symm⟩
    · simp only [hWd, Fin.append_right]
      exact D4 k k' (fun e => hjj (by rw [e]))
  refine ⟨sep_of_slots _ W hW hdisj, fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ExcSys.starA, Fin.append_left]
    exact fun e => D1 i i (pa i).src_mem (e ▸ (pb i).src_mem)
  · simp only [ExcSys.starA, Fin.append_right]
    exact JPath.src_ne_tgt (hN _ (ExcSys.mem_paths_aa _ k))

/-- For every `ℓ`, the fictive arcs `J*_B` form a loop-free matching. -/
theorem ExcSys.starB_sep_ell (J : ExcSys V) (h : J.verts.Nodup) :
    (∀ j j', j ≠ j' → (J.starB j).1 ≠ (J.starB j').1 ∧ (J.starB j).1 ≠ (J.starB j').2 ∧
      (J.starB j).2 ≠ (J.starB j').1 ∧ (J.starB j).2 ≠ (J.starB j').2) ∧
    (∀ j, (J.starB j).1 ≠ (J.starB j).2) := by
  obtain ⟨ℓ, pa, pb, na, aa, nb, bb⟩ := J
  have h' := h
  unfold ExcSys.verts at h'
  obtain ⟨hnd, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hN : ∀ p ∈ (ExcSys.mk ℓ pa pb na aa nb bb).paths, p.toList.Nodup :=
    fun p hp => hnd _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have Da : ∀ i i', i ≠ i' → (pa i).toList.Disjoint (pa i').toList := by
    intro i i' hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · exact hpw.1.1.1 h1
    · exact (hpw.1.1.1 h1).symm
  have Db : ∀ i i', i ≠ i' → (pb i).toList.Disjoint (pb i').toList := by
    intro i i' hi
    rcases lt_or_gt_of_ne hi with h1 | h1
    · exact hpw.1.1.2.1 h1
    · exact (hpw.1.1.2.1 h1).symm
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
  set W : Fin (ℓ + nb) → List V :=
    Fin.append (fun i => (pb i).toList ++ (pa (finRotate ℓ i)).toList)
      (fun k => (bb k).toList) with hWd
  have hW : ∀ j, ((ExcSys.mk ℓ pa pb na aa nb bb).starB j).1 ∈ W j ∧
      ((ExcSys.mk ℓ pa pb na aa nb bb).starB j).2 ∈ W j := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j
    · simp only [ExcSys.starB, hWd, Fin.append_left]
      exact ⟨List.mem_append_left _ (pb i).tgt_mem, List.mem_append_right _ (pa _).tgt_mem⟩
    · simp only [ExcSys.starB, hWd, Fin.append_right]
      exact ⟨(bb k).src_mem, (bb k).tgt_mem⟩
  have hdisj : ∀ j j', j ≠ j' → (W j).Disjoint (W j') := by
    intro j j' hjj
    revert hjj
    refine Fin.addCases (fun i => ?_) (fun k => ?_) j <;>
      refine Fin.addCases (fun i' => ?_) (fun k' => ?_) j' <;> intro hjj
    · have hii : i ≠ i' := fun e => hjj (by rw [e])
      have hrr : finRotate ℓ i ≠ finRotate ℓ i' := fun e => hii ((finRotate ℓ).injective e)
      simp only [hWd, Fin.append_left]
      exact List.disjoint_append_left.mpr
        ⟨List.disjoint_append_right.mpr ⟨Db i i' hii, (D1 (finRotate ℓ i') i).symm⟩,
          List.disjoint_append_right.mpr ⟨D1 (finRotate ℓ i) i',
            Da (finRotate ℓ i) (finRotate ℓ i') hrr⟩⟩
    · simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_left.mpr ⟨D3 i k', D2 (finRotate ℓ i) k'⟩
    · simp only [hWd, Fin.append_left, Fin.append_right]
      exact List.disjoint_append_right.mpr ⟨(D3 i' k).symm, (D2 (finRotate ℓ i') k).symm⟩
    · simp only [hWd, Fin.append_right]
      exact D4 k k' (fun e => hjj (by rw [e]))
  refine ⟨sep_of_slots _ W hW hdisj, fun j => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [ExcSys.starB, Fin.append_left]
    exact fun e => D1 (finRotate ℓ i) i (pa (finRotate ℓ i)).tgt_mem (e ▸ (pb i).tgt_mem)
  · simp only [ExcSys.starB, Fin.append_right]
    exact JPath.src_ne_tgt (hN _ (ExcSys.mem_paths_bb _ k))

end CKLOT
