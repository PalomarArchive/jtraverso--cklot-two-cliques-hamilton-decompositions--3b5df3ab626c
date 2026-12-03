/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dRowsJ

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: fictive pairs of localized systems lie in the cluster

`starA_mem_cluster`, `starB_mem_cluster`: for an exceptional cover `J` of a `(K, m, ε₀)`-partition
which is `(i, i')`-localized, the fictive pairs `J*_A` lie in `A_i` and `J*_B` in `B_{i'}`. This is
the eligibility hypothesis (`regC`/`regP`) of `exists_side_package` for the systems of
`exists_label_systems`.
-/

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem starA_mem_cluster {K m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J) {i i' : Fin K}
    (hloc : J.IsLocalized A₀ B₀ (Acl i) (Bcl i')) (j : Fin (J.ℓ + J.na)) :
    (J.starA j).1 ∈ Acl i ∧ (J.starA j).2 ∈ Acl i := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ExcSys.starA_mem hJ j
  have key : ∀ x, x ∈ clusterUnion Acl → x ∈ J.verts → x ∈ Acl i := by
    intro x hx hv
    obtain ⟨i₀, hi₀⟩ := mem_clusterUnion.mp hx
    have h := hloc x hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp (hP.disj_A_exc i₀) hi₀)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp (hP.disj_A_exc i₀) hi₀)
    · exact h
    · exact absurd h (disjoint_left.mp (hP.disj_AB i₀ i') hi₀)
  exact ⟨key _ h1 h3, key _ h2 h4⟩

theorem starB_mem_cluster {K m : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J) {i i' : Fin K}
    (hloc : J.IsLocalized A₀ B₀ (Acl i) (Bcl i')) (j : Fin (J.ℓ + J.nb)) :
    (J.starB j).1 ∈ Bcl i' ∧ (J.starB j).2 ∈ Bcl i' := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ExcSys.starB_mem hJ j
  have key : ∀ x, x ∈ clusterUnion Bcl → x ∈ J.verts → x ∈ Bcl i' := by
    intro x hx hv
    obtain ⟨i₀, hi₀⟩ := mem_clusterUnion.mp hx
    have h := hloc x hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp (hP.disj_B_exc i₀) hi₀)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp (hP.disj_B_exc i₀) hi₀)
    · exact absurd hi₀ (disjoint_left.mp (hP.disj_AB i i₀) h)
    · exact h
  exact ⟨key _ h1 h3, key _ h2 h4⟩

end CKLOT
