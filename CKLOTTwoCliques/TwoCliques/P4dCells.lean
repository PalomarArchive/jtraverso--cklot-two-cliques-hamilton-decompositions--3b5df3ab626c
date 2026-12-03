/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dStarLoc
public import CKLOTTwoCliques.TwoCliques.P4dSidePkg

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: the cells of the sides from the scheme

The hypotheses of `exists_side_package` on the cells, for the fine clusters of Lemma 2.4.2
reindexed by `e : Fin (q/f) × Fin (f*j) ≃ Fin K` (style, coarse position):

* `cells_of_partition`: `Acl (e x) ⊆ A`, pairwise disjoint, of size `m`, covering `A`;
* `cells_miss`: `(1 - ε₂) m ≤ neighboursIn G₁ (Acl (e x)) v` for `v ∈ A`, from (Sch3) of the
  side graph (`p4d_neighboursIn_mono`);
* `starA_regC`, `starA_regP`: the fictive pairs of the systems of `exists_label_systems` lie in
  the eligible regions `regC`, `regP` (and `starB_…` for side `B`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem p4d_neighboursIn_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (T : Finset V) (v : V) : neighboursIn H T v ≤ neighboursIn G T v := by
  unfold neighboursIn
  apply card_le_card
  intro y hy
  simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hy ⊢
  exact ⟨hHG hy.1, hy.2⟩

omit [Fintype V] in
theorem sideGraph_le (G : SimpleGraph V) (A B : Finset V) : sideGraph G A B ≤ G :=
  fun _ _ h => h.1

theorem cells_of_partition {K m L N : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (e : Fin L × Fin N ≃ Fin K) :
    (∀ x, Acl (e x) ⊆ clusterUnion Acl) ∧
    (∀ x y, x ≠ y → Disjoint (Acl (e x)) (Acl (e y))) ∧ (∀ x, #(Acl (e x)) = m) ∧
    (∀ v ∈ clusterUnion Acl, ∃ x, v ∈ Acl (e x)) ∧
    (∀ x, Bcl (e x) ⊆ clusterUnion Bcl) ∧
    (∀ x y, x ≠ y → Disjoint (Bcl (e x)) (Bcl (e y))) ∧ (∀ x, #(Bcl (e x)) = m) ∧
    (∀ v ∈ clusterUnion Bcl, ∃ x, v ∈ Bcl (e x)) := by
  refine ⟨fun x v hv => mem_clusterUnion.mpr ⟨_, hv⟩,
    fun x y hxy => hP.disj_A (fun h => hxy (e.injective h)), fun x => hP.card_A _,
    fun v hv => ?_, fun x v hv => mem_clusterUnion.mpr ⟨_, hv⟩,
    fun x y hxy => hP.disj_B (fun h => hxy (e.injective h)), fun x => hP.card_B _,
    fun v hv => ?_⟩
  · obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
    exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩
  · obtain ⟨i, hi⟩ := mem_clusterUnion.mp hv
    exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact hi⟩

theorem cells_miss {G₁ : SimpleGraph V} [DecidableRel G₁.Adj] {K m : ℕ} {ε₀ ε₂ : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hS : IsScheme (sideGraph G₁ (clusterUnion Acl) (clusterUnion Bcl)) K m ε₀ ε₂ A₀ B₀ Acl Bcl) :
    (∀ i, ∀ v ∈ clusterUnion Acl, (1 - ε₂) * m ≤ (neighboursIn G₁ (Acl i) v : ℝ)) ∧
    (∀ i, ∀ v ∈ clusterUnion Bcl, (1 - ε₂) * m ≤ (neighboursIn G₁ (Bcl i) v : ℝ)) := by
  refine ⟨fun i v hv => (hS.degA i v hv).trans ?_, fun i v hv => (hS.degB i v hv).trans ?_⟩
  · exact_mod_cast p4d_neighboursIn_mono (sideGraph_le _ _ _) _ _
  · exact_mod_cast p4d_neighboursIn_mono (sideGraph_le _ _ _) _ _

/-- Chord labels: the fictive pairs `J*_A` lie in the eligible region. -/
theorem starA_regC {K m f j q r₃ : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (e : Fin (q/f) × Fin (f*j) ≃ Fin K) (hj : 0 < j) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J)
    (b : Fin r₃ × (Fin (q/f) × Fin f))
    (hloc : ∃ t₁ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
      ∃ t₂ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
        J.IsLocalized A₀ B₀ (Acl (e (b.2.1, intervalPosition b.2.2 t₁)))
          (Bcl (e (b.2.1, intervalPosition b.2.2 t₂)))) (i : Fin (J.ℓ + J.na)) :
    (J.starA i).1 ∈ regC (fun x => Acl (e x)) hj b ∧
      (J.starA i).2 ∈ regC (fun x => Acl (e x)) hj b := by
  obtain ⟨t₁, ht₁, t₂, -, hl⟩ := hloc
  obtain ⟨h1, h2⟩ := starA_mem_cluster hP hJ hl i
  exact ⟨mem_biUnion.mpr ⟨t₁, ht₁, h1⟩, mem_biUnion.mpr ⟨t₁, ht₁, h2⟩⟩

/-- Chord labels: the fictive pairs `J*_B` lie in the eligible region. -/
theorem starB_regC {K m f j q r₃ : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (e : Fin (q/f) × Fin (f*j) ≃ Fin K) (hj : 0 < j) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J)
    (b : Fin r₃ × (Fin (q/f) × Fin f))
    (hloc : ∃ t₁ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
      ∃ t₂ ∈ windingEndpointPositions (⟨0, hj⟩ : Fin j),
        J.IsLocalized A₀ B₀ (Acl (e (b.2.1, intervalPosition b.2.2 t₁)))
          (Bcl (e (b.2.1, intervalPosition b.2.2 t₂)))) (i : Fin (J.ℓ + J.nb)) :
    (J.starB i).1 ∈ regC (fun x => Bcl (e x)) hj b ∧
      (J.starB i).2 ∈ regC (fun x => Bcl (e x)) hj b := by
  obtain ⟨t₁, -, t₂, ht₂, hl⟩ := hloc
  obtain ⟨h1, h2⟩ := starB_mem_cluster hP hJ hl i
  exact ⟨mem_biUnion.mpr ⟨t₂, ht₂, h1⟩, mem_biUnion.mpr ⟨t₂, ht₂, h2⟩⟩

/-- Parity labels: the fictive pairs `J*_A` lie in the eligible region. -/
theorem starA_regP {K m n f j jP q s : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (e : Fin (q/f) × Fin (f*j) ≃ Fin K) (hi : n = f*j) (hiP : n = 7*jP) (hiP' : f*j = 7*jP)
    (hjP : 0 < jP) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J)
    (b : Fin s × (Fin 1 × Fin 7))
    (hloc : ∃ h₁ h₂ : Fin (q/f), ∃ t₁ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
      ∃ t₂ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
        J.IsLocalized A₀ B₀ (Acl (e (h₁, finCongr hiP'.symm (intervalPosition b.2.2 t₁))))
          (Bcl (e (h₂, finCongr hiP'.symm (intervalPosition b.2.2 t₂)))))
    (i : Fin (J.ℓ + J.na)) :
    (J.starA i).1 ∈ regP (fun x => Acl (e x)) hi hiP hjP b ∧
      (J.starA i).2 ∈ regP (fun x => Acl (e x)) hi hiP hjP b := by
  obtain ⟨h₁, h₂, t₁, ht₁, t₂, ht₂, hl⟩ := hloc
  obtain ⟨h1, h2⟩ := starA_mem_cluster hP hJ hl i
  have he : finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t₁)) =
      finCongr hiP'.symm (intervalPosition b.2.2 t₁) := Fin.ext rfl
  refine ⟨mem_biUnion.mpr ⟨t₁, ht₁, mem_coarseCl.mpr ⟨h₁, ?_⟩⟩,
    mem_biUnion.mpr ⟨t₁, ht₁, mem_coarseCl.mpr ⟨h₁, ?_⟩⟩⟩
  · rw [he]; exact h1
  · rw [he]; exact h2

/-- Parity labels: the fictive pairs `J*_B` lie in the eligible region. -/
theorem starB_regP {K m n f j jP q s : ℕ} {ε₀ : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (e : Fin (q/f) × Fin (f*j) ≃ Fin K) (hi : n = f*j) (hiP : n = 7*jP) (hiP' : f*j = 7*jP)
    (hjP : 0 < jP) {J : ExcSys V}
    (hJ : IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ J)
    (b : Fin s × (Fin 1 × Fin 7))
    (hloc : ∃ h₁ h₂ : Fin (q/f), ∃ t₁ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
      ∃ t₂ ∈ windingEndpointPositions (⟨0, hjP⟩ : Fin jP),
        J.IsLocalized A₀ B₀ (Acl (e (h₁, finCongr hiP'.symm (intervalPosition b.2.2 t₁))))
          (Bcl (e (h₂, finCongr hiP'.symm (intervalPosition b.2.2 t₂)))))
    (i : Fin (J.ℓ + J.nb)) :
    (J.starB i).1 ∈ regP (fun x => Bcl (e x)) hi hiP hjP b ∧
      (J.starB i).2 ∈ regP (fun x => Bcl (e x)) hi hiP hjP b := by
  obtain ⟨h₁, h₂, t₁, ht₁, t₂, ht₂, hl⟩ := hloc
  obtain ⟨h1, h2⟩ := starB_mem_cluster hP hJ hl i
  have he : finCongr hi (finCongr hiP.symm (intervalPosition b.2.2 t₂)) =
      finCongr hiP'.symm (intervalPosition b.2.2 t₂) := Fin.ext rfl
  refine ⟨mem_biUnion.mpr ⟨t₂, ht₂, mem_coarseCl.mpr ⟨h₂, ?_⟩⟩,
    mem_biUnion.mpr ⟨t₂, ht₂, mem_coarseCl.mpr ⟨h₂, ?_⟩⟩⟩
  · rw [he]; exact h1
  · rw [he]; exact h2

end CKLOT
