/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.AssemblyTransfer
public import OverfullWork.OsthusStadenH1Profile

@[expose] public section

/-!
# Small facts for the assembly

Degrees of the ordinary lift, degrees in induced digraphs, cells equal to their cluster,
rotations of clusters, and loops of the encoded host.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.InducedDigraphSampling
open OverfullWork.DirectedRegularPairs
open scoped Classical

section degrees

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ}

omit [DecidableEq α] in
theorem ordinaryLift_eq_lift (H : Digraph α) :
    ordinaryLift (T := T) H =
      liftDirectedPair Function.Embedding.inl Function.Embedding.inl H := by
  ext u v
  constructor
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨a,b,rfl,rfl,h⟩
  · rintro ⟨a,b,rfl,rfl,h⟩
    exact ⟨a,b,rfl,rfl,h⟩

omit [DecidableEq α] in
theorem degrees_ordinaryLift_inl (H : Digraph α) (a : α) :
    inDegree (ordinaryLift (T := T) H) (Sum.inl a) = inDegree H a ∧
      outDegree (ordinaryLift (T := T) H) (Sum.inl a) = outDegree H a := by
  rw [ordinaryLift_eq_lift]
  have hi := lift_pair_semidegree (Function.Embedding.inl (β := Fin T))
    Function.Embedding.inl H false a
  have ho := lift_pair_semidegree (Function.Embedding.inl (β := Fin T))
    Function.Embedding.inl H true a
  simp only [pairSemidegree,Bool.false_eq_true,if_false,if_true] at hi ho
  exact ⟨hi,ho⟩

omit [DecidableEq α] in
theorem degrees_ordinaryLift_inr (H : Digraph α) (k : Fin T) :
    inDegree (ordinaryLift (T := T) H) (Sum.inr k) = 0 ∧
      outDegree (ordinaryLift (T := T) H) (Sum.inr k) = 0 := by
  constructor
  · unfold inDegree inNeighbours
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    simp only [mem_filter,mem_univ,true_and] at hu
    obtain ⟨a,b,-,hb,-⟩ := hu
    exact Sum.inl_ne_inr hb.symm
  · unfold outDegree
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    simp only [mem_filter,mem_univ,true_and] at hu
    obtain ⟨a,b,ha,-,-⟩ := hu
    exact Sum.inl_ne_inr ha.symm

end degrees

section induced

variable {V : Type*} [Fintype V]

theorem degrees_induced_of_ordinary (D : Digraph V) (Z : Finset V)
    (hD : ∀ x y, D.Adj x y → x ∉ Z ∧ y ∉ Z) (v : ↥Zᶜ) :
    inDegree (induced D Zᶜ) v = inDegree D v.val ∧
      outDegree (induced D Zᶜ) v = outDegree D v.val := by
  constructor
  · unfold inDegree inNeighbours
    rw [←card_map (Function.Embedding.subtype (· ∈ Zᶜ))]
    congr 1
    ext u
    simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hu
      exact ⟨⟨u,mem_compl.mpr (hD u v hu).1⟩,hu,rfl⟩
  · unfold outDegree
    rw [←card_map (Function.Embedding.subtype (· ∈ Zᶜ))]
    congr 1
    ext u
    simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hw
    · intro hu
      exact ⟨⟨u,mem_compl.mpr (hD v u hu).2⟩,hu,rfl⟩

theorem degrees_bot (x : V) : inDegree (⊥ : Digraph V) x = 0 ∧ outDegree (⊥ : Digraph V) x = 0 := by
  constructor
  · unfold inDegree inNeighbours
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    simp only [mem_filter,mem_univ,true_and,Digraph.bot_adj] at hu
  · unfold outDegree
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro u hu
    simp only [mem_filter,mem_univ,true_and,Digraph.bot_adj] at hu

end induced

/-- A cell equal to its cluster is a uniform profile cell for one style. -/
theorem uniformProfileCell_self {V J : Type*} (profiles : J → Finset V) (P : Finset V)
    {ε : ℝ} (hε : 0 ≤ ε) : UniformProfileCell profiles P P 1 ε := by
  intro j _
  rw [Nat.cast_one,div_one,sub_self,abs_zero]
  exact mul_nonneg hε (by unfold profileCount; positivity)

theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_modulo] at hv
  have hi := i.isLt
  by_cases h1 : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    omega
  · have : i.val+1 = n := by omega
    rw [this,Nat.mod_self] at hv
    omega

theorem finRotate_two_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val_modulo,finRotate_val_modulo] at hv
  have hi := i.isLt
  by_cases h1 : i.val+1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : i.val+1+1 < n
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have : i.val+1+1 = n := by omega
      rw [this,Nat.mod_self] at hv
      omega
  · have : i.val+1 = n := by omega
    rw [this,Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega

theorem finCongr_finRotate {a b : ℕ} (h : a = b) (i : Fin a) :
    finCongr h (finRotate a i) = finRotate b (finCongr h i) := by
  cases h
  simp only [finCongr_refl, Equiv.refl_apply]

theorem encodedHost_loopless {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} {ι : Type*}
    (G₀ : Digraph α) (rows : ι → Fin T → α × α) (hLoop : ∀ v, ¬ G₀.Adj v v) (u : α ⊕ Fin T) :
    ¬ (encodedHost G₀ rows).Adj u u := by
  rintro (⟨a,b,rfl,hb,h⟩ | ⟨p,⟨k,h1,h2⟩ | ⟨k,h1,h2⟩⟩)
  · rw [Sum.inl.injEq] at hb
    subst hb
    exact hLoop a h
  · rw [h1] at h2
    exact Sum.inl_ne_inr h2
  · rw [h1] at h2
    exact Sum.inr_ne_inl h2

end CKLOT
