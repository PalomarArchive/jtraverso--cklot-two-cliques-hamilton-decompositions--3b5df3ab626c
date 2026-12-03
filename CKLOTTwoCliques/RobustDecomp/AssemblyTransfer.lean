/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.EncodedPacking
public import CKLOTTwoCliques.RobustDecomp.UniversalWalk
public import OverfullWork.KuhnOsthusWrappedPairCoordinates

@[expose] public section

/-!
# Transfer of the regularity hypotheses to the encoded host

The regularity hypotheses of the assembly are stated for an ordinary digraph `G₀` on `α`. The
lemmas of PALOMAR-2026-11-22-000032 use them in the encoded host on `α ⊕ Fin T`, on the images of
the clusters under `Sum.inl`, and in the induced digraph on the ordinary vertices. Also:
monotonicity of (lower) superregularity in `ε`, interval pieces in larger hosts, and the universal
walk on any even number of clusters.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open OverfullWork.InducedDigraphSampling
open scoped Classical

section mono

variable {V : Type*}

theorem IsUniform.mono_eps {D : Digraph V} {ε ε' : ℝ} {U W : Finset V}
    (h : IsUniform D ε U W) (hε : ε ≤ ε') : IsUniform D ε' U W := by
  intro A hA B hB hAs hBs
  have hU : (U.card:ℝ)*ε ≤ (U.card:ℝ)*ε' := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)
  have hW : (W.card:ℝ)*ε ≤ (W.card:ℝ)*ε' := mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)
  exact (h A hA B hB (hU.trans hAs) (hW.trans hBs)).trans_le hε

theorem IsSuperregularPair.mono_eps [Fintype V] {D : Digraph V} {ε ε' d : ℝ} {A B : Finset V}
    (h : IsSuperregularPair D ε d A B) (hε : ε ≤ ε') : IsSuperregularPair D ε' d A B := by
  obtain ⟨hU,hd,hout,hin⟩ := h
  refine ⟨IsUniform.mono_eps hU hε,hd.trans hε,fun x hx => (hout x hx).trans ?_,fun y hy => (hin y hy).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)

theorem IsLowerSuperregularPair.mono_eps [Fintype V] {D : Digraph V} {ε ε' d : ℝ}
    {A B : Finset V} (h : IsLowerSuperregularPair D ε d A B) (hε : ε ≤ ε') :
    IsLowerSuperregularPair D ε' d A B := by
  obtain ⟨c,hc,hc1,hp⟩ := h
  exact ⟨c,hc,hc1,IsSuperregularPair.mono_eps hp hε⟩

end mono

section pull

variable {W X : Type*} [Fintype W] [Fintype X]

theorem map_filter_eq_of_subset (e : X ↪ W) (A : Finset X) (B : Finset W) (hB : B ⊆ A.map e) :
    (A.filter (fun x => e x ∈ B)).map e = B := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp (hB hy)
    exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

/-- Uniformity of a pulled back digraph gives uniformity on the images. -/
theorem uniform_of_pullDirectedPair (G : Digraph W) (a b : X ↪ W) (P Q : Finset X) (ε : ℝ)
    (h : IsUniform (pullDirectedPair a b G) ε P Q) : IsUniform G ε (P.map a) (Q.map b) := by
  intro S hS T hT hSs hTs
  let S' := P.filter (fun x => a x ∈ S)
  let T' := Q.filter (fun y => b y ∈ T)
  have hS' : S'.map a = S := map_filter_eq_of_subset a P S hS
  have hT' : T'.map b = T := map_filter_eq_of_subset b Q T hT
  have hSs' : (P.card:ℝ)*ε ≤ (S'.card:ℝ) := by simpa only [←hS',card_map] using hSs
  have hTs' : (Q.card:ℝ)*ε ≤ (T'.card:ℝ) := by simpa only [←hT',card_map] using hTs
  have hReg := h S' (filter_subset _ _) T' (filter_subset _ _) hSs' hTs'
  simpa only [density_pullDirectedPair,hS',hT'] using hReg

theorem lowerSuperregular_of_pullDirectedPair (G : Digraph W) (a b : X ↪ W) (P Q : Finset X)
    (ε d : ℝ) (h : IsLowerSuperregularPair (pullDirectedPair a b G) ε d P Q) :
    IsLowerSuperregularPair G ε d (P.map a) (Q.map b) := by
  obtain ⟨c,hc,hc1,hp⟩ := h
  exact ⟨c,hc,hc1,superregular_of_pullDirectedPair G a b P Q ε c hp⟩

/-- Lower superregularity in the induced digraph on a subtype, from the images. -/
theorem lowerSuperregular_induced {Z : Finset W} (G : Digraph W) (A B : Finset ↥Zᶜ)
    (P Q : Finset W) (hA : A.map (Function.Embedding.subtype _) = P)
    (hB : B.map (Function.Embedding.subtype _) = Q) (ε d : ℝ)
    (h : IsLowerSuperregularPair G ε d P Q) : IsLowerSuperregularPair (induced G Zᶜ) ε d A B := by
  obtain ⟨d',hLow,hHigh,hPair⟩ := h
  change IsLowerSuperregularPair (pullDirectedPair (Function.Embedding.subtype _)
    (Function.Embedding.subtype _) G) ε d A B
  refine ⟨d',hLow,hHigh,superregular_pullDirectedPair G _ _ A B ε d' ?_⟩
  rwa [hA,hB]

end pull

section encoded

variable {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} {ι : Type*}

omit [Fintype α] [DecidableEq α] in
theorem ordinaryLift_inl_inl (G₀ : Digraph α) (a b : α) :
    (ordinaryLift (T := T) G₀).Adj (Sum.inl a) (Sum.inl b) ↔ G₀.Adj a b := by
  constructor
  · rintro ⟨a',b',ha,hb,h⟩
    rw [Sum.inl.injEq] at ha hb
    subst ha hb
    exact h
  · exact fun h => ⟨a,b,rfl,rfl,h⟩

omit [DecidableEq α] in
theorem pull_ordinaryLift (G₀ : Digraph α) :
    pullDirectedPair Function.Embedding.inl Function.Embedding.inl (ordinaryLift (T := T) G₀) = G₀ := by
  ext a b
  exact ordinaryLift_inl_inl G₀ a b

omit [DecidableEq α] in
theorem pull_encodedHost (G₀ : Digraph α) (rows : ι → Fin T → α × α) :
    pullDirectedPair Function.Embedding.inl Function.Embedding.inl (encodedHost G₀ rows) = G₀ := by
  ext a b
  exact encodedHost_inl_inl G₀ rows a b

omit [DecidableEq α] in
theorem card_dummies : (dummies α T).card = T := by
  simp [dummies]

omit [Fintype α] [DecidableEq α] in
theorem inl_not_mem_dummies [Fintype α] (a : α) : (Sum.inl a : α ⊕ Fin T) ∉ dummies α T := by
  rw [mem_dummies]
  rintro ⟨k,hk⟩
  exact Sum.inl_ne_inr hk

omit [DecidableEq α] in
theorem map_inl_disjoint_dummies (P : Finset α) :
    Disjoint (P.map (Function.Embedding.inl (β := Fin T))) (dummies α T) := by
  rw [disjoint_left]
  intro x hx
  obtain ⟨a,-,rfl⟩ := mem_map.mp hx
  exact inl_not_mem_dummies a

omit [DecidableEq α] in
/-- Uniform profile cells transfer to the ordinary lift (dummy profiles are empty). -/
theorem UniformProfileCell.ordinaryLift_in (G₀ : Digraph α) {P C : Finset α} {K : ℕ} {ε : ℝ}
    (h : UniformProfileCell (OverfullWork.DirectedRobustExpansion.inProfile G₀) P C K ε) :
    UniformProfileCell (OverfullWork.DirectedRobustExpansion.inProfile (ordinaryLift (T := T) G₀))
      (P.map Function.Embedding.inl) (C.map Function.Embedding.inl) K ε := by
  intro v hv
  rcases v with a | k
  · have hp (X : Finset α) : profileCount (X.map Function.Embedding.inl)
        (OverfullWork.DirectedRobustExpansion.inProfile (ordinaryLift (T := T) G₀) (Sum.inl a)) = profileCount X (OverfullWork.DirectedRobustExpansion.inProfile G₀ a) := by
      unfold OverfullWork.DirectedRobustExpansion.inProfile
      rw [←profile_pull_embedding Function.Embedding.inl X]
      congr 2
      ext x
      simp only [mem_filter,mem_univ,true_and,Function.Embedding.inl_apply]
      exact ordinaryLift_inl_inl G₀ x a
    rw [hp C,hp P]
    rw [hp P,card_map] at hv
    exact h a hv
  · have h0 (X : Finset (α ⊕ Fin T)) :
        profileCount X (OverfullWork.DirectedRobustExpansion.inProfile (ordinaryLift (T := T) G₀) (Sum.inr k)) = 0 := by
      unfold profileCount OverfullWork.DirectedRobustExpansion.inProfile
      rw [Nat.cast_eq_zero,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro u hu
      have hu' := (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu
      obtain ⟨a,b,-,hb,-⟩ := (mem_filter.mp hu'.2).2
      exact Sum.inl_ne_inr hb.symm
    rw [h0,h0]
    simp

omit [DecidableEq α] in
theorem UniformProfileCell.ordinaryLift_out (G₀ : Digraph α) {P C : Finset α} {K : ℕ} {ε : ℝ}
    (h : UniformProfileCell (OverfullWork.DirectedRobustExpansion.outProfile G₀) P C K ε) :
    UniformProfileCell (OverfullWork.DirectedRobustExpansion.outProfile (ordinaryLift (T := T) G₀))
      (P.map Function.Embedding.inl) (C.map Function.Embedding.inl) K ε := by
  intro v hv
  rcases v with a | k
  · have hp (X : Finset α) : profileCount (X.map Function.Embedding.inl)
        (OverfullWork.DirectedRobustExpansion.outProfile (ordinaryLift (T := T) G₀) (Sum.inl a)) = profileCount X (OverfullWork.DirectedRobustExpansion.outProfile G₀ a) := by
      unfold OverfullWork.DirectedRobustExpansion.outProfile
      rw [←profile_pull_embedding Function.Embedding.inl X]
      congr 2
      ext x
      simp only [mem_filter,mem_univ,true_and,Function.Embedding.inl_apply]
      exact ordinaryLift_inl_inl G₀ a x
    rw [hp C,hp P]
    rw [hp P,card_map] at hv
    exact h a hv
  · have h0 (X : Finset (α ⊕ Fin T)) :
        profileCount X (OverfullWork.DirectedRobustExpansion.outProfile (ordinaryLift (T := T) G₀) (Sum.inr k)) = 0 := by
      unfold profileCount OverfullWork.DirectedRobustExpansion.outProfile
      rw [Nat.cast_eq_zero,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro u hu
      have hu' := (@Finset.mem_inter _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mp hu
      obtain ⟨a,b,ha,-,-⟩ := (mem_filter.mp hu'.2).2
      exact Sum.inl_ne_inr ha.symm
    rw [h0,h0]
    simp

omit [DecidableEq α] in
theorem uniform_ordinaryLift (G₀ : Digraph α) {P Q : Finset α} {ε : ℝ}
    (h : IsUniform G₀ ε P Q) :
    IsUniform (ordinaryLift (T := T) G₀) ε (P.map Function.Embedding.inl)
      (Q.map Function.Embedding.inl) := by
  apply uniform_of_pullDirectedPair
  rwa [pull_ordinaryLift]

omit [DecidableEq α] in
theorem density_ordinaryLift (G₀ : Digraph α) (P Q : Finset α) :
    density (ordinaryLift (T := T) G₀) (P.map Function.Embedding.inl)
      (Q.map Function.Embedding.inl) = density G₀ P Q := by
  rw [←density_pullDirectedPair,pull_ordinaryLift]

omit [DecidableEq α] in
theorem lowerSuperregular_ordinaryLift (G₀ : Digraph α) {P Q : Finset α} {ε d : ℝ}
    (h : IsLowerSuperregularPair G₀ ε d P Q) :
    IsLowerSuperregularPair (ordinaryLift (T := T) G₀) ε d (P.map Function.Embedding.inl)
      (Q.map Function.Embedding.inl) := by
  apply lowerSuperregular_of_pullDirectedPair
  rwa [pull_ordinaryLift]

omit [DecidableEq α] in
theorem lowerSuperregular_encodedHost (G₀ : Digraph α) (rows : ι → Fin T → α × α)
    {P Q : Finset α} {ε d : ℝ} (h : IsLowerSuperregularPair G₀ ε d P Q) :
    IsLowerSuperregularPair (encodedHost G₀ rows) ε d (P.map Function.Embedding.inl)
      (Q.map Function.Embedding.inl) := by
  apply lowerSuperregular_of_pullDirectedPair
  rwa [pull_encodedHost]

end encoded

section interval

variable {V : Type*} [Fintype V]

/-- An interval piece is a piece in every host containing its arcs. -/
def originalIntervalOfLe {G G' : Digraph V} {Z A S T : Finset V}
    (P : OriginalInterval G Z A S T) (h : P.digraph ≤ G') : OriginalInterval G' Z A S T where
  digraph := P.digraph
  le := h
  path_system := P.path_system
  cover := P.cover
  no_internal := P.no_internal
  slots := P.slots
  exceptional_inside := P.exceptional_inside
  exceptional_matching := P.exceptional_matching
  projection := P.projection

@[simp] theorem originalIntervalOfLe_digraph {G G' : Digraph V} {Z A S T : Finset V}
    (P : OriginalInterval G Z A S T) (h : P.digraph ≤ G') :
    (originalIntervalOfLe P h).digraph = P.digraph := rfl

end interval

/-- The universal walk on any even number `n = 2h` of clusters. -/
theorem exists_universal_walk {n h : ℕ} (hn : n = 2*h) (hh : 0 < h) :
    ∃ (W : Fin 2 → Equiv.Perm (Fin n)) (l : Fin n → List (Fin n)),
      HasSpanningCycle (fun e f : (Σ _ : Fin 2, Fin n) => W e.1 e.2 = f.2) ∧
      (∀ i, (i :: l i).getLast? = some (finRotate n i)) ∧
      (∀ x y, ((univ : Finset (Fin 2)).filter (fun j => W j x = y)).card =
        elementaryChordMultiplicity (finRotate n) l x y + if finRotate n x = y then
          2 - (∑ z, elementaryChordMultiplicity (finRotate n) l x z) else 0) ∧
      (∀ a i, W a i = finRotate n i ∨ W a i = finRotate n (finRotate n i)) := by
  subst hn
  refine ⟨walkW h,walkRoutes h,walk_hasSpanningCycle hh,walkRoutes_last h,walk_multiplicity hh,?_⟩
  intro a i
  unfold walkW
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

end CKLOT
