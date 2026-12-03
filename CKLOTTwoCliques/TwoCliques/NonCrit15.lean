/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit14

/-!
# Degrees in partitioned pair sets (CKLOT, proof of Lemma 2.7.3)

* `sum_edgeDeg_le_of_disjoint`, `edgeDeg_eq_sum_of_partition`: degrees in a disjoint family of
  pair sets add up to at most (exactly, if the family covers) the degree in the whole set;
* `sum_range_decode`: sums over `t < K·K·r` along the encoding `(Fin K × Fin K) × Fin r ≃ Fin
  (K·K·r)`.
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_edgeDeg_eq_card_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → Finset (V × V)) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) (v : V) :
    ∑ i ∈ s, edgeDeg (E i) v = #(s.biUnion fun i => (E i).filter fun p => p.1 = v ∨ p.2 = v) := by
  rw [card_biUnion]
  · rfl
  · intro i hi j hj hij
    exact disjoint_filter_filter (hdisj i hi j hj hij)

theorem sum_edgeDeg_le_of_disjoint {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → Finset (V × V)) (P : Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) (hsub : ∀ i ∈ s, E i ⊆ P)
    (v : V) : ∑ i ∈ s, edgeDeg (E i) v ≤ edgeDeg P v := by
  rw [sum_edgeDeg_eq_card_biUnion s E hdisj v]
  refine card_le_card fun p hp => ?_
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  exact mem_filter.mpr ⟨hsub i hi (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem edgeDeg_eq_sum_of_partition {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (E : ι → Finset (V × V)) (P : Finset (V × V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) (hsub : ∀ i ∈ s, E i ⊆ P)
    (hcov : ∀ p ∈ P, ∃ i ∈ s, p ∈ E i) (v : V) :
    edgeDeg P v = ∑ i ∈ s, edgeDeg (E i) v := by
  rw [sum_edgeDeg_eq_card_biUnion s E hdisj v]
  unfold edgeDeg
  congr 1
  ext p
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨hp, hv⟩
    obtain ⟨i, hi, hpi⟩ := hcov p hp
    exact ⟨i, hi, hpi, hv⟩
  · rintro ⟨i, hi, hpi, hv⟩
    exact ⟨hsub i hi hpi, hv⟩

/-- The encoding of the remaining systems. -/
def encodeR (K r : ℕ) : (Fin K × Fin K) × Fin r ≃ Fin (K * K * r) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin r))).trans finProdFinEquiv

theorem sum_range_decode {K r : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (g : Fin K × Fin K → Fin r → M)
    (hfg : ∀ x : (Fin K × Fin K) × Fin r, f (encodeR K r x) = g x.1 x.2) :
    ∑ t ∈ range (K * K * r), f t = ∑ σ : Fin K × Fin K, ∑ j : Fin r, g σ j := by
  rw [← Fin.sum_univ_eq_sum_range, ← (encodeR K r).sum_comp]
  simp only [hfg, Fintype.sum_prod_type']

theorem sum_fin_shift {M : Type*} [AddCommMonoid M] (h : ℕ → M) (L₁ r : ℕ) :
    ∑ j : Fin r, h (L₁ + j) = ∑ j ∈ Ico L₁ (L₁ + r), h j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => h (L₁ + j)) r, sum_Ico_eq_sum_range]
  simp

end CKLOT
