/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Thm133Statement

@[expose] public section

/-!
# Theorem 1.3.3: the degree of `G^rob` via a witness (gap G4e of `P4D_PLAN.md`)

Corollary 2.9.5 decomposes `H + G^rob + ⋃ J` for every `2r`-regular leftover `H`; to know that the
actual leftover of Step 8 is `2r`-regular one needs the degree of `G^rob + ⋃ J` at the side
vertices, which is obtained by applying the corollary to a witness `H*`.

* `exists_regular_side_witness`: `r` edge-disjoint Hamilton cycles of a dense graph on `A`
  (`exists_dense_side_cycles`) form a graph `H*` with edges inside `A`, contained in `G`, in which
  every vertex of `A` has exactly `2r` neighbours.
* `degree_of_exact_decomposition`: if the pairwise disjoint relations `E c` are exactly the edge
  sets of Hamilton cycles `T c` of `W` (as `cor295_output_exact` gives) and their union is
  `H ∪ R`, with `H`, `R` disjoint, then every `v ∈ W` has `2·#labels - deg_H v` neighbours in `R`.
  With `H = H*` and `R = G^rob + ⋃J` this is the degree of `G^rob + ⋃J`.
-/

namespace CKLOT

open Finset DenseHamDecomp
open scoped Classical

universe u

section Perm

variable {β : Type*}

/-- In a permutation consisting of one cycle through all of at least three elements, no element
is fixed by `σ²`. -/
theorem perm_sq_ne_of_sameCycle [Fintype β] (σ : Equiv.Perm β) (hσ : ∀ x y, σ.SameCycle x y)
    (h3 : 3 ≤ Fintype.card β) (x : β) : σ (σ x) ≠ x := by
  intro h
  have hinv : σ.symm x = σ x := by
    rw [Equiv.symm_apply_eq]; exact h.symm
  have hstep : ∀ k : ℤ, ((σ ^ k) x = x ∨ (σ ^ k) x = σ x) →
      ((σ ^ (k + 1)) x = x ∨ (σ ^ (k + 1)) x = σ x) := by
    intro k ih
    rw [show σ ^ (k + 1) = σ * σ ^ k by rw [add_comm, zpow_one_add], Equiv.Perm.mul_apply]
    rcases ih with h1 | h1 <;> rw [h1]
    · right; rfl
    · left; exact h
  have hstep' : ∀ k : ℤ, ((σ ^ k) x = x ∨ (σ ^ k) x = σ x) →
      ((σ ^ (k - 1)) x = x ∨ (σ ^ (k - 1)) x = σ x) := by
    intro k ih
    rw [show σ ^ (k - 1) = σ⁻¹ * σ ^ k by
      rw [← zpow_neg_one, ← zpow_add]; congr 1; ring, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def]
    rcases ih with h1 | h1 <;> rw [h1]
    · right; exact hinv
    · left; exact Equiv.symm_apply_apply σ x
  have hmem : ∀ i : ℤ, (σ ^ i) x = x ∨ (σ ^ i) x = σ x := by
    intro i
    induction i using Int.induction_on with
    | zero => left; simp
    | succ i ih => exact hstep _ ih
    | pred i ih => exact hstep' _ ih
  have hall : (univ : Finset β) ⊆ {x, σ x} := by
    intro y _
    obtain ⟨i, hi⟩ := hσ x y
    rcases hmem i with h1 | h1
    · rw [← hi, h1]; simp
    · rw [← hi, h1]; simp
  have := card_le_card hall
  rw [card_univ] at this
  have h2 : #({x, σ x} : Finset β) ≤ 2 := card_le_two
  omega

end Perm

/-- **Degree from an exact decomposition.** -/
theorem degree_of_exact_decomposition {ι V : Type*} [Fintype ι] [Fintype V] (W : Finset V)
    (T : ι → List V) (E : ι → V → V → Prop) (H R : V → V → Prop)
    (hT : ∀ c, (T c).Nodup ∧ (∀ v, v ∈ T c ↔ v ∈ W) ∧ 3 ≤ (T c).length)
    (hE : ∀ c u v, E c u v ↔ CycAdj (T c) u v)
    (hdisj : ∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v)
    (hunion : ∀ u v, (H u v ∨ R u v) ↔ ∃ c, E c u v) (hHR : ∀ u v, H u v → ¬ R u v)
    (v : V) (hv : v ∈ W) :
    #(univ.filter (R v)) + #(univ.filter (H v)) = 2 * Fintype.card ι := by
  have hN : ∀ c, #(univ.filter (E c v)) = 2 := by
    intro c
    have hvT : v ∈ T c := ((hT c).2.1 v).mpr hv
    rw [show univ.filter (E c v) = univ.filter (CycAdj (T c) v) by
      ext u; simp [hE]]
    exact card_filter_cycAdj (hT c).1 (hT c).2.2 hvT
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun c => univ.filter (E c v) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    exact hdisj c c' v u hne hu hu'
  have hU : univ.filter (R v) ∪ univ.filter (H v) = univ.biUnion fun c => univ.filter (E c v) := by
    ext u
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
    rw [← hunion]
    tauto
  have hdis : Disjoint (univ.filter (R v)) (univ.filter (H v)) := by
    rw [Finset.disjoint_left]
    intro u hR hH
    simp only [mem_filter, mem_univ, true_and] at hR hH
    exact hHR v u hH hR
  rw [← card_union_of_disjoint hdis, hU, card_biUnion hpd]
  simp [hN, mul_comm]

/-- **A `2r`-regular witness on one side**: `r` edge-disjoint Hamilton cycles of a dense graph on
`A`. -/
theorem exists_regular_side_witness :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (4/5 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ r : ℕ, 40 * r ≤ #A →
      ∃ H : SimpleGraph V, (∀ u v, H.Adj u v → G.Adj u v ∧ u ∈ A ∧ v ∈ A) ∧
        ∀ v ∈ A, #(univ.filter (H.Adj v)) = 2 * r := by
  obtain ⟨N, hN⟩ := exists_dense_side_cycles.{u}
  refine ⟨max N 3, ?_⟩
  intro V _ A G hA hdeg r hr
  have hA3 : 3 ≤ Fintype.card A := by
    rw [Fintype.card_coe]; exact (le_max_right _ _).trans hA
  let k : ℕ → ℕ := fun _ => 0
  let M : (s : ℕ) → Fin (k s) → V × V := fun _ j => j.elim0
  obtain ⟨σ, hσ, hdis⟩ := hN A G ((le_max_left _ _).trans hA) hdeg r hr k M
    (fun s _ => by simp [k]) (fun s _ j => j.elim0) (fun s _ => fun j => j.elim0)
    (fun s _ => fun j => j.elim0) (fun s _ i => i.elim0)
  have hreal : ∀ s u v, realArc M σ s u v ↔ σ s u = v := by
    intro s u v
    simp only [realArc]
    exact ⟨fun h => h.2, fun h => ⟨fun j => j.elim0, h⟩⟩
  have hfix : ∀ s < r, ∀ x : A, σ s x ≠ x := by
    intro s hs x hx
    exact perm_sq_ne_of_sameCycle (σ s) (hσ s hs).1 hA3 x (by rw [hx, hx])
  have hGadj : ∀ s < r, ∀ x : A, G.Adj x (σ s x) := fun s hs x => (hσ s hs).2.2 x
    (fun j => j.elim0)
  let H : SimpleGraph V :=
    { Adj := fun u v => ∃ (hu : u ∈ A) (hv : v ∈ A), ∃ s < r,
        σ s ⟨u, hu⟩ = ⟨v, hv⟩ ∨ σ s ⟨v, hv⟩ = ⟨u, hu⟩
      symm := ⟨fun u v ⟨hu, hv, s, hs, h⟩ => ⟨hv, hu, s, hs, h.symm⟩⟩
      loopless := ⟨fun u ⟨hu, _, s, hs, h⟩ => by
        rcases h with h | h <;> exact hfix s hs _ h⟩ }
  refine ⟨H, ?_, ?_⟩
  · rintro u v ⟨hu, hv, s, hs, h | h⟩
    · have := hGadj s hs ⟨u, hu⟩
      rw [h] at this
      exact ⟨this, hu, hv⟩
    · have := hGadj s hs ⟨v, hv⟩
      rw [h] at this
      exact ⟨this.symm, hu, hv⟩
  · intro v hv
    let x : A := ⟨v, hv⟩
    let Nb : ℕ → Finset V := fun s => {((σ s x : A) : V), (((σ s).symm x : A) : V)}
    have hNb2 : ∀ s < r, #(Nb s) = 2 := by
      intro s hs
      apply card_pair
      intro h
      have h' : σ s x = (σ s).symm x := Subtype.ext h
      have : σ s (σ s x) = x := by rw [h', Equiv.apply_symm_apply]
      exact perm_sq_ne_of_sameCycle (σ s) (hσ s hs).1 hA3 x this
    have hpd : ((range r : Finset ℕ) : Set ℕ).PairwiseDisjoint Nb := by
      intro s hs s' hs' hne
      simp only [coe_range, Set.mem_Iio] at hs hs'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [Nb, mem_insert, mem_singleton] at hw hw'
      have d1 := hdis s hs s' hs' hne
      rcases hw with rfl | rfl <;> rcases hw' with h2 | h2
      · have h2' := Subtype.ext h2
        exact (d1 x (σ s x) ((hreal _ _ _).mpr rfl)).1 ((hreal _ _ _).mpr h2'.symm)
      · have h2' := Subtype.ext h2
        have : σ s' (σ s x) = x := by rw [h2', Equiv.apply_symm_apply]
        exact (d1 x (σ s x) ((hreal _ _ _).mpr rfl)).2 ((hreal _ _ _).mpr this)
      · have h2' := Subtype.ext h2
        have h3 : σ s ((σ s).symm x) = x := Equiv.apply_symm_apply _ _
        have : σ s' x = (σ s).symm x := h2'.symm
        exact (d1 _ _ ((hreal _ _ _).mpr h3)).2 ((hreal _ _ _).mpr this)
      · have h2' := Subtype.ext h2
        have h3 : σ s ((σ s).symm x) = x := Equiv.apply_symm_apply _ _
        have : σ s' ((σ s).symm x) = x := by
          rw [h2', Equiv.apply_symm_apply]
        exact (d1 _ _ ((hreal _ _ _).mpr h3)).1 ((hreal _ _ _).mpr this)
    have hset : univ.filter (H.Adj v) = (range r).biUnion Nb := by
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, Nb, mem_insert,
        mem_singleton]
      constructor
      · rintro ⟨hv', hw, s, hs, h | h⟩
        · refine ⟨s, hs, Or.inl ?_⟩
          have : σ s x = ⟨w, hw⟩ := h
          rw [this]
        · refine ⟨s, hs, Or.inr ?_⟩
          have : (σ s).symm x = ⟨w, hw⟩ := by rw [Equiv.symm_apply_eq]; exact h.symm
          rw [this]
      · rintro ⟨s, hs, h | h⟩
        · refine ⟨hv, h ▸ (σ s x).2, s, hs, Or.inl ?_⟩
          apply Subtype.ext
          exact h.symm
        · refine ⟨hv, h ▸ ((σ s).symm x).2, s, hs, Or.inr ?_⟩
          apply Subtype.ext
          simp only
          rw [show (⟨w, _⟩ : A) = (σ s).symm x from Subtype.ext h, Equiv.apply_symm_apply]
    have h1 : #((range r).biUnion Nb) = 2 * r := by
      rw [card_biUnion hpd, sum_congr rfl (fun s hs => hNb2 s (mem_range.mp hs))]
      simp [mul_comm]
    rw [← h1]
    exact congrArg Finset.card (by convert hset)

end CKLOT
