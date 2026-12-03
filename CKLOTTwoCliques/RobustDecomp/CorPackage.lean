/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.CorSteps
public import OverfullWork.EvenRegularOrientation
public import OverfullWork.MergeReservePacking

@[expose] public section

/-!
# One side of Corollary 2.9.5

On a side `S` of the two-cliques scheme, the robust decomposition (one-sided, directed) is applied
to an `r`-regular orientation (Petersen, `exists_balanced_even_regular_orientation` of
PALOMAR-2026-11-22-000032) of the `2r`-regular leftover `H[S]`, and its cycles are relabelled by the
labels of the rows (the labelling of the robust decomposition is a bijection onto the labels).
The result: one Hamilton cycle `σ c` of `S` per label, sending the starts of the row `c` to its ends,
whose steps (arcs not starting at a fictive start) are distinct over all cycles, never reverse to
each other, are edges of `H`, of the reserve, or padding pairs, and cover all of these.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

theorem card_filter_comap_subtype {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (H : SimpleGraph V) (v : S) (hS : ∀ w, H.Adj v w → w ∈ S) :
    #((univ : Finset S).filter (fun w : S => H.Adj v w)) = #((univ : Finset V).filter (H.Adj v)) := by
  refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun x _ y _ h => Subtype.ext h)
    (fun w hw => ?_)
  · simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact hx
  · simp only [mem_filter,mem_univ,true_and] at hw
    exact ⟨⟨w,hS w hw⟩,by simp only [mem_filter,mem_univ,true_and]; exact hw,rfl⟩

set_option maxHeartbeats 1000000 in
theorem side_cycles_package {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
    {M T r : ℕ} (S : Finset V) (DS RobS : Digraph S) (rows : ι → Fin T → S × S)
    (fict : ι → V → Prop) (H : SimpleGraph V)
    (hcard : Fintype.card ι = M)
    (hRobLe : RobS ≤ DS) (hDSanti : ∀ x y, ¬ (DS.Adj x y ∧ DS.Adj y x))
    (hRobust : ∀ HD : Digraph S, (∀ v, ¬ HD.Adj v v) → (∀ x y, HD.Adj x y → ¬ RobS.Adj x y) →
      (∀ v, inDegree HD v = r ∧ outDegree HD v = r) →
      ∃ (τ : Fin M → Equiv.Perm S) (π : Fin M → ι),
        Function.Injective π ∧ (∀ c x y, (τ c).SameCycle x y) ∧
        (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
        (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
          τ c x ≠ τ c' x) ∧
        ∀ x y, (HD ⊔ RobS).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y)
    (hfict : ∀ c (x : S), fict c x → ∃ k, (rows c k).1 = x)
    (hdiff : ∀ c k, (rows c k).1 ≠ (rows c k).2)
    (hpadDS : ∀ c k, ¬ fict c (rows c k).1 →
      ¬ DS.Adj (rows c k).1 (rows c k).2 ∧ ¬ DS.Adj (rows c k).2 (rows c k).1)
    (hpadU : ∀ c k c' k', ¬ fict c (rows c k).1 → ¬ fict c' (rows c' k').1 →
      s((rows c k).1,(rows c k).2) = s((rows c' k').1,(rows c' k').2) → c = c' ∧ k = k')
    (hHside : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    (hHdeg : ∀ v ∈ S, #((univ : Finset V).filter (H.Adj v)) = 2*r)
    (hHRob : ∀ x y : S, H.Adj x y → ¬ RobS.Adj x y)
    (hHpad : ∀ c k, ¬ fict c (rows c k).1 → ¬ H.Adj (rows c k).1 (rows c k).2) :
    ∃ σ : ι → Equiv.Perm S, (∀ c x y, (σ c).SameCycle x y) ∧
      (∀ c k, σ c (rows c k).1 = (rows c k).2) ∧
      (∀ c c' (x y : S), ¬ fict c x → σ c x = y → ¬ fict c' x → σ c' x = y → c = c') ∧
      (∀ c c' (x y : S), ¬ fict c x → σ c x = y → ¬ fict c' y → σ c' y = x → False) ∧
      (∀ c (x y : S), ¬ fict c x → σ c x = y →
        H.Adj x y ∨ RobS.Adj x y ∨ ∃ k, ¬ fict c (rows c k).1 ∧ rows c k = (x,y)) ∧
      (∀ x y : S, H.Adj x y → ∃ c, (¬ fict c x ∧ σ c x = y) ∨ (¬ fict c y ∧ σ c y = x)) ∧
      (∀ x y : S, RobS.Adj x y → ∃ c, ¬ fict c x ∧ σ c x = y) := by
  -- the leftover on `S` and an `r`-regular orientation of it
  let HS : SimpleGraph S := H.comap (fun x : S => (x : V))
  have hdeg (v : S) : HS.degree v = 2*r := by
    rw [←SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
    rw [←hHdeg v v.2]
    exact card_filter_comap_subtype S H v (hHside v v.2)
  obtain ⟨DH,hO,hreg⟩ := exists_balanced_even_regular_orientation HS r hdeg
  have hDHH (x y : S) (h : DH.Adj x y) : H.Adj x y := hO.1 x y h
  have hDHloop (v : S) : ¬ DH.Adj v v := fun h => (hDHH v v h).ne rfl
  obtain ⟨τ,π,hπ,hτ1,hτ2,hτ3,hτ4⟩ := hRobust DH hDHloop
    (fun x y h => hHRob x y (hDHH x y h)) (fun v => ⟨(hreg v).2,(hreg v).1⟩)
  -- relabel the cycles by the labels of the rows
  have hbij : Function.Bijective π :=
    (Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ,by rw [Fintype.card_fin,hcard]⟩
  let e := Equiv.ofBijective π hbij
  have he (c : ι) : π (e.symm c) = c := Equiv.ofBijective_apply_symm_apply π hbij c
  let σ (c : ι) : Equiv.Perm S := τ (e.symm c)
  have hσ2 (c : ι) (k : Fin T) : σ c (rows c k).1 = (rows c k).2 := by
    have h := hτ2 (e.symm c) k
    rw [he] at h
    exact h
  have hσ3 (c c' : ι) (x : S) (hcc : c ≠ c') (hx : ∀ k, (rows c k).1 ≠ x)
      (hx' : ∀ k, (rows c' k).1 ≠ x) : σ c x ≠ σ c' x := by
    have h := hτ3 (e.symm c) (e.symm c') x (fun h => hcc (e.symm.injective h))
    rw [he,he] at h
    exact h hx hx'
  have hσ4 (x y : S) : (DH ⊔ RobS).Adj x y ↔ ∃ c, (∀ k, (rows c k).1 ≠ x) ∧ σ c x = y := by
    rw [hτ4]
    constructor
    · rintro ⟨c,hc,hcy⟩
      refine ⟨π c,?_,?_⟩
      · exact hc
      · change τ (e.symm (e c)) x = y
        rw [Equiv.symm_apply_apply]
        exact hcy
    · rintro ⟨c,hc,hcy⟩
      refine ⟨e.symm c,?_,hcy⟩
      rw [he]
      exact hc
  -- the padding pairs are not arcs of `DH ⊔ RobS`
  have h5 (c : ι) (k : Fin T) (hk : ¬ fict c (rows c k).1) :
      ¬ (DH ⊔ RobS).Adj (rows c k).1 (rows c k).2 ∧ ¬ (DH ⊔ RobS).Adj (rows c k).2 (rows c k).1 := by
    refine ⟨?_,?_⟩
    · rintro (h | h)
      · exact hHpad c k hk (hDHH _ _ h)
      · exact (hpadDS c k hk).1 (hRobLe h)
    · rintro (h | h)
      · exact hHpad c k hk (hDHH _ _ h).symm
      · exact (hpadDS c k hk).2 (hRobLe h)
  have h6 (x y : S) : ¬ ((DH ⊔ RobS).Adj x y ∧ (DH ⊔ RobS).Adj y x) := by
    rintro ⟨h | h,h' | h'⟩
    · exact hO.2.2 x y ⟨h,h'⟩
    · exact hHRob y x (hDHH x y h).symm h'
    · exact hHRob x y (hDHH y x h').symm h
    · exact hDSanti x y ⟨hRobLe h,hRobLe h'⟩
  obtain ⟨hD1,hD2⟩ := steps_disjoint σ rows (fun c x => fict c x) (DH ⊔ RobS) hσ2 hσ3 hσ4 h5 h6
    hpadU hdiff
  have hnotstart (c : ι) (x : S) (hx : ∀ k, (rows c k).1 ≠ x) : ¬ fict c x := fun h => by
    obtain ⟨k,hk⟩ := hfict c x h
    exact hx k hk
  refine ⟨σ,fun c => hτ1 (e.symm c),hσ2,hD1,hD2,?_,?_,?_⟩
  · intro c x y hx hy
    rcases step_classify σ rows (fun c x => fict c x) (DH ⊔ RobS) hσ2 hσ4 hx hy with
      ⟨-,h | h⟩ | ⟨k,hk1,hk2,hkf⟩
    · exact Or.inl (hDHH x y h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k,hkf,Prod.ext hk1 hk2⟩)
  · intro x y hxy
    rcases hO.2.1 x y hxy with h | h
    · obtain ⟨c,hc,hcy⟩ := (hσ4 x y).mp (Or.inl h)
      exact ⟨c,Or.inl ⟨hnotstart c x hc,hcy⟩⟩
    · obtain ⟨c,hc,hcy⟩ := (hσ4 y x).mp (Or.inl h)
      exact ⟨c,Or.inr ⟨hnotstart c y hc,hcy⟩⟩
  · intro x y hxy
    obtain ⟨c,hc,hcy⟩ := (hσ4 x y).mp (Or.inr hxy)
    exact ⟨c,hnotstart c x hc,hcy⟩

end CKLOT
