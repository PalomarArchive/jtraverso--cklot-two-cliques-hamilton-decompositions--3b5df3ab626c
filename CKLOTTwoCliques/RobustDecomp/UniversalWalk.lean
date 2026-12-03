/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import OverfullWork.KuhnOsthusUniversalChordCounts
public import OverfullWork.RobustHamiltonDecomposition
public import CKLOTTwoCliques.TwoCliques.CyclicList

@[expose] public section

/-!
# An explicit universal walk for a complete reduced digraph

When every pair of clusters is superregular, the universal walk of Kühn–Osthus can be written down:
two winding permutations `W 0 = rot²` and `W 1 = rot` of the `n = 2h` clusters, and a closed walk
through all `2n` states `(a, x)` stepping from `x` to `W a x`: the even clusters with steps `+2`,
one step `+1`, the odd clusters with steps `+2`, then all remaining steps `+1`.
-/

namespace CKLOT

open Finset

/-- The cluster visited at time `i` of the walk on `n = 2h` clusters. -/
def walkCluster (h : ℕ) (i : ℕ) : ℕ :=
  if i < h then 2*i
  else if i = h then 0
  else if i ≤ 2*h then 2*(i-h-1)+1
  else i-2*h

/-- The winding used at time `i` (`0` for a step `+2`, `1` for a step `+1`). -/
def walkWinding (h : ℕ) (i : ℕ) : ℕ :=
  if i < h then 0
  else if i = h then 1
  else if i ≤ 2*h then 0
  else 1

theorem walkCluster_lt {h : ℕ} (hh : 0 < h) {i : ℕ} (hi : i < 4*h) : walkCluster h i < 2*h := by
  unfold walkCluster
  split_ifs <;> omega

theorem walkWinding_lt (h i : ℕ) : walkWinding h i < 2 := by
  unfold walkWinding
  split_ifs <;> omega

theorem wc_lo {h i : ℕ} (hi : i < h) : walkCluster h i = 2*i := by simp [walkCluster,hi]
theorem wc_mid {h : ℕ} : walkCluster h h = 0 := by simp [walkCluster]
theorem wc_odd {h i : ℕ} (h1 : h < i) (h2 : i ≤ 2*h) : walkCluster h i = 2*(i-h-1)+1 := by
  unfold walkCluster
  rw [if_neg (by omega),if_neg (by omega),if_pos h2]
theorem wc_hi {h i : ℕ} (h1 : 2*h < i) : walkCluster h i = i-2*h := by
  unfold walkCluster
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
theorem ww_lo {h i : ℕ} (hi : i < h) : walkWinding h i = 0 := by simp [walkWinding,hi]
theorem ww_mid {h : ℕ} : walkWinding h h = 1 := by simp [walkWinding]
theorem ww_odd {h i : ℕ} (h1 : h < i) (h2 : i ≤ 2*h) : walkWinding h i = 0 := by
  unfold walkWinding
  rw [if_neg (by omega),if_neg (by omega),if_pos h2]
theorem ww_hi {h i : ℕ} (h1 : 2*h < i) : walkWinding h i = 1 := by
  unfold walkWinding
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

/-- The step property: the next cluster is the current one plus `2` (winding `0`) or `1`
(winding `1`), reduced once modulo `2h`, also across the end of the walk. -/
theorem walk_step {h : ℕ} (hh : 0 < h) {i : ℕ} (hi : i < 4*h) :
    let x := walkCluster h i + (if walkWinding h i = 0 then 2 else 1)
    walkCluster h (if i+1 < 4*h then i+1 else 0) = if x < 2*h then x else x - 2*h := by
  intro x
  simp only [x]
  rcases (show i+1 < h ∨ i+1 = h ∨ i = h ∨ (h < i ∧ i < 2*h) ∨ i = 2*h ∨
      (2*h < i ∧ i+1 < 4*h) ∨ i+1 = 4*h by omega) with c | c | c | c | c | c | c
  · rw [if_pos (show i+1 < 4*h by omega),wc_lo (show i+1 < h by omega),wc_lo (show i < h by omega),
      ww_lo (show i < h by omega),if_pos (show (0:ℕ) = 0 from rfl),
      if_pos (show 2*i+2 < 2*h by omega)]
    omega
  · rw [if_pos (show i+1 < 4*h by omega),c,wc_mid,wc_lo (show i < h by omega),
      ww_lo (show i < h by omega),if_pos (show (0:ℕ) = 0 from rfl),
      if_neg (show ¬ (2*i+2 < 2*h) by omega)]
    omega
  · rw [c,if_pos (show h+1 < 4*h by omega),wc_odd (show h < h+1 by omega) (show h+1 ≤ 2*h by omega),
      wc_mid,ww_mid,if_neg (show ¬ ((1:ℕ) = 0) by omega),if_pos (show 0+1 < 2*h by omega)]
    omega
  · rw [if_pos (show i+1 < 4*h by omega),wc_odd (show h < i+1 by omega) (show i+1 ≤ 2*h by omega),
      wc_odd (show h < i by omega) (show i ≤ 2*h by omega),
      ww_odd (show h < i by omega) (show i ≤ 2*h by omega),if_pos (show (0:ℕ) = 0 from rfl),
      if_pos (show 2*(i-h-1)+1+2 < 2*h by omega)]
    omega
  · rw [c,if_pos (show 2*h+1 < 4*h by omega),wc_hi (show 2*h < 2*h+1 by omega),
      wc_odd (show h < 2*h by omega) le_rfl,ww_odd (show h < 2*h by omega) le_rfl,
      if_pos (show (0:ℕ) = 0 from rfl),if_neg (show ¬ (2*(2*h-h-1)+1+2 < 2*h) by omega)]
    omega
  · rw [if_pos (show i+1 < 4*h by omega),wc_hi (show 2*h < i+1 by omega),
      wc_hi (show 2*h < i by omega),ww_hi (show 2*h < i by omega),
      if_neg (show ¬ ((1:ℕ) = 0) by omega),if_pos (show i-2*h+1 < 2*h by omega)]
    omega
  · rw [if_neg (show ¬ (i+1 < 4*h) by omega),wc_lo hh,wc_hi (show 2*h < i by omega),
      ww_hi (show 2*h < i by omega),if_neg (show ¬ ((1:ℕ) = 0) by omega),
      if_neg (show ¬ (i-2*h+1 < 2*h) by omega)]
    omega

/-- The walk visits every state exactly once. -/
theorem walk_injective {h : ℕ} {i j : ℕ} (hi : i < 4*h) (hj : j < 4*h)
    (hc : walkCluster h i = walkCluster h j) (hw : walkWinding h i = walkWinding h j) : i = j := by
  unfold walkCluster at hc
  unfold walkWinding at hw
  split_ifs at hc hw <;> omega

theorem finRotate_val {n : ℕ} (hn : 0 < n) (x : Fin n) :
    (finRotate n x).val = if x.val+1 < n then x.val+1 else 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases hx : x = Fin.last m
  · subst hx
    rw [finRotate_last]
    simp
  · rw [coe_finRotate_of_ne_last hx,if_pos (by have := Fin.val_lt_last hx; omega)]

/-- The two winding permutations: `+2` and `+1`. -/
def walkW (h : ℕ) (a : Fin 2) : Equiv.Perm (Fin (2*h)) :=
  if a.val = 0 then finRotate (2*h) * finRotate (2*h) else finRotate (2*h)

theorem walkW_val {h : ℕ} (hh : 0 < h) (a : Fin 2) (x : Fin (2*h)) :
    (walkW h a x).val =
      if x.val + (if a.val = 0 then 2 else 1) < 2*h then x.val + (if a.val = 0 then 2 else 1)
      else x.val + (if a.val = 0 then 2 else 1) - 2*h := by
  have hn : 0 < 2*h := by omega
  have hx := x.isLt
  unfold walkW
  by_cases ha : a.val = 0
  · rw [if_pos ha,if_pos ha,Equiv.Perm.mul_apply,finRotate_val hn,finRotate_val hn]
    split_ifs <;> simp_all <;> omega
  · rw [if_neg ha,if_neg ha,finRotate_val hn]
    split_ifs <;> omega

/-- The closed walk through all states, as a bijection. -/
def walkOrderFun (h : ℕ) (hh : 0 < h) (i : Fin (2*(2*h))) : Fin 2 × Fin (2*h) :=
  (⟨walkWinding h i,walkWinding_lt h i⟩,⟨walkCluster h i,walkCluster_lt hh (by omega)⟩)

theorem walkOrderFun_injective {h : ℕ} (hh : 0 < h) : Function.Injective (walkOrderFun h hh) := by
  intro i j hij
  simp only [walkOrderFun,Prod.mk.injEq,Fin.mk.injEq] at hij
  exact Fin.ext (walk_injective (by omega) (by omega) hij.2 hij.1)

noncomputable def walkOrder (h : ℕ) (hh : 0 < h) : Fin (2*(2*h)) ≃ Fin 2 × Fin (2*h) :=
  Equiv.ofBijective (walkOrderFun h hh) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨walkOrderFun_injective hh,by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]⟩)

/-- The step property of the walk. -/
theorem walkOrder_step {h : ℕ} (hh : 0 < h) (i : Fin (2*(2*h))) :
    (walkOrder h hh (finRotate (2*(2*h)) i)).2 =
      walkW h (walkOrder h hh i).1 (walkOrder h hh i).2 := by
  apply Fin.ext
  have hi := i.isLt
  have hstep := walk_step hh (i := i.val) (by omega)
  simp only at hstep
  simp only [walkOrder,Equiv.ofBijective_apply,walkOrderFun]
  rw [walkW_val hh,finRotate_val (by omega)]
  simp only
  rw [show (if i.val+1 < 2*(2*h) then i.val+1 else 0) = (if i.val+1 < 4*h then i.val+1 else 0) by
    split_ifs <;> omega]
  exact hstep

/-- The routes: every cluster `i` is joined to its successor directly. -/
def walkRoutes (h : ℕ) (i : Fin (2*h)) : List (Fin (2*h)) := [finRotate (2*h) i]

theorem walkRoutes_last (h : ℕ) (i : Fin (2*h)) :
    (i :: walkRoutes h i).getLast? = some (finRotate (2*h) i) := by
  simp [walkRoutes]

open OverfullWork.DirectedRobustExpansion in
/-- With direct routes, the elementary chord from `x` goes to `rot (rot x)`, once. -/
theorem walk_chord_multiplicity (h : ℕ) (x y : Fin (2*h)) :
    elementaryChordMultiplicity (finRotate (2*h)) (walkRoutes h) x y =
      if finRotate (2*h) (finRotate (2*h) x) = y then 1 else 0 := by
  classical
  unfold elementaryChordMultiplicity
  let pt : (Σ j, Fin (walkRoutes h j).length) := ⟨finRotate (2*h) x,⟨0,by simp [walkRoutes]⟩⟩
  have hmem (p : Σ j, Fin (walkRoutes h j).length) :
      ((finRotate (2*h)).symm ((p.1 :: walkRoutes h p.1)[p.2.val]'(Nat.lt_succ_of_lt p.2.isLt)) = x ∧
        (walkRoutes h p.1)[p.2.val] = y) ↔ (p = pt ∧ finRotate (2*h) (finRotate (2*h) x) = y) := by
    obtain ⟨j,⟨k,hk⟩⟩ := p
    have hk0 : k = 0 := by simp [walkRoutes] at hk; omega
    subst hk0
    simp only [walkRoutes,List.getElem_cons_zero,pt]
    constructor
    · rintro ⟨h1,h2⟩
      have hj : j = finRotate (2*h) x := by rw [←h1,Equiv.apply_symm_apply]
      subst hj
      exact ⟨rfl,h2⟩
    · rintro ⟨h1,h2⟩
      have hj : j = finRotate (2*h) x := congrArg Sigma.fst h1
      subst hj
      exact ⟨Equiv.symm_apply_apply _ _,h2⟩
  simp only [hmem]
  by_cases hy : finRotate (2*h) (finRotate (2*h) x) = y
  · simp only [hy,and_true,if_true]
    rw [filter_eq' univ pt]
    simp
  · simp only [hy,and_false,if_false]
    simp

theorem card_ite_union_fin2 (A B : Prop) [Decidable A] [Decidable B] :
    ((if A then ({0} : Finset (Fin 2)) else ∅) ∪ (if B then {1} else ∅)).card =
      (if A then 1 else 0) + (if B then 1 else 0) := by
  split_ifs <;> decide

open OverfullWork.DirectedRobustExpansion in
/-- The winding multiplicity identity of the universal walk (with `ell = 2`). -/
theorem walk_multiplicity {h : ℕ} (hh : 0 < h) (x y : Fin (2*h)) :
    ((univ : Finset (Fin 2)).filter (fun j => walkW h j x = y)).card =
      elementaryChordMultiplicity (finRotate (2*h)) (walkRoutes h) x y +
        if finRotate (2*h) x = y then
          2 - (∑ z, elementaryChordMultiplicity (finRotate (2*h)) (walkRoutes h) x z) else 0 := by
  classical
  have hsum : (∑ z, elementaryChordMultiplicity (finRotate (2*h)) (walkRoutes h) x z) = 1 := by
    simp only [walk_chord_multiplicity]
    rw [sum_ite_eq]
    simp
  rw [hsum,walk_chord_multiplicity]
  have hW0 : walkW h 0 x = finRotate (2*h) (finRotate (2*h) x) := by
    simp [walkW,Equiv.Perm.mul_apply]
  have hW1 : walkW h 1 x = finRotate (2*h) x := by
    simp [walkW]
  -- rot (rot x) ≠ rot x when there are at least two clusters
  have hne : finRotate (2*h) (finRotate (2*h) x) ≠ finRotate (2*h) x := by
    intro he
    have := (finRotate (2*h)).injective he
    have hv := congrArg Fin.val this
    rw [finRotate_val (by omega)] at hv
    split_ifs at hv with hlt <;> omega
  have hfilter : (univ : Finset (Fin 2)).filter (fun j => walkW h j x = y) =
      ((if finRotate (2*h) (finRotate (2*h) x) = y then {0} else ∅) ∪
        (if finRotate (2*h) x = y then {1} else ∅)) := by
    ext j
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    fin_cases j
    · simp only [mem_filter,mem_univ,true_and]
      change walkW h 0 x = y ↔ (0 : Fin 2) ∈ _
      rw [hW0]
      by_cases h1 : finRotate (2*h) (finRotate (2*h) x) = y <;>
        by_cases h2 : finRotate (2*h) x = y
      · rw [if_pos h1,if_pos h2]; exact iff_of_true h1 (mem_union_left _ (mem_singleton_self _))
      · rw [if_pos h1,if_neg h2]; exact iff_of_true h1 (mem_union_left _ (mem_singleton_self _))
      · rw [if_neg h1,if_pos h2]; exact iff_of_false h1 (by rw [empty_union,mem_singleton]; exact h01)
      · rw [if_neg h1,if_neg h2]; exact iff_of_false h1 (by simp)
    · simp only [mem_filter,mem_univ,true_and]
      change walkW h 1 x = y ↔ (1 : Fin 2) ∈ _
      rw [hW1]
      by_cases h1 : finRotate (2*h) (finRotate (2*h) x) = y <;>
        by_cases h2 : finRotate (2*h) x = y
      · rw [if_pos h1,if_pos h2]; exact iff_of_true h2 (mem_union_right _ (mem_singleton_self _))
      · rw [if_pos h1,if_neg h2]
        exact iff_of_false h2 (by rw [union_empty,mem_singleton]; exact h01.symm)
      · rw [if_neg h1,if_pos h2]; exact iff_of_true h2 (mem_union_right _ (mem_singleton_self _))
      · rw [if_neg h1,if_neg h2]; exact iff_of_false h2 (by simp)
  rw [hfilter,card_ite_union_fin2]

/-- The states of the walk, as a sigma type. -/
noncomputable def walkState (h : ℕ) (hh : 0 < h) (i : Fin (2*(2*h))) : Σ _ : Fin 2, Fin (2*h) :=
  ⟨(walkOrder h hh i).1,(walkOrder h hh i).2⟩

open OverfullWork.DirectedRobustExpansion in
/-- The state digraph of the universal walk has a spanning cycle. -/
theorem walk_hasSpanningCycle {h : ℕ} (hh : 0 < h) :
    HasSpanningCycle (fun e f : (Σ _ : Fin 2, Fin (2*h)) => walkW h e.1 e.2 = f.2) := by
  classical
  let f := walkState h hh
  have hinj : Function.Injective f := by
    intro i j hij
    apply (walkOrder h hh).injective
    simp only [f,walkState,Sigma.mk.injEq] at hij
    obtain ⟨h1,h2⟩ := hij
    exact Prod.ext h1 (eq_of_heq h2)
  have hcyc : CycChain (fun e f : (Σ _ : Fin 2, Fin (2*h)) => walkW h e.1 e.2 = f.2)
      (List.ofFn f) := cycChain_ofFn (fun j => (walkOrder_step hh j).symm)
  have hpos : 0 < 2*(2*h) := by omega
  refine ⟨List.ofFn f,f ⟨0,hpos⟩,?_,?_,?_,?_⟩
  · exact List.nodup_ofFn.mpr hinj
  · intro v
    obtain ⟨a,x⟩ := v
    obtain ⟨i,hi⟩ := (walkOrder h hh).surjective (a,x)
    refine List.mem_ofFn.mpr ⟨i,?_⟩
    simp only [f,walkState,hi]
  · rw [List.head?_eq_getElem?,List.getElem?_ofFn]
    simp [hpos]
  · have hhead : (List.ofFn f).head? = some (f ⟨0,hpos⟩) := by
      rw [List.head?_eq_getElem?,List.getElem?_ofFn]
      simp [hpos]
    have ht : (List.ofFn f).take 1 = [f ⟨0,hpos⟩] := by
      rw [List.take_one,hhead]
      rfl
    have h' := hcyc
    unfold CycChain at h'
    rw [ht] at h'
    exact h'

end CKLOT
