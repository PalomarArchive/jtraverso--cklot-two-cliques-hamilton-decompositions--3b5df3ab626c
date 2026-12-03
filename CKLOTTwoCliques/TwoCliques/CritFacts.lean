/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritSlices
public import CKLOTTwoCliques.TwoCliques.CritSliceCls

/-!
# Arithmetic of the slices in the critical case (CKLOT, proof of Lemma 2.7.4)

Natural-number forms of the facts of Lemma 3.3.1 used per slice (with `k = K²` slices):

* `mul_sliceSize_le`, `lt_mul_sliceSize`, `two_mul_le_sliceSize`, `even_sliceSize`: a slice of
  `e` pairs has about `e / k` pairs;
* `mul_degTarget_lt`, `lt_mul_degTarget`: the tracked degrees are `d / k` up to rounding;
* `nbr_approx`: the degree approximation of Lemma 2.5.2 in natural numbers;
* `le_mul_of_sum`: a lower bound for one summand from upper bounds for all summands;
* `diff_le_of_approx`: `|a - b| ≤ z + c` from the approximations of `a` and `b`.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

section Sizes

variable {I : Type*} [Fintype I]

theorem mul_sliceSize_le (e : ℕ) (c : I) :
    Fintype.card I * sliceSize e c ≤ e + 2 * Fintype.card I := by
  have h1 := Nat.mul_div_le e (2 * Fintype.card I)
  unfold sliceSize
  split_ifs <;> nlinarith

theorem lt_mul_sliceSize (hI : 0 < Fintype.card I) (e : ℕ) (c : I) :
    e < Fintype.card I * sliceSize e c + 2 * Fintype.card I := by
  have h1 := Nat.lt_mul_div_succ e (by omega : 0 < 2 * Fintype.card I)
  unfold sliceSize
  split_ifs <;> nlinarith

theorem two_mul_le_sliceSize (hI : 0 < Fintype.card I) {e L : ℕ}
    (h : 2 * Fintype.card I * L ≤ e) (c : I) : 2 * L ≤ sliceSize e c := by
  have : L ≤ e / (2 * Fintype.card I) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  unfold sliceSize
  split_ifs <;> omega

theorem even_sliceSize (e : ℕ) (c : I) : Even (sliceSize e c) := by
  unfold sliceSize
  split_ifs
  · exact ⟨e / (2 * Fintype.card I) + 1, by ring⟩
  · exact ⟨e / (2 * Fintype.card I), by ring⟩

theorem mul_degTarget_lt (hI : 0 < Fintype.card I) (d : ℕ) (c : I) :
    Fintype.card I * degTarget d c < d + Fintype.card I := by
  have h1 := Nat.div_add_mod d (Fintype.card I)
  unfold degTarget
  split_ifs with h
  · have : 0 < d % Fintype.card I := lt_of_le_of_lt (Nat.zero_le _) h
    nlinarith
  · simp only [add_zero]
    exact lt_of_le_of_lt (Nat.mul_div_le d _) (by omega)

theorem lt_mul_degTarget (hI : 0 < Fintype.card I) (d : ℕ) (c : I) :
    d < Fintype.card I * degTarget d c + Fintype.card I := by
  have h1 := Nat.div_add_mod d (Fintype.card I)
  have h2 := Nat.mod_lt d hI
  unfold degTarget
  split_ifs <;> nlinarith

end Sizes

/-- The degree approximation of Lemma 2.5.2 (`|a - b/K²| ≤ x/K²`, `x ≤ K² ζ₀`) for the
neighbours in `Y₀ ∪ Y`, where only `Y` is approximated. -/
theorem nbr_approx (Gs H : SimpleGraph V) [DecidableRel Gs.Adj] [DecidableRel H.Adj]
    {Y₀ Y : Finset V} (hY : Disjoint Y₀ Y) (v : V) {K ζ₀ : ℕ} (hK : 0 < K) {x : ℝ}
    (happ : |(neighboursIn H Y v : ℝ) - neighboursIn Gs Y v / (K : ℝ) ^ 2| ≤ x / (K : ℝ) ^ 2)
    (hx : x ≤ K ^ 2 * ζ₀) :
    K ^ 2 * neighboursIn H (Y₀ ∪ Y) v ≤ neighboursIn Gs (Y₀ ∪ Y) v + K ^ 2 * (#Y₀ + ζ₀) ∧
      neighboursIn Gs (Y₀ ∪ Y) v ≤ K ^ 2 * (neighboursIn H (Y₀ ∪ Y) v + #Y₀ + ζ₀) := by
  rw [neighboursIn_union_of_disjoint _ hY, neighboursIn_union_of_disjoint _ hY]
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have h1 := (abs_le.mp happ).1
  have h2 := (abs_le.mp happ).2
  have h2' : (neighboursIn H Y v : ℝ) ≤ (neighboursIn Gs Y v + x) / (K : ℝ) ^ 2 := by
    rw [add_div]; linarith
  have h1' : (neighboursIn Gs Y v - x) / (K : ℝ) ^ 2 ≤ (neighboursIn H Y v : ℝ) := by
    rw [sub_div]; linarith
  have h2'' := (le_div_iff₀ hK2).mp h2'
  have h1'' := (div_le_iff₀ hK2).mp h1'
  have hx' : x ≤ (K : ℝ) ^ 2 * ζ₀ := by exact_mod_cast hx
  have a1 : ((K ^ 2 * neighboursIn H Y v : ℕ) : ℝ) ≤
      ((neighboursIn Gs Y v + K ^ 2 * ζ₀ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have a2 : ((neighboursIn Gs Y v : ℕ) : ℝ) ≤
      ((K ^ 2 * neighboursIn H Y v + K ^ 2 * ζ₀ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have b1 : K ^ 2 * neighboursIn H Y v ≤ neighboursIn Gs Y v + K ^ 2 * ζ₀ := by exact_mod_cast a1
  have b2 : neighboursIn Gs Y v ≤ K ^ 2 * neighboursIn H Y v + K ^ 2 * ζ₀ := by exact_mod_cast a2
  have c1 := DenseHamDecomp.neighboursIn_le_card H Y₀ v
  have c2 := DenseHamDecomp.neighboursIn_le_card Gs Y₀ v
  have hK1 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK
  constructor
  · nlinarith
  · nlinarith

/-- A lower bound for one summand from upper bounds for all `k` summands. -/
theorem le_mul_of_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) {D k ζ : ℕ}
    (hk : Fintype.card ι = k) (hsum : ∑ i, f i = D) (hf : ∀ i, k * f i ≤ D + k * ζ) (i : ι) :
    D ≤ k * (f i + k * ζ) := by
  have h1 : k * D = k * f i + ∑ j ∈ univ.erase i, k * f j := by
    rw [← hsum, mul_sum]
    exact (add_sum_erase _ (fun j => k * f j) (mem_univ i)).symm
  have h2 : ∑ j ∈ univ.erase i, k * f j ≤ (k - 1) * (D + k * ζ) := by
    refine (sum_le_card_nsmul _ _ (D + k * ζ) fun j _ => hf j).trans ?_
    rw [card_erase_of_mem (mem_univ i), card_univ, hk, smul_eq_mul]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by
    have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    omega⟩
  simp only [Nat.add_sub_cancel] at h2
  nlinarith

/-- `|a - b| ≤ z + c` (as truncated differences) when `a ≈ d/k` (rounding) and either
`b ≈ d/k` up to `z` or `d ≤ c` and `b ≤ d`. -/
theorem diff_le_of_approx {k a b d z c : ℕ} (hk : 0 < k) (ha : k * a < d + k)
    (ha' : d < k * a + k)
    (hb : (k * b ≤ d + k * z ∧ d ≤ k * (b + z)) ∨ (d ≤ c ∧ b ≤ d)) :
    (a - b) + (b - a) ≤ z + c := by
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 : a ≤ b + z := le_of_mul_lt_mul_succ (k := k) (by nlinarith)
    have e2 : b ≤ a + z := le_of_mul_lt_mul_succ (k := k) (by nlinarith)
    omega
  · have e1 : a ≤ c := le_of_mul_lt_mul_succ (k := k) (by nlinarith)
    omega

end Crit

end CKLOT
