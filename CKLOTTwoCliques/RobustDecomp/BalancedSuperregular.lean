/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.OrientPairs

@[expose] public section

/-!
# Balanced orientations of almost complete pairs are superregular

If the bipartite graph between two clusters `A`, `B` of size `m` misses at most `μ m` neighbours at
every vertex, and an orientation `D` halves the arcs between any two subsets up to `η m²` and the
degrees towards the other cluster up to `η m`, then `(A, B)` is an `ε'`-superregular pair of `D`
with density `1/2`, as soon as `μ ≤ ε'²/4` and `η ≤ ε'³/4`.
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

variable {V : Type*} [Fintype V]

theorem incidences_singleton_left (D : Digraph V) (x : V) (B : Finset V) :
    (incidences D {x} B : ℝ) = profileCount B (outProfile D x) := by
  have h1 : incidences D {x} B = (B.filter (D.Adj x)).card := by
    simp only [incidences,inNeighbours,filter_singleton]
    rw [card_filter]
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  have h2 : B ∩ outProfile D x = B.filter (D.Adj x) := by
    ext y
    simp [outProfile]
  unfold profileCount
  rw [h1,h2]

theorem incidences_singleton_right (D : Digraph V) (A : Finset V) (y : V) :
    (incidences D A {y} : ℝ) = profileCount A (inProfile D y) := by
  have h1 : incidences D A {y} = (A.filter (fun x => D.Adj x y)).card := by
    simp only [incidences,inNeighbours,sum_singleton]
  have h2 : A ∩ inProfile D y = A.filter (fun x => D.Adj x y) := by
    ext x
    simp [inProfile]
  unfold profileCount
  rw [h1,h2]

/-- The core estimate: on large subsets the density is within `ε'/4` of `1/2`. -/
theorem density_near_half {D : Digraph V} {G : SimpleGraph V} {A B X Y : Finset V} {m : ℕ}
    {μ η ε' : ℝ} (hm : 0 < m) (hA : #A = m) (hB : #B = m) (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε'^2/4) (hη0 : 0 ≤ η) (hη : η ≤ ε'^3/4)
    (hXA : X ⊆ A) (hYB : Y ⊆ B) (hX : ε'*m ≤ (#X:ℝ)) (hY : ε'*m ≤ (#Y:ℝ))
    (hGlow : (#Y:ℝ)*((#X:ℝ)-μ*m) ≤ (EdgeSigningWeights.incidences G X Y:ℝ))
    (hGup : (EdgeSigningWeights.incidences G X Y:ℝ) ≤ (#X:ℝ)*(#Y:ℝ))
    (hcut : |2*(incidences D X Y:ℝ)-(EdgeSigningWeights.incidences G X Y:ℝ)| < η*(m:ℝ)^2) :
    |density D X Y-1/2| ≤ ε'/4 := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  set x : ℝ := ((#X : ℕ) : ℝ) with hx
  set y : ℝ := ((#Y : ℕ) : ℝ) with hy
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hX
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hY
  -- `m ≤ x/ε'` and `m ≤ y/ε'`
  have hmx : ε'*(m:ℝ) ≤ x := hX
  have hmy : ε'*(m:ℝ) ≤ y := hY
  -- `|2 inc - x y| ≤ μ m y + η m²`
  set I : ℝ := ((incidences D X Y : ℕ) : ℝ) with hI
  set J : ℝ := ((EdgeSigningWeights.incidences G X Y : ℕ) : ℝ) with hJ
  have hdev : |2*I-x*y| ≤ μ*m*y+η*(m:ℝ)^2 := by
    rw [abs_lt] at hcut
    rw [abs_le]
    have hμmy : 0 ≤ μ*m*y := by positivity
    constructor <;> nlinarith [hcut.1,hcut.2,hGlow,hGup]
  -- `μ m y ≤ (ε'/4) x y` and `η m² ≤ (ε'/4) x y`
  have h1 : μ*m*y ≤ ε'/4*(x*y) := by
    have : μ*(ε'*m) ≤ ε'^2/4*x := mul_le_mul hμ hmx (by positivity) (by positivity)
    have h' : μ*m ≤ ε'/4*x := by
      have hε'pos : 0 < ε' := hε'
      nlinarith [this]
    nlinarith [h']
  have h2 : η*(m:ℝ)^2 ≤ ε'/4*(x*y) := by
    have hm2 : (ε'*m)*(ε'*m) ≤ x*y := mul_le_mul hmx hmy (by positivity) (by positivity)
    have : η*((ε'*m)*(ε'*m)) ≤ ε'^3/4*(x*y) := mul_le_mul hη hm2 (by positivity) (by positivity)
    have h' : ε'^2*(η*(m:ℝ)^2) ≤ ε'^2*(ε'/4*(x*y)) := by nlinarith [this]
    exact le_of_mul_le_mul_left h' (by positivity)
  have hxy : 0 < x*y := mul_pos hx0 hy0
  have hdens : density D X Y = I/(x*y) := rfl
  rw [hdens]
  have key : |2*I-x*y| ≤ ε'/2*(x*y) := by linarith
  rw [show I/(x*y)-1/2 = (2*I-x*y)/(2*(x*y)) by field_simp, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 2*(x*y)), div_le_iff₀ (by positivity)]
  linarith

/-- Degrees near half: `|2a - g| < η m` and `(1-μ) m ≤ g ≤ m` give `|a - m/2| ≤ ε' m`. -/
theorem half_degree_of_balanced {a g μ η ε' m : ℝ} (hm : 0 ≤ m) (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε'^2/4) (hη0 : 0 ≤ η) (hη : η ≤ ε'^3/4)
    (hdev : |2*a-g| < η*m) (hglo : (1-μ)*m ≤ g) (hghi : g ≤ m) :
    |a-1/2*m| ≤ ε'*m := by
  have h3 : ε'^3 ≤ ε'^2 := by nlinarith [mul_le_mul_of_nonneg_left hε'1 (sq_nonneg ε')]
  have h2 : ε'^2 ≤ ε' := by nlinarith
  have hsum : (μ+η)*m ≤ ε'*m := mul_le_mul_of_nonneg_right (by linarith) hm
  rw [abs_lt] at hdev
  rw [abs_le]
  constructor <;> nlinarith

/-- A balanced orientation of an almost complete pair is superregular with density `1/2`. -/
theorem superregular_of_balanced {D : Digraph V} {G : SimpleGraph V} {A B : Finset V} {m : ℕ}
    {μ η ε' : ℝ} (hm : 0 < m) (hA : #A = m) (hB : #B = m) (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε'^2/4) (hη0 : 0 ≤ η) (hη : η ≤ ε'^3/4)
    (hGlow : ∀ X ⊆ A, ∀ Y ⊆ B,
      (#Y:ℝ)*((#X:ℝ)-μ*m) ≤ (EdgeSigningWeights.incidences G X Y:ℝ))
    (hGup : ∀ X ⊆ A, ∀ Y ⊆ B, (EdgeSigningWeights.incidences G X Y:ℝ) ≤ (#X:ℝ)*(#Y:ℝ))
    (hcut : ∀ X ⊆ A, ∀ Y ⊆ B,
      |2*(incidences D X Y:ℝ)-(EdgeSigningWeights.incidences G X Y:ℝ)| < η*(m:ℝ)^2)
    (hdegOut : ∀ x ∈ A, (1-μ)*m ≤ (EdgeSigningWeights.incidences G B {x}:ℝ) ∧
      (EdgeSigningWeights.incidences G B {x}:ℝ) ≤ m)
    (hdegIn : ∀ y ∈ B, (1-μ)*m ≤ (EdgeSigningWeights.incidences G A {y}:ℝ) ∧
      (EdgeSigningWeights.incidences G A {y}:ℝ) ≤ m)
    (hout : ∀ x ∈ A, |2*(incidences D {x} B:ℝ)-(EdgeSigningWeights.incidences G B {x}:ℝ)| < η*m)
    (hin : ∀ y ∈ B, |2*(incidences D A {y}:ℝ)-(EdgeSigningWeights.incidences G A {y}:ℝ)| < η*m) :
    IsSuperregularPair D ε' (1/2) A B := by
  have hmR : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hAR : (#A:ℝ) = m := by exact_mod_cast hA
  have hBR : (#B:ℝ) = m := by exact_mod_cast hB
  have hAA : |density D A B-1/2| ≤ ε'/4 := density_near_half hm hA hB hε' hε'1 hμ0 hμ hη0 hη
    subset_rfl subset_rfl (by rw [hAR]; nlinarith) (by rw [hBR]; nlinarith)
    (hGlow A subset_rfl B subset_rfl) (hGup A subset_rfl B subset_rfl) (hcut A subset_rfl B subset_rfl)
  refine ⟨?_,by linarith,?_,?_⟩
  · intro X hX Y hY hXc hYc
    rw [hAR] at hXc
    rw [hBR] at hYc
    have hXY := density_near_half hm hA hB hε' hε'1 hμ0 hμ hη0 hη hX hY
      (by linarith) (by linarith) (hGlow X hX Y hY) (hGup X hX Y hY) (hcut X hX Y hY)
    rw [abs_le] at hXY hAA
    rw [abs_lt]
    constructor <;> linarith
  · intro x hx
    rw [←incidences_singleton_left,hBR]
    exact half_degree_of_balanced hmR hε'.le hε'1 hμ0 hμ hη0 hη (hout x hx) (hdegOut x hx).1
      (hdegOut x hx).2
  · intro y hy
    rw [←incidences_singleton_right,hAR]
    exact half_degree_of_balanced hmR hε'.le hε'1 hμ0 hμ hη0 hη (hin y hy) (hdegIn y hy).1
      (hdegIn y hy).2

end CKLOT
