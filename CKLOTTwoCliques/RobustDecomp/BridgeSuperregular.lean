/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.CorSide
public import CKLOTTwoCliques.RobustDecomp.PairDensity

@[expose] public section

/-!
# Superregularity survives the deletion of the padding arcs

The oriented side `DA` of `corollary_2_9_5` is the orientation of `G[A]` minus the padding edges,
which removes at most `Δ` arcs at every vertex in each direction (`IsSparseDeletion`). This file
shows that the regularity hypotheses of `RobustSideHyp` survive such a deletion with slightly worse
constants:

* `UniformProfileCell.of_sub`: uniform profiles of cells (generic profiles);
* `IsUniform.of_deletion`, `IsSuperregularPair.of_deletion`,
  `IsLowerSuperregularPair.of_deletion`: (lower) superregular pairs;
* `RobustSideHyp.of_deletion`: the whole side hypothesis, for `D'` with constants `(d, ξ, ε₀)`
  from `D` with constants `(dp, ξ₁, ε₁)`;
* `lower_and_uniform_of_superregular_half`: the pair hypotheses (`reg`, `uni`) for the orientation
  produced by `exists_superregular_cluster_orientation` (density `1/2`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical

section

variable {α : Type*} [Fintype α]

/-- `D'` arises from `D` by deleting at most `Δ` arcs at every vertex, in each direction. -/
structure IsSparseDeletion (D D' : Digraph α) (Δ : ℕ) : Prop where
  le : ∀ u v, D'.Adj u v → D.Adj u v
  inDel : ∀ v, #(univ.filter fun u => D.Adj u v ∧ ¬ D'.Adj u v) ≤ Δ
  outDel : ∀ u, #(univ.filter fun v => D.Adj u v ∧ ¬ D'.Adj u v) ≤ Δ

theorem profileCount_mono' {X Q Q' : Finset α} (h : Q' ⊆ Q) :
    profileCount X Q' ≤ profileCount X Q := by
  unfold profileCount
  exact_mod_cast card_le_card fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, h (mem_inter.mp hx).2⟩

theorem profileCount_le_add {X Q Q' : Finset α} {Δ : ℕ} (h : #(Q \ Q') ≤ Δ) :
    profileCount X Q ≤ profileCount X Q' + Δ := by
  unfold profileCount
  have hsub : X ∩ Q ⊆ (X ∩ Q') ∪ (Q \ Q') := by
    intro x hx
    rw [mem_inter] at hx
    by_cases hq : x ∈ Q'
    · exact mem_union_left _ (mem_inter.mpr ⟨hx.1, hq⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx.2, hq⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  exact_mod_cast this.trans (Nat.add_le_add_left h _)

/-- **Uniform profiles survive small profile losses.** -/
theorem UniformProfileCell.of_sub {J : Type*} {prof prof' : J → Finset α} {P A : Finset α}
    {ℓ : ℕ} {ε ε' : ℝ} {Δ : ℕ} (hU : UniformProfileCell prof P A ℓ ε)
    (hsub : ∀ j, prof' j ⊆ prof j) (hΔ : ∀ j, #(prof j \ prof' j) ≤ Δ) (hℓ : 0 < ℓ)
    (hε : 0 ≤ ε) (hεε : ε ≤ ε') (hcond : (Δ:ℝ)*(ε+ℓ) ≤ (ε'-ε)*ε'*#P) :
    UniformProfileCell prof' P A ℓ ε' := by
  intro j hj
  have h1 : profileCount P (prof' j) ≤ profileCount P (prof j) := profileCount_mono' (hsub j)
  have h2 : profileCount P (prof j) ≤ profileCount P (prof' j) + Δ := profileCount_le_add (hΔ j)
  have h3 : profileCount A (prof' j) ≤ profileCount A (prof j) := profileCount_mono' (hsub j)
  have h4 : profileCount A (prof j) ≤ profileCount A (prof' j) + Δ := profileCount_le_add (hΔ j)
  have hP0 : (0:ℝ) ≤ #P := Nat.cast_nonneg _
  have hthr : ε*(#P:ℝ) ≤ profileCount P (prof j) :=
    (mul_le_mul_of_nonneg_right hεε hP0).trans (hj.trans h1)
  have hU' := abs_le.mp (hU j hthr)
  have hL : (1:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hL0 : (0:ℝ) < ℓ := by linarith
  set L : ℝ := (ℓ:ℝ) with hLdef
  set cP := profileCount P (prof j)
  set cP' := profileCount P (prof' j)
  set cA := profileCount A (prof j)
  set cA' := profileCount A (prof' j)
  have hD0 : (0:ℝ) ≤ Δ := Nat.cast_nonneg _
  set u : ℝ := (Δ:ℝ)/L with hudef
  have hu : u ≤ Δ := div_le_self hD0 hL
  have hy : cP/L ≤ cP'/L + u := by
    rw [hudef, ← add_div]
    exact div_le_div_of_nonneg_right h2 hL0.le
  have hx : cP'/L ≤ cP/L := div_le_div_of_nonneg_right h1 hL0.le
  have hεy : ε*(cP/L) ≤ ε*(cP'/L) + ε*u := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hy hε
  have hk : ε*u + Δ ≤ (ε'-ε)*(cP'/L) := by
    have e1 : ε*u + Δ = Δ*(ε+L)/L := by
      rw [hudef]
      field_simp
    have e2 : (ε'-ε)*(cP'/L) = (ε'-ε)*cP'/L := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hL0.le
    calc (Δ:ℝ)*(ε+L) ≤ (ε'-ε)*ε'*#P := hcond
      _ = (ε'-ε)*(ε'*#P) := by ring
      _ ≤ (ε'-ε)*cP' := mul_le_mul_of_nonneg_left hj (by linarith)
  rw [abs_le]
  constructor <;> linarith [hU'.1, hU'.2]

theorem inNeighbours_le_add {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    (S : Finset α) (v : α) : inNeighbours D S v ≤ inNeighbours D' S v + Δ := by
  unfold inNeighbours
  have hsub : S.filter (fun u => D.Adj u v) ⊆ S.filter (fun u => D'.Adj u v) ∪
      univ.filter (fun u => D.Adj u v ∧ ¬ D'.Adj u v) := by
    intro u hu
    rw [mem_filter] at hu
    by_cases h : D'.Adj u v
    · exact mem_union_left _ (mem_filter.mpr ⟨hu.1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hu.2, h⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (hD.inDel v) _))

theorem inNeighbours_mono {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    (S : Finset α) (v : α) : inNeighbours D' S v ≤ inNeighbours D S v := by
  unfold inNeighbours
  exact card_le_card fun u hu => by
    rw [mem_filter] at hu ⊢
    exact ⟨hu.1, hD.le _ _ hu.2⟩

theorem density_le_of_deletion {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    (X Y : Finset α) : density D' X Y ≤ density D X Y := by
  unfold density
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold incidences
  exact_mod_cast sum_le_sum fun y _ => inNeighbours_mono hD X y

theorem density_le_add_of_deletion {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    {X Y : Finset α} (hX : 0 < #X) (hY : 0 < #Y) :
    density D X Y ≤ density D' X Y + Δ/#X := by
  unfold density
  have hX' : (0:ℝ) < #X := by exact_mod_cast hX
  have hY' : (0:ℝ) < #Y := by exact_mod_cast hY
  have hinc : (incidences D X Y:ℝ) ≤ incidences D' X Y + Δ*#Y := by
    unfold incidences
    have h : ∑ y ∈ Y, inNeighbours D X y ≤ ∑ y ∈ Y, (inNeighbours D' X y + Δ) :=
      sum_le_sum fun y _ => inNeighbours_le_add hD X y
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    have h' : ((∑ y ∈ Y, inNeighbours D X y : ℕ):ℝ) ≤
        ((∑ y ∈ Y, inNeighbours D' X y + #Y*Δ : ℕ):ℝ) := by exact_mod_cast h
    push_cast at h' ⊢
    linarith
  calc (incidences D X Y:ℝ)/((#X:ℝ)*#Y) ≤ (incidences D' X Y + Δ*#Y)/((#X:ℝ)*#Y) :=
        div_le_div_of_nonneg_right hinc (by positivity)
    _ = (incidences D' X Y:ℝ)/((#X:ℝ)*#Y) + Δ/#X := by
        field_simp

/-- **Uniformity survives a sparse deletion.** -/
theorem IsUniform.of_deletion {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    {ε ε' : ℝ} {A B : Finset α} (hU : IsUniform D ε A B) (hA : 0 < #A) (hB : 0 < #B)
    (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hcond : 2*(Δ:ℝ) ≤ (ε'-ε)*ε'*#A) :
    IsUniform D' ε' A B := by
  intro X hX Y hY hXs hYs
  have hA' : (0:ℝ) < #A := by exact_mod_cast hA
  have hB' : (0:ℝ) < #B := by exact_mod_cast hB
  have hXr : (0:ℝ) < #X := lt_of_lt_of_le (by positivity) hXs
  have hYr : (0:ℝ) < #Y := lt_of_lt_of_le (by positivity) hYs
  have hX0 : 0 < #X := by exact_mod_cast hXr
  have hY0 : 0 < #Y := by exact_mod_cast hYr
  have h0 := hU X hX Y hY ((mul_le_mul_of_nonneg_left hε hA'.le).trans hXs)
    ((mul_le_mul_of_nonneg_left hε hB'.le).trans hYs)
  have e1 := density_le_of_deletion hD X Y
  have e2 := density_le_add_of_deletion hD hX0 hY0
  have e3 := density_le_of_deletion hD A B
  have e4 := density_le_add_of_deletion hD hA hB
  have hD0 : (0:ℝ) ≤ Δ := Nat.cast_nonneg _
  set w : ℝ := (Δ:ℝ)/(#A*ε') with hw
  have hwpos : (0:ℝ) < #A*ε' := by positivity
  have f1 : (Δ:ℝ)/#X ≤ w := div_le_div_of_nonneg_left hD0 hwpos hXs
  have f2 : (Δ:ℝ)/#A ≤ w := div_le_div_of_nonneg_left hD0 hwpos (by nlinarith)
  have f3 : 2*w ≤ ε'-ε := by
    rw [hw, ← mul_div_assoc, div_le_iff₀ hwpos]
    nlinarith
  rw [abs_lt] at h0 ⊢
  constructor <;> linarith [h0.1, h0.2]

/-- **Superregularity survives a sparse deletion.** -/
theorem IsSuperregularPair.of_deletion {D D' : Digraph α} {Δ : ℕ} (hD : IsSparseDeletion D D' Δ)
    {ε ε' c : ℝ} {A B : Finset α} (h : IsSuperregularPair D ε c A B) (hA : 0 < #A)
    (hB : 0 < #B) (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hcA : 2*(Δ:ℝ) ≤ (ε'-ε)*ε'*#A) (hcB : 2*(Δ:ℝ) ≤ (ε'-ε)*ε'*#B) :
    IsSuperregularPair D' ε' c A B := by
  obtain ⟨hU, hdens, hout, hin⟩ := h
  have hA' : (0:ℝ) < #A := by exact_mod_cast hA
  have hB' : (0:ℝ) < #B := by exact_mod_cast hB
  have hD0 : (0:ℝ) ≤ Δ := Nat.cast_nonneg _
  have k1 := mul_le_mul_of_nonneg_left hε'1 (mul_nonneg (sub_nonneg.mpr hε) hA'.le)
  have k2 := mul_le_mul_of_nonneg_left hε'1 (mul_nonneg (sub_nonneg.mpr hε) hB'.le)
  have hΔA : (Δ:ℝ) ≤ (ε'-ε)*#A := by linarith
  have hΔB : (Δ:ℝ) ≤ (ε'-ε)*#B := by linarith
  refine ⟨IsUniform.of_deletion hD hU hA hB hε hε'0 hε'1 hcA, ?_, ?_, ?_⟩
  · have e3 := density_le_of_deletion hD A B
    have e4 := density_le_add_of_deletion hD hA hB
    have f : (Δ:ℝ)/#A ≤ ε'-ε := by
      rw [div_le_iff₀ hA']
      exact hΔA
    rw [abs_le] at hdens ⊢
    constructor <;> linarith [hdens.1, hdens.2]
  · intro x hx
    have g1 : profileCount B (outProfile D' x) ≤ profileCount B (outProfile D x) :=
      profileCount_mono' fun v hv => by
        simp only [outProfile, mem_filter, mem_univ, true_and] at hv ⊢
        exact hD.le _ _ hv
    have g2 : profileCount B (outProfile D x) ≤ profileCount B (outProfile D' x) + Δ :=
      profileCount_le_add ((card_le_card fun v hv => by
        simp only [outProfile, mem_sdiff, mem_filter, mem_univ, true_and] at hv ⊢
        exact hv).trans (hD.outDel x))
    have h0 := abs_le.mp (hout x hx)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2]
  · intro y hy
    have g1 : profileCount A (inProfile D' y) ≤ profileCount A (inProfile D y) :=
      profileCount_mono' fun v hv => by
        simp only [inProfile, mem_filter, mem_univ, true_and] at hv ⊢
        exact hD.le _ _ hv
    have g2 : profileCount A (inProfile D y) ≤ profileCount A (inProfile D' y) + Δ :=
      profileCount_le_add ((card_le_card fun v hv => by
        simp only [inProfile, mem_sdiff, mem_filter, mem_univ, true_and] at hv ⊢
        exact hv).trans (hD.inDel y))
    have h0 := abs_le.mp (hin y hy)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2]

/-- **Lower superregularity survives a sparse deletion** (the density floor may drop). -/
theorem IsLowerSuperregularPair.of_deletion {D D' : Digraph α} {Δ : ℕ}
    (hD : IsSparseDeletion D D' Δ) {ε ε' d d' : ℝ} {A B : Finset α}
    (h : IsLowerSuperregularPair D ε d A B) (hA : 0 < #A) (hB : 0 < #B) (hdd : d' ≤ d)
    (hε : ε ≤ ε') (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hcA : 2*(Δ:ℝ) ≤ (ε'-ε)*ε'*#A) (hcB : 2*(Δ:ℝ) ≤ (ε'-ε)*ε'*#B) :
    IsLowerSuperregularPair D' ε' d' A B := by
  obtain ⟨c, hdc, hc1, hc⟩ := h
  exact ⟨c, hdd.trans hdc, hc1, IsSuperregularPair.of_deletion hD hc hA hB hε hε'0 hε'1 hcA hcB⟩

/-- The pair hypotheses `reg` and `uni` of `RobustSideHyp` for a pair that is `ε'`-superregular
with density `1/2` (the output of `exists_superregular_cluster_orientation`). -/
theorem lower_and_uniform_of_superregular_half {D : Digraph α} {ε' ε₀ d : ℝ} {A B : Finset α}
    (h : IsSuperregularPair D ε' (1/2) A B) (hε : ε' ≤ ε₀) (hd : d ≤ 1/2 - ε') :
    IsLowerSuperregularPair D ε' d A B ∧ IsUniform D ε₀ A B ∧ d ≤ density D A B := by
  obtain ⟨hU, hdens, -, -⟩ := id h
  have hε0 : 0 ≤ ε' := le_trans (abs_nonneg _) hdens
  refine ⟨⟨1/2, by linarith, by norm_num, h⟩, ?_, ?_⟩
  · intro X hX Y hY hXs hYs
    have hA0 : (0:ℝ) ≤ #A := Nat.cast_nonneg _
    have hB0 : (0:ℝ) ≤ #B := Nat.cast_nonneg _
    exact lt_of_lt_of_le (hU X hX Y hY ((mul_le_mul_of_nonneg_left hε hA0).trans hXs)
      ((mul_le_mul_of_nonneg_left hε hB0).trans hYs)) hε
  · have := (abs_le.mp hdens).1
    linarith

end

universe u

/-- **The side hypothesis survives the deletion of the padding.** If `D` satisfies
`RobustSideHyp` with constants `(dp, ξ₁, ε₁)` and `D'` arises from `D` by deleting at most `Δ`
arcs per vertex and direction, then `D'` satisfies `RobustSideHyp` with constants `(d, ξ, ε₀)`,
provided `d m + Δ ≤ dp m`, `2Δ ≤ (ξ - ξ₁) ξ m`, `2Δ ≤ (ε₀ - ε₁) ε₀ m` and
`Δ (ε₁ + q/f) ≤ (ε₀ - ε₁) ε₀ m`. -/
theorem RobustSideHyp.of_deletion {dp d d₁ ξ₁ ξ ε₁ ε₀ : ℝ} {α : Type*} [Fintype α] [DecidableEq α]
    {T n f j jP q m mStyle r₂ r₃ r : ℕ} {D D' : Digraph α} {X : Fin n → Finset α}
    {cell : Fin (q/f) × Fin (f*j) → Finset α} {hi : n = f*j} {hiP : n = 7*jP} {hj : 0 < j}
    {hjP : 0 < jP} {rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α}
    (hS : RobustSideHyp dp d₁ ξ₁ ε₁ (T := T) (n := n) (f := f) (j := j) (jP := jP) (q := q)
      (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) D X cell hi hiP hj hjP rows)
    {Δ : ℕ} (hD : IsSparseDeletion D D' Δ) (hm : 0 < m) (hq : 0 < q/f)
    (hd : d*m + Δ ≤ dp*m) (hξ : ξ₁ ≤ ξ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hξc : 2*(Δ:ℝ) ≤ (ξ-ξ₁)*ξ*m) (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₀) (hε0 : 0 < ε₀) (hε1 : ε₀ ≤ 1)
    (hεc : 2*(Δ:ℝ) ≤ (ε₀-ε₁)*ε₀*m) (hpc : (Δ:ℝ)*(ε₁+((q/f : ℕ):ℝ)) ≤ (ε₀-ε₁)*ε₀*m) :
    RobustSideHyp d d₁ ξ ε₀ (T := T) (n := n) (f := f) (j := j) (jP := jP) (q := q)
      (m := m) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) D' X cell hi hiP hj hjP rows := by
  have hsize : ∀ i, ((X i).card : ℝ) = m := fun i => by rw [hS.size i]
  have hpos : ∀ i, 0 < (X i).card := fun i => by rw [hS.size i]; exact hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm0 : (m:ℝ) ≠ 0 := hm'.ne'
  have hD0 : (0:ℝ) ≤ Δ := Nat.cast_nonneg _
  have hdd : d ≤ dp := by
    have : d*m ≤ dp*m := by linarith
    exact le_of_mul_le_mul_right this hm'
  have hprofIn (v : α) : inProfile D' v ⊆ inProfile D v := fun u hu => by
    simp only [inProfile, mem_filter, mem_univ, true_and] at hu ⊢
    exact hD.le _ _ hu
  have hprofOut (v : α) : outProfile D' v ⊆ outProfile D v := fun u hu => by
    simp only [outProfile, mem_filter, mem_univ, true_and] at hu ⊢
    exact hD.le _ _ hu
  refine ⟨fun v h => hS.loop v (hD.le _ _ h), hS.card, hS.Tle, hS.cover, hS.disj, hS.size,
    hS.cellDisj, hS.cellCover, hS.cellSize, ?_, ?_, ?_, ?_, hS.slot, hS.diff, hS.ends, hS.eligC,
    hS.eligP⟩
  · intro i i' hii
    exact IsLowerSuperregularPair.of_deletion hD (hS.reg i i' hii) (hpos i) (hpos i') hdd hξ hξ0 hξ1
      (by rw [hsize]; exact hξc) (by rw [hsize]; exact hξc)
  · intro i i' hii
    obtain ⟨hU, hden⟩ := hS.uni i i' hii
    refine ⟨IsUniform.of_deletion hD hU (hpos i) (hpos i') hε hε0 hε1 (by rw [hsize]; exact hεc), ?_⟩
    have e := density_le_add_of_deletion hD (hpos i) (hpos i')
    rw [hsize] at e
    have f : d + Δ/m ≤ dp := by
      rw [← sub_nonneg]
      have : dp - (d + Δ/m) = (dp*m - (d*m + Δ))/m := by field_simp
      rw [this]
      apply div_nonneg _ hm'.le
      linarith
    linarith
  · intro i
    exact UniformProfileCell.of_sub (hS.profIn i) hprofIn (fun v => (card_le_card fun u hu => by
      simp only [inProfile, mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact hu).trans (hD.inDel v)) hq hε₁ hε (by rw [hsize]; exact hpc)
  · intro i
    exact UniformProfileCell.of_sub (hS.profOut i) hprofOut (fun v => (card_le_card fun u hu => by
      simp only [outProfile, mem_sdiff, mem_filter, mem_univ, true_and] at hu ⊢
      exact hu).trans (hD.outDel v)) hq hε₁ hε (by rw [hsize]; exact hpc)

end CKLOT
