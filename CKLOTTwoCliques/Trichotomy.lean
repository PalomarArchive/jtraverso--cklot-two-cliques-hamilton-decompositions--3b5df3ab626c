/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.Pairs

/-!
# The trichotomy for graphs of minimum degree about `n/2` (CKLOT, Lemma 1.3.2)

`trichotomy`: for `ε, τ > 0` there is `ν₀ > 0` such that for `0 < ν ≤ ν₀` there are `ρ > 0` and
`N` such that every graph on `n ≥ N` vertices with minimum degree `(1/2 - ρ) n` is

* `ε`-close to `K_{n/2,n/2}`: some `A` with `|A| = ⌊n/2⌋` spans at most `ε n²` ordered adjacent
  pairs (`IsCloseBip`), or
* `ε`-close to `2 K_{n/2}`: some `A` with `|A| = ⌊n/2⌋` has at most `ε n²` adjacent pairs to its
  complement (`IsCloseTwoCliques`), or
* a robust `(ν, τ)`-expander.

Proof (written for this formalization). If `S` witnesses non-expansion, `R = RN_ν(S)`,
`X = S ∩ R`, `Y = S ∖ R`, `Z = R ∖ S`, double counting gives `|S|, |R| ≈ n/2` and
`|X| |Y| ≤ (2ρ + 4ν) n²`; if `Y` is small then `S` has few edges to its complement, if `X` is
small then `S` has few inner edges; finally `S` is resized to `⌊n/2⌋` vertices.
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore OverfullWork.RobustExpansion Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` is `ε`-close to `K_{n/2,n/2}`. -/
def IsCloseBip (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧ (#(pairs G A A) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- `G` is `ε`-close to the union of two disjoint copies of `K_{n/2}`. -/
def IsCloseTwoCliques (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A Aᶜ) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

theorem pairs_union_right {A X Y : Finset V} (h : Disjoint X Y) :
    #(pairs G A (X ∪ Y)) = #(pairs G A X) + #(pairs G A Y) := by
  rw [← card_union_of_disjoint]
  · congr 1; ext p; simp only [pairs, mem_filter, mem_univ, true_and, mem_union]; tauto
  · rw [disjoint_left]
    intro p hp hq
    simp only [pairs, mem_filter, mem_univ, true_and] at hp hq
    exact disjoint_left.1 h hp.2.1 hq.2.1

theorem pairs_union_left {A X Y : Finset V} (h : Disjoint X Y) :
    #(pairs G (X ∪ Y) A) = #(pairs G X A) + #(pairs G Y A) := by
  rw [card_pairs_comm, pairs_union_right G h, card_pairs_comm G A X, card_pairs_comm G A Y]

theorem card_pairs_le_of_forall {A S : Finset V} {c : ℝ}
    (h : ∀ a ∈ A, (neighboursIn G S a : ℝ) ≤ c) : (#(pairs G A S) : ℝ) ≤ #A * c := by
  rw [card_pairs]
  push_cast
  calc ∑ a ∈ A, (neighboursIn G S a : ℝ) ≤ ∑ _a ∈ A, c := sum_le_sum h
    _ = #A * c := by rw [sum_const, nsmul_eq_mul]

theorem neighboursIn_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    neighboursIn G A v ≤ neighboursIn G B v := by
  unfold neighboursIn
  exact card_le_card fun y hy => mem_filter.2 ⟨(mem_filter.1 hy).1, h (mem_filter.1 hy).2⟩

theorem degree_eq_add (S : Finset V) (v : V) :
    G.degree v = neighboursIn G S v + neighboursIn G Sᶜ v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold neighboursIn
  rw [← card_filter_add_card_filter_not (s := G.neighborFinset v) (fun y => y ∈ S)]
  congr 2
  ext y; simp


/-! ### Arithmetic of the trichotomy -/

theorem arith_r_lo {n τ ν ρ s r : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hν : 0 < ν)
    (hSlo : τ * n ≤ s) (h : s * ((1 / 2 - ρ) * n) - ν * n ^ 2 ≤ r * s) :
    (1 / 2 - ρ) * n - ν / τ * n ≤ r := by
  have hs : 0 < s := lt_of_lt_of_le (mul_pos hτ hn) hSlo
  have h2 : ν * n ^ 2 ≤ s * (ν / τ * n) := by
    have : τ * n * (ν / τ * n) = ν * n ^ 2 := by field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_right hSlo (by positivity)
  have h3 : s * ((1 / 2 - ρ) * n - ν / τ * n) ≤ s * r := by nlinarith
  exact le_of_mul_le_mul_left h3 hs

theorem arith_xy {n ν ρ s r x y z E : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hxy : x + y = s)
    (hxz : x + z = r) (hSR : r < s + ν * n) (hEge : s * ((1 / 2 - ρ) * n) - ν * n ^ 2 ≤ E)
    (hEsplit : E ≤ r * x + ν * n ^ 2 + z * y) (hshi : s ≤ (1 / 2 + ρ + ν) * n) (hs0 : 0 ≤ s)
    (hsn : s ≤ n) (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) :
    x * y ≤ (2 * ρ + 4 * ν) * n ^ 2 := by
  have hz : z = r - x := by linarith
  have hy : y = s - x := by linarith
  subst hz hy
  have h1 : x * (s - x) ≤ s * (r - (1 / 2 - ρ) * n) + 2 * ν * n ^ 2 := by nlinarith
  have h2 : r - (1 / 2 - ρ) * n ≤ (2 * ρ + 2 * ν) * n := by nlinarith
  have h3 : s * (r - (1 / 2 - ρ) * n) ≤ s * ((2 * ρ + 2 * ν) * n) :=
    mul_le_mul_of_nonneg_left h2 hs0
  have h4 : s * ((2 * ρ + 2 * ν) * n) ≤ n * ((2 * ρ + 2 * ν) * n) :=
    mul_le_mul_of_nonneg_right hsn (by positivity)
  nlinarith

theorem arith_small {n c s x y : ℝ} (hn : 0 < n) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y = s) (hs : n / 4 ≤ s) (h : x * y ≤ c * n ^ 2) :
    y ≤ 8 * c * n ∨ x ≤ 8 * c * n := by
  rcases le_total (s / 2) x with h1 | h1
  · left
    by_contra hy'
    push_neg at hy'
    have hx8 : n / 8 ≤ x := by linarith
    have : n / 8 * (8 * c * n) ≤ x * y :=
      mul_le_mul hx8 hy'.le (by positivity) hx
    nlinarith
  · right
    by_contra hx'
    push_neg at hx'
    have hy8 : n / 8 ≤ y := by linarith
    have : 8 * c * n * (n / 8) ≤ x * y :=
      mul_le_mul hx'.le hy8 (by positivity) hx
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **CKLOT, Lemma 1.3.2.** -/
theorem trichotomy (ε τ : ℝ) (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ν₀ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        (∀ v, (1 / 2 - ρ) * (Fintype.card V : ℝ) ≤ G.degree v) →
        IsCloseBip G ε ∨ IsCloseTwoCliques G ε ∨ IsRealRobust G ν τ := by
  obtain ⟨e, he0, he1, heε⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε :=
    ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, min_le_left _ _⟩
  refine ⟨min (τ / 2) (min (e / 1000) (e * τ / 1000)), by positivity, ?_⟩
  intro ν hν hν₀
  have hντ : ν ≤ τ / 2 := hν₀.trans (min_le_left _ _)
  have hνe : ν ≤ e / 1000 := hν₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hνeτ : ν ≤ e * τ / 1000 := hν₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hντe : ν / τ ≤ e / 1000 := by rw [div_le_iff₀ hτ]; linarith
  refine ⟨e / 1000, by positivity, ⌈3 / e⌉₊ + 1, ?_⟩
  intro V _ _ G _ hN hdeg
  have hn3 : 3 / e ≤ (Fintype.card V : ℝ) := by
    have := Nat.le_ceil (3 / e)
    have : ((⌈3 / e⌉₊ + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
    push_cast at this; linarith
  have hnpos : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hn3
  have hen : 3 ≤ e * Fintype.card V := by rw [div_le_iff₀ he0] at hn3; linarith
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨hnb, hn2k, hnrob⟩ := hcon
  unfold IsRealRobust at hnrob
  push_neg at hnrob
  obtain ⟨S, hSlo, hShi, hSR⟩ := hnrob
  have memR : ∀ v, v ∈ realNeighbourhood G ν S ↔
      ν * (Fintype.card V : ℝ) ≤ neighboursIn G S v := fun v => by
    simp [realNeighbourhood]
  generalize hRdef : realNeighbourhood G ν S = R at *
  generalize hn : (Fintype.card V : ℝ) = n at *
  have hcardn : ∀ A : Finset V, (#A : ℝ) ≤ n := fun A => by
    rw [← hn]; exact_mod_cast card_le_univ A
  -- double counting
  have hE_le : (#(pairs G R S) : ℝ) ≤ #R * #S := by exact_mod_cast card_pairs_le_mul G R S
  have hE_ge : (#S : ℝ) * ((1 / 2 - e / 1000) * n) - ν * n ^ 2 ≤ #(pairs G R S) := by
    have h1 : (#S : ℝ) * ((1 / 2 - e / 1000) * n) ≤ (#(pairs G univ S) : ℝ) := by
      rw [card_pairs_comm, card_pairs]
      push_cast
      calc (#S : ℝ) * ((1 / 2 - e / 1000) * n) = ∑ _a ∈ S, (1 / 2 - e / 1000) * n := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ S, (neighboursIn G univ a : ℝ) := sum_le_sum fun a _ => by
            have h' : neighboursIn G univ a = G.degree a := by
              unfold neighboursIn
              rw [filter_true_of_mem fun _ _ => mem_univ _,
                SimpleGraph.card_neighborFinset_eq_degree]
            rw [h']; exact hdeg a
    have h2 : (#(pairs G univ S) : ℝ) ≤ #(pairs G R S) + ν * n ^ 2 := by
      have hsplit : (univ : Finset V) = R ∪ Rᶜ := by simp
      rw [hsplit, pairs_union_left G disjoint_compl_right]
      push_cast
      have h3 : (#(pairs G Rᶜ S) : ℝ) ≤ #Rᶜ * (ν * n) :=
        card_pairs_le_of_forall G fun a ha => by
          rw [mem_compl, memR, not_le] at ha; exact ha.le
      have h4 : (#Rᶜ : ℝ) * (ν * n) ≤ n * (ν * n) :=
        mul_le_mul_of_nonneg_right (hcardn _) (by positivity)
      have e1 : n * (ν * n) = ν * n ^ 2 := by ring
      linarith
    linarith
  -- upper bound on `|S|`
  have hs_hi : (#S : ℝ) ≤ (1 / 2 + e / 1000 + ν) * n := by
    obtain ⟨t, ht⟩ : ∃ t, t ∉ R := by
      by_contra h
      push_neg at h
      have hR : R = univ := eq_univ_of_forall h
      have : (#R : ℝ) = n := by rw [hR, card_univ, ← hn]
      have hp : ν * n ≤ τ / 2 * n := mul_le_mul_of_nonneg_right hντ hnpos.le
      have hp2 : 0 < τ * n := mul_pos hτ hnpos
      linarith
    have h1 := hdeg t
    have h3 : (neighboursIn G S t : ℝ) < ν * n := by rw [memR, not_le] at ht; exact ht
    have h4 : (neighboursIn G Sᶜ t : ℝ) ≤ n - #S := by
      have := DenseHamDecomp.neighboursIn_le_card G Sᶜ t
      rw [card_compl] at this
      have hle : #S ≤ Fintype.card V := card_le_univ S
      calc (neighboursIn G Sᶜ t : ℝ) ≤ ((Fintype.card V - #S : ℕ) : ℝ) := by exact_mod_cast this
        _ = n - #S := by rw [Nat.cast_sub hle, hn]
    have h5 : (G.degree t : ℝ) = neighboursIn G S t + neighboursIn G Sᶜ t := by
      exact_mod_cast degree_eq_add G S t
    linarith
  have hr_lo := arith_r_lo hnpos hτ hν hSlo (hE_ge.trans hE_le)
  have hs_lo : (1 / 2 - (e / 1000 + ν / τ + ν)) * n ≤ #S := by linarith
  have hη : e / 1000 + ν / τ + ν ≤ 3 * e / 1000 := by linarith
  have hηn : (e / 1000 + ν / τ + ν) * n ≤ 3 * e / 1000 * n :=
    mul_le_mul_of_nonneg_right hη hnpos.le
  have hen' : 3 * e / 1000 * n ≤ 3 / 1000 * n := mul_le_mul_of_nonneg_right (by linarith) hnpos.le
  have hs_lo4 : n / 4 ≤ (#S : ℝ) := by linarith
  -- the parts `X = S ∩ R`, `Y = S ∖ R`, `Z = R ∖ S`
  have hSXY : S = (S ∩ R) ∪ (S \ R) := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hRXZ : R = (S ∩ R) ∪ (R \ S) := by
    ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hdXY : Disjoint (S ∩ R) (S \ R) := disjoint_left.2 fun v h1 h2 => by
    simp only [mem_inter, mem_sdiff] at h1 h2; tauto
  have hdXZ : Disjoint (S ∩ R) (R \ S) := disjoint_left.2 fun v h1 h2 => by
    simp only [mem_inter, mem_sdiff] at h1 h2; tauto
  have hxy : (#(S ∩ R) : ℝ) + #(S \ R) = #S := by
    have := card_union_of_disjoint hdXY; rw [← hSXY] at this; exact_mod_cast this.symm
  have hxz : (#(S ∩ R) : ℝ) + #(R \ S) = #R := by
    have := card_union_of_disjoint hdXZ; rw [← hRXZ] at this; exact_mod_cast this.symm
  have hYnot : ∀ a ∈ S \ R, (neighboursIn G S a : ℝ) ≤ ν * n := by
    intro a ha
    rw [mem_sdiff, memR, not_le] at ha; exact ha.2.le
  have hE_split : (#(pairs G R S) : ℝ) ≤
      #R * #(S ∩ R) + ν * n ^ 2 + #(R \ S) * #(S \ R) := by
    have h1 : (#(pairs G R S) : ℝ) = #(pairs G R (S ∩ R)) + #(pairs G R (S \ R)) := by
      have := pairs_union_right G (A := R) hdXY
      rw [← hSXY] at this
      exact_mod_cast this
    have h2 : (#(pairs G R (S ∩ R)) : ℝ) ≤ #R * #(S ∩ R) := by
      exact_mod_cast card_pairs_le_mul G R _
    have h3 : (#(pairs G R (S \ R)) : ℝ) =
        #(pairs G (S ∩ R) (S \ R)) + #(pairs G (R \ S) (S \ R)) := by
      have := pairs_union_left G (A := S \ R) hdXZ
      rw [← hRXZ] at this
      exact_mod_cast this
    have h4 : (#(pairs G (R \ S) (S \ R)) : ℝ) ≤ #(R \ S) * #(S \ R) := by
      exact_mod_cast card_pairs_le_mul G _ _
    have h5 : (#(pairs G (S ∩ R) (S \ R)) : ℝ) ≤ ν * n ^ 2 := by
      rw [card_pairs_comm]
      have h6 : (#(pairs G (S \ R) (S ∩ R)) : ℝ) ≤ #(S \ R) * (ν * n) :=
        card_pairs_le_of_forall G fun a ha =>
          (show (neighboursIn G (S ∩ R) a : ℝ) ≤ neighboursIn G S a by
            exact_mod_cast neighboursIn_mono G inter_subset_left a).trans (hYnot a ha)
      have h7 : (#(S \ R) : ℝ) * (ν * n) ≤ n * (ν * n) :=
        mul_le_mul_of_nonneg_right (hcardn _) (by positivity)
      have e1 : n * (ν * n) = ν * n ^ 2 := by ring
      linarith
    linarith
  have hxyc := arith_xy hnpos (Nat.cast_nonneg _) hxy hxz hSR hE_ge hE_split hs_hi
    (Nat.cast_nonneg _) (hcardn S) (by positivity) hν.le
  have hc : 2 * (e / 1000) + 4 * ν ≤ 6 * e / 1000 := by linarith
  have hsmall := arith_small hnpos (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hxy
    hs_lo4 hxyc
  -- resizing to `⌊n/2⌋`
  obtain ⟨A, hA, hAS⟩ := exists_resize S (Nat.div_le_self (Fintype.card V) 2)
  have hD : (#(symmDiff A S) : ℝ) ≤ 3 * e / 1000 * n + 1 := by
    have h1 : ((Fintype.card V / 2 : ℕ) : ℝ) ≤ n / 2 := by
      rw [← hn]; exact Nat.cast_div_le
    have h2 : n / 2 - 1 ≤ ((Fintype.card V / 2 : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := Fintype.card V) (b := 2) (by norm_num)
      have : (Fintype.card V : ℝ) < (Fintype.card V / 2 : ℕ) * 2 + 2 := by exact_mod_cast h
      rw [hn] at this; linarith
    have hνn : ν * n ≤ e / 1000 * n := mul_le_mul_of_nonneg_right hνe hnpos.le
    rw [hAS]
    rcases le_total (Fintype.card V / 2) #S with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]; linarith
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]; linarith
  have hDn : 2 * n * (#(symmDiff A S) : ℝ) ≤ 2 * n * (3 * e / 1000 * n + 1) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have hweak : e * n ^ 2 ≤ ε * n ^ 2 := mul_le_mul_of_nonneg_right heε (by positivity)
  rcases hsmall with hy | hx
  · -- `Y` small: few edges from `S` to its complement
    apply hn2k
    refine ⟨A, hA, ?_⟩
    rw [hn]
    have hcross : (#(pairs G S Sᶜ) : ℝ) ≤ (2 * ν + 8 * (2 * (e / 1000) + 4 * ν)) * n ^ 2 := by
      rw [card_pairs_comm]
      have hsplit : Sᶜ = (R \ S) ∪ (Sᶜ \ R) := by
        ext v; simp only [mem_union, mem_sdiff, mem_compl]; tauto
      have hdis : Disjoint (R \ S) (Sᶜ \ R) := disjoint_left.2 fun v h1 h2 => by
        simp only [mem_sdiff, mem_compl] at h1 h2; tauto
      rw [hsplit, pairs_union_left G hdis]
      push_cast
      have h1 : (#(pairs G (R \ S) S) : ℝ) ≤ #(R \ S) * #S := by
        exact_mod_cast card_pairs_le_mul G _ _
      have h2 : (#(pairs G (Sᶜ \ R) S) : ℝ) ≤ #(Sᶜ \ R) * (ν * n) :=
        card_pairs_le_of_forall G fun a ha => by
          rw [mem_sdiff, memR, not_le] at ha; exact ha.2.le
      have h3 : (#(Sᶜ \ R) : ℝ) * (ν * n) ≤ n * (ν * n) :=
        mul_le_mul_of_nonneg_right (hcardn _) (by positivity)
      have hz : (#(R \ S) : ℝ) ≤ ν * n + 8 * (2 * (e / 1000) + 4 * ν) * n := by linarith
      have h4 : (#(R \ S) : ℝ) * #S ≤ (ν * n + 8 * (2 * (e / 1000) + 4 * ν) * n) * n :=
        mul_le_mul hz (hcardn S) (Nat.cast_nonneg _) (by positivity)
      have e1 : n * (ν * n) = ν * n ^ 2 := by ring
      have e2 : (ν * n + 8 * (2 * (e / 1000) + 4 * ν) * n) * n =
          (ν + 8 * (2 * (e / 1000) + 4 * ν)) * n ^ 2 := by ring
      linarith
    have h' : (#(pairs G A Aᶜ) : ℝ) ≤ #(pairs G S Sᶜ) + 2 * n * #(symmDiff A S) := by
      have := card_pairs_compl_le G A S
      rw [← hn]; exact_mod_cast this
    have hνn2 : ν * n ^ 2 ≤ e / 1000 * n ^ 2 :=
      mul_le_mul_of_nonneg_right hνe (by positivity)
    have hen2 : 3 * n ≤ e * n ^ 2 := by nlinarith only [hen, hnpos]
    linarith
  · -- `X` small: few edges inside `S`
    apply hnb
    refine ⟨A, hA, ?_⟩
    rw [hn]
    have hin : (#(pairs G S S) : ℝ) ≤ (8 * (2 * (e / 1000) + 4 * ν) + ν) * n ^ 2 := by
      have hsplitS : (#(pairs G S S) : ℝ) = #(pairs G (S ∩ R) S) + #(pairs G (S \ R) S) := by
        have := pairs_union_left G (A := S) hdXY
        rw [← hSXY] at this
        exact_mod_cast this
      have h1 : (#(pairs G (S ∩ R) S) : ℝ) ≤ #(S ∩ R) * #S := by
        exact_mod_cast card_pairs_le_mul G _ _
      have h2 : (#(pairs G (S \ R) S) : ℝ) ≤ #(S \ R) * (ν * n) := card_pairs_le_of_forall G hYnot
      have h3 : (#(S ∩ R) : ℝ) * #S ≤ 8 * (2 * (e / 1000) + 4 * ν) * n * n :=
        mul_le_mul hx (hcardn S) (Nat.cast_nonneg _) (by positivity)
      have h4 : (#(S \ R) : ℝ) * (ν * n) ≤ n * (ν * n) :=
        mul_le_mul_of_nonneg_right (hcardn _) (by positivity)
      have e1 : n * (ν * n) = ν * n ^ 2 := by ring
      have e2 : 8 * (2 * (e / 1000) + 4 * ν) * n * n = 8 * (2 * (e / 1000) + 4 * ν) * n ^ 2 := by ring
      linarith
    have h' : (#(pairs G A A) : ℝ) ≤ #(pairs G S S) + 2 * n * #(symmDiff A S) := by
      have := card_pairs_self_le G A S
      rw [← hn]; exact_mod_cast this
    have hνn2 : ν * n ^ 2 ≤ e / 1000 * n ^ 2 :=
      mul_le_mul_of_nonneg_right hνe (by positivity)
    have hen2 : 3 * n ≤ e * n ^ 2 := by nlinarith only [hen, hnpos]
    linarith

end CKLOT
