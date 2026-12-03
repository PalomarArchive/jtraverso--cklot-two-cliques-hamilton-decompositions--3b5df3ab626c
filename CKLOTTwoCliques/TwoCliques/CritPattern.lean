/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

/-!
# Column patterns for the critical case (CKLOT, Lemma 3.3.2, strengthened)

In the proof of Lemma 3.3.3 the edges at the (at most three) high-degree vertices `w₁, w₂, w₃`
are distributed among `r` Hamilton exceptional system candidates `F_j`, each of which already
contains a matching `M_j` of size `c_j ∈ {0, 1, 2}`. Row `i` of the pattern `x` says how many
edges at `w_i` go to `F_j`. The memoir's Lemma 3.3.2 only guarantees that the number of
`AB`-connections of `F_j` is positive and even (so the resulting Hamilton exceptional systems have
`ℓ ∈ {1, 2}`); here we ask for exactly two connections: in every column `j` exactly
`d_j = 2 - c_j` entries are `1` and at most one entry is `2` (a "cherry"). Then `F_j` has two
`AB`-connections and `2` or `4` edges, and the resulting exceptional systems have `ℓ = 1`.

* `exists_column_patterns`: with three rows and near-equal column demands `d_j ≤ 2`, a pattern
  with row sums `a_i` exists iff (besides the obvious count `Σ a_i = Σ d_j + 2T`, `T ≤ r`) at most
  `Σ d_j` of the `a_i` are odd and `Σ_i (a_i - r)⁺ ≤ T` (checked exhaustively for `r ≤ 7`; we
  prove sufficiency).

Construction: choose the number `t_i` of cherries of row `i` with `(a_i - r)⁺ ≤ t_i ≤ a_i / 2`
and `Σ t_i = T`; lay out the `o_i = a_i - 2t_i` ones (columns with `d_j = 1` get one `1`, columns
with `d_j = 2` get two, the missing row `k` of such a column chosen `φ_k` times); then place the
cherries by Hall's theorem in columns where their row has no `1`.
-/

@[expose] public section

namespace CKLOT

open Finset

/-- Three numbers with prescribed bounds and prescribed sum. -/
theorem exists_between_sum3 (lo hi : Fin 3 → ℕ) (S : ℕ) (h : ∀ i, lo i ≤ hi i)
    (h1 : lo 0 + lo 1 + lo 2 ≤ S) (h2 : S ≤ hi 0 + hi 1 + hi 2) :
    ∃ x : Fin 3 → ℕ, (∀ i, lo i ≤ x i ∧ x i ≤ hi i) ∧ x 0 + x 1 + x 2 = S := by
  have h0 := h 0
  have h1' := h 1
  have h2' := h 2
  set x0 := min (hi 0) (S - lo 1 - lo 2) with hx0
  set x1 := min (hi 1) (S - x0 - lo 2) with hx1
  refine ⟨fun i => if i.val = 0 then x0 else if i.val = 1 then x1 else S - x0 - x1, ?_, ?_⟩
  · intro i
    fin_cases i
    · show lo 0 ≤ x0 ∧ x0 ≤ hi 0; omega
    · show lo 1 ≤ x1 ∧ x1 ≤ hi 1; omega
    · show lo 2 ≤ S - x0 - x1 ∧ S - x0 - x1 ≤ hi 2; omega
  · show x0 + x1 + (S - x0 - x1) = S; omega

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-- The fibre of `Sigma.fst` over `i`. -/
theorem card_filter_sigma_fst {ψ : Fin 3 → ℕ} (i : Fin 3) :
    #((univ : Finset (Σ i : Fin 3, Fin (ψ i))).filter fun z => z.1 = i) = ψ i := by
  have : (univ : Finset (Σ i : Fin 3, Fin (ψ i))).filter (fun z => z.1 = i) =
      ({i} : Finset (Fin 3)).sigma fun _ => univ := by
    ext ⟨i', k⟩
    simp
  rw [this, card_sigma]
  simp

/-- Counting a fibre through an equivalence with a sigma type. -/
theorem card_fibre_of_equiv {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    {ψ : Fin 3 → ℕ} (e : {x // P x} ≃ Σ i : Fin 3, Fin (ψ i)) (i : Fin 3)
    [DecidablePred fun x => ∃ h : P x, (e ⟨x, h⟩).1 = i] :
    #(univ.filter fun x => ∃ h : P x, (e ⟨x, h⟩).1 = i) = ψ i := by
  classical
  rw [← card_filter_sigma_fst (ψ := ψ) i, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeExists P
    (fun y => (e y).1 = i)).symm.trans (e.subtypeEquiv fun y => Iff.rfl))

/-- In `Fin 3`, a row different from two distinct rows is the third one. -/
theorem fin3_third {x y k m : Fin 3} (hxy : x ≠ y) (hxk : x ≠ k) (hyk : y ≠ k) :
    (m ≠ x ∧ m ≠ y) ↔ m = k := by
  simp only [Ne, Fin.ext_iff] at *
  have := m.isLt; have := x.isLt; have := y.isLt; have := k.isLt
  omega

/-- The number of cherries per row: `(a_i - r)⁺ ≤ t_i ≤ a_i / 2`, `Σ t_i = T`. -/
theorem exists_cherry_counts (a : Fin 3 → ℕ) (r T : ℕ) (hT : T ≤ r)
    (hodd : a 0 % 2 + a 1 % 2 + a 2 % 2 + 2 * T ≤ a 0 + a 1 + a 2)
    (hexc : a 0 - r + (a 1 - r) + (a 2 - r) ≤ T) :
    ∃ t o : Fin 3 → ℕ, (∀ i, a i = o i + 2 * t i) ∧ (∀ i, a i ≤ r + t i) ∧
      t 0 + t 1 + t 2 = T := by
  obtain ⟨t, ht, htsum⟩ := exists_between_sum3 (fun i => a i - r) (fun i => a i / 2) T
    (fun i => by
      show a i - r ≤ a i / 2
      have : a i - r ≤ T := by
        rcases fin3_cases i with rfl | rfl | rfl <;> omega
      omega)
    hexc (by show T ≤ a 0 / 2 + a 1 / 2 + a 2 / 2; omega)
  refine ⟨t, fun i => a i - 2 * t i, fun i => ?_, fun i => ?_, htsum⟩
  · have := ht i
    try simp only at this ⊢
    omega
  · have := ht i
    try simp only at this
    omega

/-- The missing rows of the columns with two ones: `φ_k` columns miss row `k`. -/
theorem exists_missing_rows (a t o : Fin 3 → ℕ) (r T z1 z2 : ℕ)
    (hao : ∀ i, a i = o i + 2 * t i) (hat : ∀ i, a i ≤ r + t i) (ht : t 0 + t 1 + t 2 = T)
    (hsum : a 0 + a 1 + a 2 = z1 + 2 * z2 + 2 * T) (hz : z1 + z2 ≤ r)
    (hreg : z2 = 0 ∨ z1 + z2 = r) (hT : T ≤ r) :
    ∃ φ ψ : Fin 3 → ℕ, (∀ i, o i + φ i = z2 + ψ i) ∧ (∀ i, φ i + T ≤ r + t i) ∧
      φ 0 + φ 1 + φ 2 = z2 ∧ ψ 0 + ψ 1 + ψ 2 = z1 := by
  have h0 := hao 0
  have h1 := hao 1
  have h2 := hao 2
  have g0 := hat 0
  have g1 := hat 1
  have g2 := hat 2
  obtain ⟨φ, hφ, hφsum⟩ := exists_between_sum3 (fun i => z2 - o i) (fun i => r - T + t i) z2
    (fun i => by
      show z2 - o i ≤ r - T + t i
      rcases fin3_cases i with rfl | rfl | rfl <;> omega)
    (by show z2 - o 0 + (z2 - o 1) + (z2 - o 2) ≤ z2; omega)
    (by show z2 ≤ r - T + t 0 + (r - T + t 1) + (r - T + t 2); omega)
  have f0 := hφ 0
  have f1 := hφ 1
  have f2 := hφ 2
  try simp only at f0 f1 f2
  refine ⟨φ, fun i => o i + φ i - z2, fun i => ?_, fun i => ?_, hφsum, ?_⟩
  · try simp only
    rcases fin3_cases i with rfl | rfl | rfl <;> omega
  · rcases fin3_cases i with rfl | rfl | rfl <;> omega
  · try simp only
    omega

set_option maxHeartbeats 1000000 in
/-- **Column patterns (Lemma 3.3.2, strengthened to two connections per column).** Let
`d : Fin r → ℕ` be near-equal column demands with `d_j ≤ 2` and `a : Fin 3 → ℕ` row sums with
`Σ a_i = Σ d_j + 2T`, `T ≤ r`, at most `Σ d_j` odd rows and `Σ_i (a_i - r)⁺ ≤ T`. Then there is
a `{0, 1, 2}`-matrix with row sums `a_i` such that column `j` has exactly `d_j` entries `1` and
at most one entry `2`. -/
theorem exists_column_patterns {r T : ℕ} (d : Fin r → ℕ) (hd2 : ∀ j, d j ≤ 2)
    (hdeq : ∀ j j', d j ≤ d j' + 1) (a : Fin 3 → ℕ) (hsum : ∑ i, a i = ∑ j, d j + 2 * T)
    (hT : T ≤ r) (hodd : ∑ i, a i % 2 ≤ ∑ j, d j) (hexc : ∑ i, (a i - r) ≤ T) :
    ∃ x : Fin 3 → Fin r → ℕ, (∀ i j, x i j ≤ 2) ∧ (∀ i, ∑ j, x i j = a i) ∧
      (∀ j, #(univ.filter fun i => x i j = 1) = d j) ∧
      (∀ j, #(univ.filter fun i => x i j = 2) ≤ 1) := by
  classical
  rw [Fin.sum_univ_three] at hsum hodd hexc
  -- the two regimes
  have hreg : (∀ j, d j ≤ 1) ∨ (∀ j, 1 ≤ d j) := by
    by_contra h
    push Not at h
    obtain ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩ := h
    have := hdeq j j'
    omega
  -- column counts
  set D1 := (univ : Finset (Fin r)).filter fun j => d j = 1 with hD1
  set D2 := (univ : Finset (Fin r)).filter fun j => d j = 2 with hD2
  set z1 := #D1 with hz1
  set z2 := #D2 with hz2
  have hdisj12 : Disjoint D1 D2 := by
    rw [disjoint_filter]; intro j _ h1 h2; omega
  have hsumd : ∑ j, d j = z1 + 2 * z2 := by
    have : ∀ j, d j = (if d j = 1 then 1 else 0) + 2 * (if d j = 2 then 1 else 0) := by
      intro j; have := hd2 j; split_ifs <;> omega
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
    simp [hz1, hz2, hD1, hD2]
  have hz12 : z1 + z2 ≤ r := by
    rw [hz1, hz2, ← card_union_of_disjoint hdisj12]
    exact (card_le_univ _).trans (by simp)
  have hregS : (∀ j, d j ≤ 1) → z2 = 0 := by
    intro h
    rw [hz2, card_eq_zero, filter_eq_empty_iff]
    intro j _; have := h j; omega
  have hregL : (∀ j, 1 ≤ d j) → z1 + z2 = r := by
    intro h
    rw [hz1, hz2, ← card_union_of_disjoint hdisj12]
    have : D1 ∪ D2 = univ := by
      ext j; simp only [hD1, hD2, mem_union, mem_filter, mem_univ, true_and, iff_true]
      have := h j; have := hd2 j; omega
    rw [this, card_univ, Fintype.card_fin]
  have hreg' : z2 = 0 ∨ z1 + z2 = r := hreg.imp hregS hregL
  -- the number of cherries per row
  obtain ⟨t, o, hao, hat, htsum⟩ := exists_cherry_counts a r T hT (by omega) hexc
  clear hexc
  -- the missing rows of the columns with two ones
  obtain ⟨φ, ψ, hopsi, hφT, hφsum, hψsum⟩ := exists_missing_rows a t o r T z1 z2 hao hat htsum
    (by omega) hz12 hreg' hT
  clear hodd
  -- the layout of the ones
  have hcard1 : Fintype.card {j // d j = 1} = Fintype.card (Σ i : Fin 3, Fin (ψ i)) := by
    rw [Fintype.card_subtype, Fintype.card_sigma, Fin.sum_univ_three]
    simp only [Fintype.card_fin]
    rw [← hD1, ← hz1]
    omega
  have hcard2 : Fintype.card {j // d j = 2} = Fintype.card (Σ i : Fin 3, Fin (φ i)) := by
    rw [Fintype.card_subtype, Fintype.card_sigma, Fin.sum_univ_three]
    simp only [Fintype.card_fin]
    rw [← hD2, ← hz2]
    omega
  obtain ⟨e1⟩ : Nonempty ({j // d j = 1} ≃ Σ i : Fin 3, Fin (ψ i)) :=
    ⟨Fintype.equivOfCardEq hcard1⟩
  obtain ⟨e2⟩ : Nonempty ({j // d j = 2} ≃ Σ i : Fin 3, Fin (φ i)) :=
    ⟨Fintype.equivOfCardEq hcard2⟩
  set isOne : Fin 3 → Fin r → Prop := fun i j =>
    (∃ h : d j = 1, (e1 ⟨j, h⟩).1 = i) ∨ (∃ h : d j = 2, (e2 ⟨j, h⟩).1 ≠ i) with hisOne
  -- counting the ones
  have hone_row : ∀ i, #(univ.filter fun j => isOne i j) = o i := by
    intro i
    have hA := card_fibre_of_equiv (fun j => d j = 1) e1 i
    have hB := card_fibre_of_equiv (fun j => d j = 2) e2 i
    have hsub : (univ.filter fun j => ∃ h : d j = 2, (e2 ⟨j, h⟩).1 = i) ⊆ D2 := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨h, -⟩ := hj
      simp [hD2, h]
    have hsplit : (univ.filter fun j => isOne i j) =
        (univ.filter fun j => ∃ h : d j = 1, (e1 ⟨j, h⟩).1 = i) ∪
          (D2 \ univ.filter fun j => ∃ h : d j = 2, (e2 ⟨j, h⟩).1 = i) := by
      ext j
      simp only [hisOne, mem_filter, mem_univ, true_and, mem_union, mem_sdiff, hD2]
      constructor
      · rintro (h | ⟨h, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, fun ⟨h', heq⟩ => hne heq⟩
      · rintro (h | ⟨h, hne⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, fun heq => hne ⟨h, heq⟩⟩
    have hdisj : Disjoint (univ.filter fun j => ∃ h : d j = 1, (e1 ⟨j, h⟩).1 = i)
        (D2 \ univ.filter fun j => ∃ h : d j = 2, (e2 ⟨j, h⟩).1 = i) := by
      rw [disjoint_left]
      intro j hj hj'
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, hD2] at hj hj'
      obtain ⟨h1, -⟩ := hj
      omega
    rw [hsplit, card_union_of_disjoint hdisj, card_sdiff_of_subset hsub, hA, hB, ← hz2]
    have := hopsi i
    have hle : φ i ≤ z2 := by rcases fin3_cases i with rfl | rfl | rfl <;> omega
    omega
  have hone_col : ∀ j, #(univ.filter fun i => isOne i j) = d j := by
    intro j
    rcases (show d j = 0 ∨ d j = 1 ∨ d j = 2 by have := hd2 j; omega) with h | h | h
    · have : (univ.filter fun i => isOne i j) = ∅ := by
        rw [filter_eq_empty_iff]
        intro i _
        simp only [hisOne, not_or, not_exists]
        exact ⟨fun h' => by omega, fun h' => by omega⟩
      rw [this, card_empty]
      omega
    · have : (univ.filter fun i => isOne i j) = {(e1 ⟨j, h⟩).1} := by
        ext i
        simp only [hisOne, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro (⟨h', rfl⟩ | ⟨h', -⟩)
          · rfl
          · omega
        · rintro rfl; exact Or.inl ⟨h, rfl⟩
      rw [this, card_singleton]
      omega
    · have : (univ.filter fun i => isOne i j) = univ.erase (e2 ⟨j, h⟩).1 := by
        ext i
        simp only [hisOne, mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro (⟨h', -⟩ | ⟨h', hne⟩)
          · omega
          · exact fun heq => hne heq.symm
        · intro hne; exact Or.inr ⟨h, fun heq => hne heq.symm⟩
      rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
  have hpair : ∀ x y k : Fin 3, x ≠ y → x ≠ k → y ≠ k →
      #(univ.filter fun j => isOne x j ∧ isOne y j) = φ k := by
    intro x y k hxy hxk hyk
    rw [← card_fibre_of_equiv (fun j => d j = 2) e2 k]
    congr 1
    ext j
    simp only [hisOne, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨(⟨h1, hx⟩ | ⟨h2, hx⟩), (⟨h1', hy⟩ | ⟨h2', hy⟩)⟩
      · exact absurd (hx.symm.trans hy) hxy
      · omega
      · omega
      · exact ⟨h2, (fin3_third hxy hxk hyk).mp ⟨hx, hy⟩⟩
    · rintro ⟨h2, hk⟩
      have := (fin3_third hxy hxk hyk (m := (e2 ⟨j, h2⟩).1)).mpr hk
      exact ⟨Or.inr ⟨h2, this.1⟩, Or.inr ⟨h2, this.2⟩⟩
  -- placing the cherries (Hall's theorem)
  set fr : (Σ i : Fin 3, Fin (t i)) → Finset (Fin r) := fun z =>
    univ.filter fun j => ¬ isOne z.1 j with hfr
  have hhall : ∀ s : Finset (Σ i : Fin 3, Fin (t i)), #s ≤ #(s.biUnion fr) := by
    intro s
    set I := s.image Sigma.fst with hI
    have hs : #s ≤ ∑ i ∈ I, t i := by
      have hsub : s ⊆ I.sigma fun i => (univ : Finset (Fin (t i))) := by
        intro z hz
        simp only [mem_sigma, mem_univ, and_true, hI, mem_image]
        exact ⟨z, hz, rfl⟩
      refine (card_le_card hsub).trans ?_
      rw [card_sigma]
      simp
    have hU : s.biUnion fr = univ.filter fun j => ∃ i ∈ I, ¬ isOne i j := by
      ext j
      simp only [mem_biUnion, hfr, mem_filter, mem_univ, true_and, hI, mem_image]
      constructor
      · rintro ⟨z, hz, hj⟩; exact ⟨z.1, ⟨z, hz, rfl⟩, hj⟩
      · rintro ⟨i, ⟨z, hz, rfl⟩, hj⟩; exact ⟨z, hz, hj⟩
    rw [hU]
    refine hs.trans ?_
    have hI3 : #I ≤ 3 := (card_le_univ I).trans (by simp)
    have hT3 : T = t 0 + t 1 + t 2 := htsum.symm
    rcases (show #I = 0 ∨ #I = 1 ∨ #I = 2 ∨ #I = 3 by omega) with h | h | h | h
    · rw [card_eq_zero.mp h]; simp
    · obtain ⟨x, hIx⟩ := card_eq_one.mp h
      rw [hIx, sum_singleton]
      have hsub : (univ.filter fun j => ¬ isOne x j) ⊆
          univ.filter fun j => ∃ i ∈ ({x} : Finset (Fin 3)), ¬ isOne i j := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left] at hj ⊢
        exact hj
      refine le_trans ?_ (card_le_card hsub)
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hone_row x, card_univ,
        Fintype.card_fin]
      have := hao x
      have := hat x
      omega
    · obtain ⟨x, y, hxy, hIxy⟩ := card_eq_two.mp h
      rw [hIxy, sum_pair hxy]
      obtain ⟨k, hxk, hyk, hk⟩ : ∃ k : Fin 3, x ≠ k ∧ y ≠ k ∧ t x + t y + t k = T := by
        rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hxy
          | exact ⟨0, by decide, by decide, by omega⟩
          | exact ⟨1, by decide, by decide, by omega⟩
          | exact ⟨2, by decide, by decide, by omega⟩
      have hsub : (univ.filter fun j => ¬ (isOne x j ∧ isOne y j)) ⊆
          univ.filter fun j => ∃ i ∈ ({x, y} : Finset (Fin 3)), ¬ isOne i j := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          exists_eq_or_imp, exists_eq_left, not_and_or] at hj ⊢
        exact hj
      refine le_trans ?_ (card_le_card hsub)
      rw [filter_not, card_sdiff_of_subset (filter_subset _ _), hpair x y k hxy hxk hyk,
        card_univ, Fintype.card_fin]
      have := hφT k
      omega
    · have hIu : I = univ := eq_univ_of_card I (by simp [h])
      rw [hIu, Fin.sum_univ_three, ← hT3]
      have : (univ.filter fun j => ∃ i ∈ (univ : Finset (Fin 3)), ¬ isOne i j) = univ := by
        rw [filter_eq_self]
        intro j _
        by_contra hall
        push Not at hall
        have h3 : #(univ.filter fun i => isOne i j) = 3 := by
          rw [filter_true_of_mem fun i _ => hall i (mem_univ i)]; simp
        have := hone_col j
        have := hd2 j
        omega
      rw [this, card_univ, Fintype.card_fin]
      exact hT
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective fr).mp hhall
  set two : Fin 3 → Fin r → Prop := fun i j => ∃ k : Fin (t i), f ⟨i, k⟩ = j with htwo
  have htwo_free : ∀ i j, two i j → ¬ isOne i j := by
    rintro i j ⟨k, rfl⟩
    have := hfmem ⟨i, k⟩
    simp only [hfr, mem_filter, mem_univ, true_and] at this
    exact this
  have htwo_row : ∀ i, #(univ.filter fun j => two i j) = t i := by
    intro i
    have : (univ.filter fun j => two i j) = univ.image fun k : Fin (t i) => f ⟨i, k⟩ := by
      ext j; simp [htwo]
    rw [this, card_image_of_injective _ (fun k k' h => by
      have := hfinj h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
      exact this)]
    simp
  have htwo_col : ∀ j i i', two i j → two i' j → i = i' := by
    rintro j i i' ⟨k, hk⟩ ⟨k', hk'⟩
    have := hfinj (hk.trans hk'.symm)
    exact congrArg Sigma.fst this
  refine ⟨fun i j => 2 * (if two i j then 1 else 0) + (if isOne i j then 1 else 0),
    ?_, ?_, ?_, ?_⟩
  · intro i j
    show 2 * (if two i j then 1 else 0) + (if isOne i j then 1 else 0) ≤ 2
    by_cases h1 : two i j
    · have h2 := htwo_free i j h1
      simp [h1, h2]
    · by_cases h2 : isOne i j <;> simp [h1, h2]
  · intro i
    rw [sum_add_distrib, ← mul_sum, sum_boole, sum_boole]
    simp only [Nat.cast_id]
    rw [htwo_row i, hone_row i]
    have := hao i
    omega
  · intro j
    rw [← hone_col j]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    show 2 * (if two i j then 1 else 0) + (if isOne i j then 1 else 0) = 1 ↔ isOne i j
    by_cases h1 : two i j
    · have h2 := htwo_free i j h1
      simp [h1, h2]
    · by_cases h2 : isOne i j <;> simp [h1, h2]
  · intro j
    rw [card_le_one]
    intro i hi i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi hi'
    have key : ∀ i, 2 * (if two i j then 1 else 0) + (if isOne i j then 1 else 0) = 2 →
        two i j := by
      intro i hi
      by_contra h
      by_cases h2 : isOne i j <;> simp [h, h2] at hi
    have h1 : two i j := key i hi
    have h2 : two i' j := key i' hi'
    exact htwo_col j i i' h1 h2

end CKLOT
