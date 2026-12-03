/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross11
public import CKLOTTwoCliques.TwoCliques.FewCross13

/-!
# The heavy vertices and the arithmetic of the second case of Lemma 2.7.5

* `exists_heavy_parts`: the pairs at the (at most two) heavy vertices `w` (`8 d(w) ≥ 3e`) as two
  sets `P₁`, `P₂` (possibly empty) with degree targets `degTarget d(w)`;
* `nat_div_real_bounds`, `degTarget_bounds`, `sliceSize_bounds`: the targets are within `1`
  (resp. `2`) of `d/K²` (resp. `e/K²`);
* `fc_bal_real`: the arithmetic of the room in the classes (condition of Lemma 3.2.4).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nat_div_real_bounds (d k : ℕ) (hk : 0 < k) :
    (d : ℝ) / k - 1 ≤ ((d / k : ℕ) : ℝ) ∧ ((d / k : ℕ) : ℝ) ≤ (d : ℝ) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Nat.div_add_mod d k
  have h2 := Nat.mod_lt d hk
  have h1R : (d : ℝ) = k * ((d / k : ℕ) : ℝ) + ((d % k : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h2R : ((d % k : ℕ) : ℝ) < k := by exact_mod_cast h2
  have h3R : (0 : ℝ) ≤ ((d % k : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hkR]; nlinarith
  · rw [le_div_iff₀ hkR]; nlinarith

theorem degTarget_bounds {K : ℕ} (hK : 0 < K) (d : ℕ) (s : Fin K × Fin K) :
    (d : ℝ) / (K : ℝ) ^ 2 - 1 ≤ (Crit.degTarget d s : ℝ) ∧
      (Crit.degTarget d s : ℝ) ≤ (d : ℝ) / (K : ℝ) ^ 2 + 1 := by
  have hc : Fintype.card (Fin K × Fin K) = K * K := by simp
  unfold Crit.degTarget
  obtain ⟨h1, h2⟩ := nat_div_real_bounds d (Fintype.card (Fin K × Fin K)) (by rw [hc]; positivity)
  have hKK : ((Fintype.card (Fin K × Fin K) : ℕ) : ℝ) = (K : ℝ) ^ 2 := by
    rw [hc]; push_cast; ring
  rw [hKK] at h1 h2
  split_ifs <;> push_cast <;> constructor <;> linarith

theorem sliceSize_bounds {K : ℕ} (hK : 0 < K) (e : ℕ) (s : Fin K × Fin K) :
    (e : ℝ) / (K : ℝ) ^ 2 - 2 ≤ (Crit.sliceSize e s : ℝ) ∧
      (Crit.sliceSize e s : ℝ) ≤ (e : ℝ) / (K : ℝ) ^ 2 + 2 := by
  have hc : Fintype.card (Fin K × Fin K) = K * K := by simp
  unfold Crit.sliceSize
  obtain ⟨h1, h2⟩ := nat_div_real_bounds e (2 * Fintype.card (Fin K × Fin K))
    (by rw [hc]; positivity)
  have hKK : ((2 * Fintype.card (Fin K × Fin K) : ℕ) : ℝ) = 2 * (K : ℝ) ^ 2 := by
    rw [hc]; push_cast; ring
  rw [hKK] at h1 h2
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have e1 : (e : ℝ) / (2 * (K : ℝ) ^ 2) = (e : ℝ) / (K : ℝ) ^ 2 / 2 := by
    field_simp
  rw [e1] at h1 h2
  split_ifs <;> push_cast <;> constructor <;> linarith

/-- The pairs at `w` with exactly the degree targets. -/
theorem card_touch_filter {K : ℕ} (Y : Finset (V × V)) (τ : V × V → Fin K × Fin K) (w : V)
    (s : Fin K × Fin K) :
    #((Y.filter fun p => p.1 = w ∨ p.2 = w).filter fun p => τ p = s) =
      edgeDeg (Y.filter fun p => τ p = s) w := by
  unfold edgeDeg
  rw [filter_filter, filter_filter]
  congr 1
  exact filter_congr fun p _ => and_comm

/-- **The heavy parts.** -/
theorem exists_heavy_parts {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) (he : 16 < #Y) {K : ℕ} :
    ∃ (P₁ P₂ : Finset (V × V)) (a₁ a₂ : Fin K × Fin K → ℕ),
      ((P₁ = ∅ ∧ a₁ = 0) ∨ ∃ w, 3 * #Y ≤ 8 * edgeDeg Y w ∧
        P₁ = Y.filter (fun p => p.1 = w ∨ p.2 = w) ∧ a₁ = Crit.degTarget (edgeDeg Y w)) ∧
      ((P₂ = ∅ ∧ a₂ = 0) ∨ ∃ w, 3 * #Y ≤ 8 * edgeDeg Y w ∧
        P₂ = Y.filter (fun p => p.1 = w ∨ p.2 = w) ∧ a₂ = Crit.degTarget (edgeDeg Y w)) ∧
      #(P₁ ∩ P₂) ≤ 1 ∧
      (∀ w, 3 * #Y ≤ 8 * edgeDeg Y w →
        P₁ = Y.filter (fun p => p.1 = w ∨ p.2 = w) ∨ P₂ = Y.filter (fun p => p.1 = w ∨ p.2 = w)) := by
  classical
  set W := univ.filter fun v => 3 * #Y ≤ 8 * edgeDeg Y v with hW
  have hW2 := card_heavy_le_two hST hY he
  have hmemW : ∀ w, 3 * #Y ≤ 8 * edgeDeg Y w ↔ w ∈ W := fun w => by simp [hW]
  have hpair : ∀ w₁ w₂, w₁ ≠ w₂ → #(Y.filter (fun p => p.1 = w₁ ∨ p.2 = w₁) ∩
      Y.filter (fun p => p.1 = w₂ ∨ p.2 = w₂)) ≤ 1 := by
    intro w₁ w₂ hne
    rw [card_le_one]
    intro p hp q hq
    simp only [mem_inter, mem_filter] at hp hq
    have hp' := hY p hp.1.1
    have hq' := hY q hq.1.1
    rcases hp.1.2 with h1 | h1 <;> rcases hp.2.2 with h2 | h2 <;>
      rcases hq.1.2 with h3 | h3 <;> rcases hq.2.2 with h4 | h4
    all_goals first
      | exact absurd (h1.symm.trans h2) hne
      | exact absurd (h3.symm.trans h4) hne
      | exact Prod.ext (h1.trans h3.symm) (h2.trans h4.symm)
      | exact Prod.ext (h2.trans h4.symm) (h1.trans h3.symm)
      | exact absurd (h1 ▸ hp'.1) (disjoint_left.mp hST.symm (h3 ▸ hq'.2))
      | exact absurd (h2 ▸ hp'.1) (disjoint_left.mp hST.symm (h4 ▸ hq'.2))
      | exact absurd (h3 ▸ hq'.1) (disjoint_left.mp hST.symm (h1 ▸ hp'.2))
      | exact absurd (h4 ▸ hq'.1) (disjoint_left.mp hST.symm (h2 ▸ hp'.2))
  have hW2' : #W ≤ 2 := hW2
  rcases (by omega : #W = 0 ∨ #W = 1 ∨ #W = 2) with hc | hc | hc
  · -- no heavy vertex
    refine ⟨∅, ∅, 0, 0, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by simp, fun w hw => ?_⟩
    have := card_eq_zero.mp hc
    rw [hmemW, this] at hw
    exact absurd hw (notMem_empty w)
  · obtain ⟨w, hw⟩ := card_eq_one.mp hc
    have hww : w ∈ W := by rw [hw]; exact mem_singleton_self w
    refine ⟨_, ∅, _, 0, Or.inr ⟨w, (hmemW w).mpr hww, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by simp,
      fun w' hw' => Or.inl ?_⟩
    rw [hmemW, hw, mem_singleton] at hw'
    rw [hw']
  · obtain ⟨w₁, w₂, hne, hw⟩ := card_eq_two.mp hc
    have h1 : w₁ ∈ W := by rw [hw]; simp
    have h2 : w₂ ∈ W := by rw [hw]; simp
    refine ⟨_, _, _, _, Or.inr ⟨w₁, (hmemW w₁).mpr h1, rfl, rfl⟩,
      Or.inr ⟨w₂, (hmemW w₂).mpr h2, rfl, rfl⟩, hpair w₁ w₂ hne, fun w' hw' => ?_⟩
    rw [hmemW, hw, mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Arithmetic of the room in a class.** `x = d_{G*}(v, A_i)`, `yA = d_{G*}(v, A)`,
`d = d_{G*[A',B']}(v)`, `Sg` the sum of the slice degrees of `v` over the class, `lc` the number
of localized systems of the class through `v`. -/
theorem fc_bal_real {K N₁ L x yA d Sg lc a D ε₀n εn : ℝ} (hK : 1 ≤ K) (hx : yA - εn ≤ K * x)
    (hyA : yA + d = 2 * (K * K * N₁))
    (hSg : K * d - K * (2 * εn + K * K * ε₀n + 5 * (K * K) * D) ≤ K * K * Sg)
    (hloc : Sg ≤ lc + K * L) (ha : a ≤ 4 + 2 * ε₀n) (hD : D ≤ 4 * εn + 3)
    (hL : 90 * εn + 4 * ε₀n + 70 ≤ L) (hεn : 0 ≤ εn) (hε₀n : 0 ≤ ε₀n) :
    2 * (K * (N₁ - L)) + a ≤ x + lc := by
  have hK0 : 0 < K := by linarith
  have hKK : 1 ≤ K * K := by nlinarith
  have hKKK : 1 ≤ K * K * K := by nlinarith
  have h1 : K * (yA - εn) ≤ K * (K * x) := mul_le_mul_of_nonneg_left hx hK0.le
  have h2 : K * K * Sg ≤ K * K * (lc + K * L) :=
    mul_le_mul_of_nonneg_left hloc (by positivity)
  have e1 : K * εn ≤ K * K * K * εn := by
    have := mul_le_mul_of_nonneg_right (show K ≤ K * K * K by nlinarith) hεn
    linarith
  have e3 : K * (K * K * ε₀n) ≤ K * K * K * ε₀n := le_of_eq (by ring)
  have e4 : 5 * (K * K * K) * D ≤ 5 * (K * K * K) * (4 * εn + 3) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have e5 : K * K * a ≤ K * K * K * (4 + 2 * ε₀n) := by
    have h := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ K * K)
    have h' : K * K * (4 + 2 * ε₀n) ≤ K * K * K * (4 + 2 * ε₀n) := by
      have := mul_le_mul_of_nonneg_right (show K * K ≤ K * K * K by nlinarith)
        (by positivity : (0 : ℝ) ≤ 4 + 2 * ε₀n)
      linarith
    linarith
  have e6 : K * K * K * (23 * εn + 3 * ε₀n + 19) ≤ K * K * K * L := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  have key : K * K * (2 * (K * (N₁ - L)) + a) ≤ K * K * (x + lc) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by positivity)

end CKLOT
