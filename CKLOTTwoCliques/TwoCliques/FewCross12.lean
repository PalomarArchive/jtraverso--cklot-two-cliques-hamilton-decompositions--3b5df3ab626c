/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross10
public import CKLOTTwoCliques.TwoCliques.FewCross9

/-!
# From exact slices to a plan (CKLOT, proof of Lemma 2.7.5, second case)

Given a labelling `τ` of the `A'B'`-pairs `X` by the `K²` slices with exact slice sizes
`b_s = sliceSize e s`, maximum degree at most `b_s/2` in every slice and at most `L` non-localized
pairs per slice, every slice is decomposed into `b_s/2 ≤ N₁` matchings of size two
(`exists_twoMatchings_exact`), the matchings with a non-localized pair are put into the `L`
pool slots of the slice (`exists_slot_map`), and the result is a plan as required by
`lemma_2_7_5_of_plan` (`fc_plan_of_slicing`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The slots of a slice.** The `k ≤ N` matchings of a slice get distinct slots, the bad ones
(at most `L`) among the last `L`. -/
theorem exists_slot_map {k N L : ℕ} (bad : Finset (Fin k)) (hk : k ≤ N) (hbad : #bad ≤ L)
    (hLN : L ≤ N) : ∃ π : Fin k → Fin N, Function.Injective π ∧
      ∀ t ∈ bad, N - L ≤ (π t : ℕ) := by
  classical
  set pool := (univ : Finset (Fin N)).filter fun j : Fin N => ¬ (j : ℕ) < N - L with hpool
  have hpc : #pool = L := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun j : Fin N => (j : ℕ) < N - L)
    rw [card_filter_val_lt (Nat.sub_le N L), card_univ, Fintype.card_fin] at this
    show #((univ : Finset (Fin N)).filter fun j : Fin N => ¬ (j : ℕ) < N - L) = L
    omega
  set t : Fin k → Finset (Fin N) := fun x => if x ∈ bad then pool else univ with ht
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro T
    by_cases hT : ∀ x ∈ T, x ∈ bad
    · rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · have h1 : #T ≤ #bad := card_le_card hT
        have h2 : pool ⊆ T.biUnion t := fun j hj => mem_biUnion.mpr ⟨x, hx, by simp [ht, hT x hx, hj]⟩
        exact h1.trans (hbad.trans (hpc ▸ card_le_card h2))
    · push Not at hT
      obtain ⟨x, hx, hxb⟩ := hT
      have h2 : (univ : Finset (Fin N)) ⊆ T.biUnion t := fun j _ =>
        mem_biUnion.mpr ⟨x, hx, by simp [ht, hxb]⟩
      calc #T ≤ #(univ : Finset (Fin k)) := card_le_univ T
        _ = k := by simp
        _ ≤ N := hk
        _ = #(univ : Finset (Fin N)) := by simp
        _ ≤ _ := card_le_card h2)
  refine ⟨f, hf, fun x hx => ?_⟩
  have := hft x
  simp only [ht, hx, ↓reduceIte, hpool, mem_filter, mem_univ, true_and] at this
  omega

/-- The pairs at `v` lie in distinct matchings of a decomposition. -/
theorem edgeDeg_le_card_matchings {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) {k : ℕ} {M : Fin k → Bool → V × V}
    (hne : ∀ t, (M t false).1 ≠ (M t true).1 ∧ (M t false).2 ≠ (M t true).2)
    (hcov : ∀ p ∈ Y, ∃ t c, M t c = p) (v : V) :
    edgeDeg Y v ≤ #(univ.filter fun t => ∃ c, (M t c).1 = v ∨ (M t c).2 = v) := by
  classical
  rcases (Y.filter fun p => p.1 = v ∨ p.2 = v).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · unfold edgeDeg; rw [h0]; simp
  have hcov' : ∀ p, ∃ t : Fin k, ∃ c, p ∈ Y → M t c = p := by
    intro p
    by_cases hp : p ∈ Y
    · obtain ⟨t, c, h⟩ := hcov p hp; exact ⟨t, c, fun _ => h⟩
    · obtain ⟨t, c, -⟩ := hcov p₀ (mem_filter.mp hp₀).1; exact ⟨t, c, fun h => absurd h hp⟩
  choose tt cc htc using hcov'
  unfold edgeDeg
  refine card_le_card_of_injOn tt (fun p hp => ?_) (fun p hp q hq hpq => ?_)
  · have hp' := mem_filter.mp (mem_coe.mp hp)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_coe, mem_filter]
    exact ⟨cc p, by rw [htc p hp'.1]; exact hp'.2⟩
  · have hp' := mem_filter.mp (mem_coe.mp hp)
    have hq' := mem_filter.mp (mem_coe.mp hq)
    have e1 := htc p hp'.1
    have e2 := htc q hq'.1
    rw [hpq] at e1
    by_cases hc : cc p = cc q
    · rw [hc] at e1; exact e1.symm.trans e2
    · exfalso
      have hpS := (hY p hp'.1).1
      have hpT := (hY p hp'.1).2
      have hqS := (hY q hq'.1).1
      have hqT := (hY q hq'.1).2
      have hn := hne (tt q)
      have key : (M (tt q) (cc p)).1 ≠ (M (tt q) (cc q)).1 ∧
          (M (tt q) (cc p)).2 ≠ (M (tt q) (cc q)).2 := by
        revert hc; cases cc p <;> cases cc q <;> intro hc
        · exact absurd rfl hc
        · exact hn
        · exact ⟨hn.1.symm, hn.2.symm⟩
        · exact absurd rfl hc
      rw [e1, e2] at key
      rcases hp'.2 with h1 | h1 <;> rcases hq'.2 with h2 | h2
      · exact key.1 (h1.trans h2.symm)
      · exact disjoint_left.mp hST (h1 ▸ hpS) (h2 ▸ hqT)
      · exact disjoint_left.mp hST (h2 ▸ hqS) (h1 ▸ hpT)
      · exact key.2 (h1.trans h2.symm)

/-- `sliceSize e s ≤ 2N₁` when `e ≤ 2K²N₁`. -/
theorem sliceSize_le {K N₁ e : ℕ} (hK : 0 < K) (he : e ≤ 2 * (K * K * N₁)) (s : Fin K × Fin K) :
    Crit.sliceSize e s ≤ 2 * N₁ := by
  have hc : Fintype.card (Fin K × Fin K) = K * K := by simp
  have hM : e ≤ 2 * Fintype.card (Fin K × Fin K) * N₁ := by rw [hc]; linarith
  have hpos : 0 < 2 * Fintype.card (Fin K × Fin K) := by rw [hc]; positivity
  have hq : e / (2 * Fintype.card (Fin K × Fin K)) ≤ N₁ :=
    Nat.div_le_of_le_mul (by linarith)
  have hdm := Nat.div_add_mod e (2 * Fintype.card (Fin K × Fin K))
  unfold Crit.sliceSize
  split_ifs with h
  · have hlt : e / (2 * Fintype.card (Fin K × Fin K)) < N₁ := by
      by_contra hge
      have hq' : e / (2 * Fintype.card (Fin K × Fin K)) = N₁ := by omega
      rw [hq'] at hdm
      omega
    omega
  · omega

theorem even_sliceSize {K e : ℕ} (s : Fin K × Fin K) : Even (Crit.sliceSize e s) := by
  unfold Crit.sliceSize
  split_ifs
  · exact ⟨e / (2 * Fintype.card (Fin K × Fin K)) + 1, by ring⟩
  · exact ⟨e / (2 * Fintype.card (Fin K × Fin K)), by ring⟩

end CKLOT
