/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# P4d, Step 7: the groups of Lemma 2.5.4

The localized systems of the second application are indexed by `x = (i, i', s)`
(`i, i' : Fin K₂`, `s : Fin L'`). `p4d_grp K' L' x = (i' L' + s) mod K'` splits them into `K'`
groups such that

* every group has at most `K₂ (K₂ L' / K' + 2)` systems (`p4d_card_grp`),
* every cluster `i` is the `A`-cluster of at most `K₂ L' / K' + 2` systems of a group
  (`p4d_card_grp_fst`), and the `B`-cluster of at most `K₂ (L' / K' + 2)` (`p4d_card_grp_snd`).

With `K₂ = 2K' + 1` and `2K₂² L' ≈ D₅` (the degree of `G₅`), a group has
`≈ D₅/(K₂ - 1) = D₅/K₂ + D₅/(K₂(K₂ - 1))` systems; the excess over `D₅/K₂` is `O(n/K₂²)`.
-/

namespace CKLOT

open Finset

/-- Residues in a window: at most `M/k + 2` of `c, …, c + M - 1` are `≡ j (mod k)`. -/
theorem p4d_card_residue_window (c M k j : ℕ) (hk : 0 < k) :
    #((range M).filter fun s => (c + s) % k = j) ≤ M / k + 2 := by
  have hmap : Set.InjOn (fun s => (c + s) / k - c / k)
      ((range M).filter fun s => (c + s) % k = j : Finset ℕ) := by
    intro s hs s' hs' h
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hs hs'
    have h1 : c / k ≤ (c + s) / k := Nat.div_le_div_right (by omega)
    have h2 : c / k ≤ (c + s') / k := Nat.div_le_div_right (by omega)
    have h3 : (c + s) / k = (c + s') / k := by simp only at h; omega
    have e1 := Nat.div_add_mod (c + s) k
    have e2 := Nat.div_add_mod (c + s') k
    rw [hs.2] at e1
    rw [hs'.2, ← h3] at e2
    omega
  refine (card_le_card_of_injOn _ (fun s hs => ?_) hmap).trans (card_range _).le
  simp only [coe_filter, mem_range, Set.mem_setOf_eq, coe_range, Set.mem_Iio] at hs ⊢
  have a1 := Nat.mul_div_le (c + s) k
  have a2 := Nat.div_add_mod c k
  have a3 := Nat.div_add_mod M k
  have a4 := Nat.mod_lt c hk
  have a5 := Nat.mod_lt M hk
  have key : k * ((c + s) / k) < k * (c / k + M / k + 2) := by
    have e : k * (c / k + M / k + 2) = k * (c / k) + k * (M / k) + 2 * k := by ring
    rw [e]; omega
  have h3 : (c + s) / k < c / k + M / k + 2 := Nat.lt_of_mul_lt_mul_left key
  have h4 : c / k ≤ (c + s) / k := Nat.div_le_div_right (by omega)
  show (c + s) / k - c / k < M / k + 2
  omega

/-- The group of the system `x = (i, i', s)`. -/
def p4d_grp {K₂ L' : ℕ} (K' : ℕ) (hK' : 0 < K') (x : Fin K₂ × Fin K₂ × Fin L') : Fin K' :=
  ⟨((x.2.1 : ℕ) * L' + x.2.2) % K', Nat.mod_lt _ hK'⟩

theorem p4d_flat_lt {K₂ L' : ℕ} (i : Fin K₂) (s : Fin L') : (i : ℕ) * L' + s < K₂ * L' := by
  have h1 : ((i : ℕ) + 1) * L' ≤ K₂ * L' := Nat.mul_le_mul_right _ i.isLt
  have h2 : ((i : ℕ) + 1) * L' = i * L' + L' := by ring
  have := s.isLt
  omega

theorem p4d_flat_inj {L' : ℕ} {a b : ℕ} (s t : Fin L') (h : a * L' + s = b * L' + t) :
    a = b ∧ (s : ℕ) = t := by
  have hL : 0 < L' := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have h1 : (a * L' + s) / L' = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt s.isLt, Nat.zero_add]
  have h2 : (b * L' + t) / L' = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, by omega⟩

/-- Size of a group. -/
theorem p4d_card_grp {K₂ L' K' : ℕ} (hK' : 0 < K') (j : Fin K') :
    #((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x => p4d_grp K' hK' x = j) ≤
      K₂ * (K₂ * L' / K' + 2) := by
  classical
  have hmap : Set.InjOn (fun x : Fin K₂ × Fin K₂ × Fin L' => (x.1, (x.2.1 : ℕ) * L' + x.2.2))
      ((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x => p4d_grp K' hK' x = j :
        Finset _) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := p4d_flat_inj x.2.2 y.2.2 h.2
    exact Prod.ext h.1 (Prod.ext (Fin.ext h1) (Fin.ext h2))
  calc _ ≤ #((univ : Finset (Fin K₂)) ×ˢ ((range (K₂ * L')).filter fun t => (0 + t) % K' = j)) :=
        card_le_card_of_injOn _ (fun x hx => ?_) hmap
    _ = K₂ * #((range (K₂ * L')).filter fun t => (0 + t) % K' = j) := by
        rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ K₂ * (K₂ * L' / K' + 2) := Nat.mul_le_mul_left _ (p4d_card_residue_window 0 _ K' j hK')
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_product, coe_univ,
    Set.mem_prod, Set.mem_univ, mem_range, Nat.zero_add] at hx ⊢
  refine ⟨p4d_flat_lt _ _, ?_⟩
  rw [← hx]; rfl

/-- Number of systems of a group with a given `A`-cluster. -/
theorem p4d_card_grp_fst {K₂ L' K' : ℕ} (hK' : 0 < K') (j : Fin K') (i : Fin K₂) :
    #((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
      p4d_grp K' hK' x = j ∧ x.1 = i) ≤ K₂ * L' / K' + 2 := by
  classical
  have hmap : Set.InjOn (fun x : Fin K₂ × Fin K₂ × Fin L' => (x.2.1 : ℕ) * L' + x.2.2)
      ((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
        p4d_grp K' hK' x = j ∧ x.1 = i : Finset _) := by
    intro x hx y hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    obtain ⟨h1, h2⟩ := p4d_flat_inj x.2.2 y.2.2 h
    exact Prod.ext (hx.2.trans hy.2.symm) (Prod.ext (Fin.ext h1) (Fin.ext h2))
  refine (card_le_card_of_injOn _ (fun x hx => ?_) hmap).trans
    (p4d_card_residue_window 0 (K₂ * L') K' j hK')
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_range, Nat.zero_add] at hx ⊢
  refine ⟨p4d_flat_lt _ _, ?_⟩
  rw [← hx.1]; rfl

/-- Number of systems of a group with a given `B`-cluster. -/
theorem p4d_card_grp_snd {K₂ L' K' : ℕ} (hK' : 0 < K') (j : Fin K') (i' : Fin K₂) :
    #((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
      p4d_grp K' hK' x = j ∧ x.2.1 = i') ≤ K₂ * (L' / K' + 2) := by
  classical
  have hmap : Set.InjOn (fun x : Fin K₂ × Fin K₂ × Fin L' => (x.1, (x.2.2 : ℕ)))
      ((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
        p4d_grp K' hK' x = j ∧ x.2.1 = i' : Finset _) := by
    intro x hx y hy h
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (hx.2.trans hy.2.symm) (Fin.ext h.2))
  calc _ ≤ #((univ : Finset (Fin K₂)) ×ˢ
          ((range L').filter fun s => ((i' : ℕ) * L' + s) % K' = j)) :=
        card_le_card_of_injOn _ (fun x hx => ?_) hmap
    _ = K₂ * #((range L').filter fun s => ((i' : ℕ) * L' + s) % K' = j) := by
        rw [card_product, card_univ, Fintype.card_fin]
    _ ≤ K₂ * (L' / K' + 2) := Nat.mul_le_mul_left _ (p4d_card_residue_window _ _ K' j hK')
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, coe_product, coe_univ,
    Set.mem_prod, Set.mem_univ, mem_range] at hx ⊢
  refine ⟨x.2.2.isLt, ?_⟩
  rw [← hx.2, ← hx.1]; rfl

/-- Both cluster counts are at most `K₂ L' / K' + 2 K₂`. -/
theorem p4d_card_grp_cluster_le {K₂ L' K' : ℕ} (hK₂ : 0 < K₂) (hK' : 0 < K') (j : Fin K')
    (i : Fin K₂) :
    #((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
      p4d_grp K' hK' x = j ∧ x.1 = i) ≤ K₂ * L' / K' + 2 * K₂ ∧
    #((univ : Finset (Fin K₂ × Fin K₂ × Fin L')).filter fun x =>
      p4d_grp K' hK' x = j ∧ x.2.1 = i) ≤ K₂ * L' / K' + 2 * K₂ := by
  refine ⟨(p4d_card_grp_fst hK' j i).trans (by omega), (p4d_card_grp_snd hK' j i).trans ?_⟩
  have := Nat.mul_div_le_mul_div_assoc K₂ L' K'
  rw [Nat.mul_add]
  omega

end CKLOT
