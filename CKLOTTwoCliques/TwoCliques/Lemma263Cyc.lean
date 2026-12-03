/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj
public import CKLOTTwoCliques.TwoCliques.MergeCycles

/-!
# Cyclic lists for Lemma 2.6.3

Facts about the consecutive pairs `CycAdj L` of a cyclic list `L` without repetitions:

* `l263_cycAdj_mem`, `l263_cycAdj_ne`, `l263_card_cycAdj`: both ends lie on `L`, they are
  distinct, and every vertex of `L` has exactly two neighbours (if `|L| ≥ 3`);
* `l263_exists_two_cross`: if `L` meets a set `S` and its complement, two different consecutive
  pairs cross from `S` to its complement;
* `l263_exists_matchings`: an even cycle is the union of two disjoint perfect matchings (given as
  involutions `σ 0`, `σ 1` of the vertices of `L`).
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

section L263Cyc

variable {α : Type*}

theorem l263_cycAdj_mem {L : List α} {u v : α} (h : CycAdj L u v) : u ∈ L ∧ v ∈ L := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
    exact ⟨List.mem_iff_get.mpr ⟨_, rfl⟩, List.mem_iff_get.mpr ⟨_, rfl⟩⟩

theorem l263_cycAdj_rot (L : List α) (i : Fin L.length) :
    CycAdj L (L.get i) (L.get (finRotate _ i)) :=
  ⟨i, Or.inl ⟨rfl, rfl⟩⟩

theorem l263_cycAdj_symm (L : List α) (i : Fin L.length) :
    CycAdj L (L.get i) (L.get ((finRotate _).symm i)) :=
  ⟨(finRotate _).symm i, Or.inr ⟨rfl, by rw [Equiv.apply_symm_apply]⟩⟩

theorem l263_finRotate_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_finRotate] at h'
  have := i.isLt
  split_ifs at h' <;> omega

theorem l263_cycAdj_ne {L : List α} (hL : L.Nodup) (hlen : 2 ≤ L.length) {u v : α}
    (h : CycAdj L u v) : u ≠ v := by
  have hinj := List.nodup_iff_injective_get.mp hL
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · intro h; exact l263_finRotate_ne hlen i (hinj h).symm
  · intro h; exact l263_finRotate_ne hlen i (hinj h)

theorem l263_cycAdj_cases {L : List α} (hL : L.Nodup) {i : Fin L.length} {w : α}
    (h : CycAdj L (L.get i) w) :
    w = L.get (finRotate _ i) ∨ w = L.get ((finRotate _).symm i) := by
  have hinj := List.nodup_iff_injective_get.mp hL
  obtain ⟨j, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩ := h
  · left; rw [hinj h1]
  · right
    have h3 := hinj h2
    rw [← h3, Equiv.symm_apply_apply]

theorem l263_card_cycAdj_le [Fintype α] {L : List α} (hL : L.Nodup) (v : α) :
    #(univ.filter (CycAdj L v)) ≤ 2 := by
  by_cases hv : v ∈ L
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    calc #(univ.filter (CycAdj L (L.get i)))
        ≤ #({L.get (finRotate _ i), L.get ((finRotate _).symm i)} : Finset α) := by
          refine card_le_card fun w hw => ?_
          rw [mem_filter] at hw
          rcases l263_cycAdj_cases hL hw.2 with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_singleton_self _)
      _ ≤ 2 := card_le_two
  · rw [filter_eq_empty_iff.mpr fun w _ h => hv (l263_cycAdj_mem h).1]
    simp

theorem l263_card_cycAdj [Fintype α] {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length) {v : α}
    (hv : v ∈ L) : #(univ.filter (CycAdj L v)) = 2 := by
  refine le_antisymm (l263_card_cycAdj_le hL v) ?_
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_cycAdj hL hlen hv
  calc 2 = #({a, b} : Finset α) := (card_pair hab).symm
    _ ≤ _ := card_le_card fun w hw => by
        rw [mem_insert, mem_singleton] at hw
        rw [mem_filter]
        rcases hw with rfl | rfl
        · exact ⟨mem_univ _, ha⟩
        · exact ⟨mem_univ _, hb⟩

/-- A predicate on a cycle that holds somewhere and fails somewhere switches off somewhere. -/
theorem l263_exists_down {m : ℕ} (P : Fin m → Prop) {i₀ j₀ : Fin m} (h0 : P i₀) (h1 : ¬ P j₀) :
    ∃ i, P i ∧ ¬ P (finRotate m i) := by
  cases m with
  | zero => exact i₀.elim0
  | succ n =>
    by_contra hcon
    push_neg at hcon
    have hall : ∀ k : ℕ, P ((fun x : Fin (n + 1) => x + 1)^[k] i₀) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have := hcon _ ih
        rwa [finRotate_succ_apply] at this
    obtain ⟨k, hk⟩ := exists_iterate_add_one i₀ j₀
    exact h1 (hk ▸ hall k)

/-- **Two crossings.** A cycle meeting `S` and its complement has two different consecutive pairs
from `S` to its complement. -/
theorem l263_exists_two_cross {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length) (S : α → Prop)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hSa : S a) (hSb : ¬ S b) :
    ∃ x y x' y', S x ∧ ¬ S y ∧ S x' ∧ ¬ S y' ∧ CycAdj L x y ∧ CycAdj L x' y' ∧
      (x ≠ x' ∨ y ≠ y') := by
  obtain ⟨ia, rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨ib, rfl⟩ := List.mem_iff_get.mp hb
  obtain ⟨i, hi1, hi2⟩ := l263_exists_down (fun j => S (L.get j)) hSa hSb
  obtain ⟨j, hj1, hj2⟩ := l263_exists_down (fun j => ¬ S (L.get j)) hSb (not_not.mpr hSa)
  refine ⟨L.get i, L.get (finRotate _ i), L.get (finRotate _ j), L.get j, hi1, hi2,
    not_not.mp hj2, hj1, l263_cycAdj_rot L i, ⟨j, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  by_contra hc
  push_neg at hc
  have hinj := List.nodup_iff_injective_get.mp hL
  have e1 := hinj hc.1
  have e2 := hinj hc.2
  apply finRotate_finRotate_ne hlen j
  rw [← e1]
  exact e2

/-- The partner of `i` in the `c`-th perfect matching of an even cycle. -/
def l263_partner {m : ℕ} (c : ℕ) (i : Fin m) : Fin m :=
  if ((i : ℕ) + c) % 2 = 0 then finRotate m i else (finRotate m).symm i

theorem l263_val_symm {m : ℕ} (i : Fin m) :
    (((finRotate m).symm i : Fin m) : ℕ) = if (i : ℕ) = 0 then m - 1 else (i : ℕ) - 1 := by
  have h := val_finRotate ((finRotate m).symm i)
  rw [Equiv.apply_symm_apply] at h
  have := ((finRotate m).symm i).isLt
  split_ifs at h ⊢ <;> omega

theorem l263_partner_partner {m : ℕ} (hm : Even m) (c : ℕ) (i : Fin m) :
    l263_partner c (l263_partner c i) = i := by
  obtain ⟨k, hk⟩ := hm
  have hi := i.isLt
  unfold l263_partner
  by_cases h : ((i : ℕ) + c) % 2 = 0
  · rw [if_pos h]
    have hv := val_finRotate i
    have h' : ¬ (((finRotate m i : Fin m) : ℕ) + c) % 2 = 0 := by
      rw [hv]; split_ifs <;> omega
    rw [if_neg h', Equiv.symm_apply_apply]
  · rw [if_neg h]
    have hv := l263_val_symm i
    have h' : ((((finRotate m).symm i : Fin m) : ℕ) + c) % 2 = 0 := by
      rw [hv]; split_ifs <;> omega
    rw [if_pos h', Equiv.apply_symm_apply]

theorem l263_partner_ne {m : ℕ} (hm : 3 ≤ m) (c : ℕ) (i : Fin m) : l263_partner c i ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  have hi := i.isLt
  have h1 := val_finRotate i
  have h2 := l263_val_symm i
  unfold l263_partner at h'
  by_cases hc : ((i : ℕ) + c) % 2 = 0
  · rw [if_pos hc] at h'
    rw [h'] at h1
    split_ifs at h1 <;> omega
  · rw [if_neg hc] at h'
    rw [h'] at h2
    split_ifs at h2 <;> omega

theorem l263_rot_ne_symm {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : finRotate m i ≠ (finRotate m).symm i := by
  intro h
  have h' := congrArg Fin.val h
  have hi := i.isLt
  have h1 := val_finRotate i
  have h2 := l263_val_symm i
  rw [h', h2] at h1
  split_ifs at h1 <;> omega

theorem l263_partner_cases {m : ℕ} (i : Fin m) :
    (l263_partner 0 i = finRotate m i ∧ l263_partner 1 i = (finRotate m).symm i) ∨
      (l263_partner 0 i = (finRotate m).symm i ∧ l263_partner 1 i = finRotate m i) := by
  unfold l263_partner
  by_cases h : (i : ℕ) % 2 = 0
  · left
    rw [if_pos (by omega), if_neg (by omega)]
    exact ⟨rfl, rfl⟩
  · right
    rw [if_neg (by omega), if_pos (by omega)]
    exact ⟨rfl, rfl⟩

/-- **An even cycle is the union of two perfect matchings.** -/
theorem l263_exists_matchings {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length)
    (hev : Even L.length) :
    ∃ σ : ℕ → α → α, (∀ c, ∀ v ∈ L, σ c v ∈ L ∧ σ c (σ c v) = v ∧ σ c v ≠ v) ∧
      (∀ v ∈ L, σ 0 v ≠ σ 1 v) ∧ (∀ v ∈ L, ∀ w, CycAdj L v w ↔ σ 0 v = w ∨ σ 1 v = w) := by
  have hinj := List.nodup_iff_injective_get.mp hL
  have hidx : ∀ (i : Fin L.length) (h : L.get i ∈ L), (List.mem_iff_get.mp h).choose = i :=
    fun i h => hinj (List.mem_iff_get.mp h).choose_spec
  let σ : ℕ → α → α := fun c v =>
    if h : v ∈ L then L.get (l263_partner c (List.mem_iff_get.mp h).choose) else v
  have hσ : ∀ c (i : Fin L.length), σ c (L.get i) = L.get (l263_partner c i) := by
    intro c i
    have h : L.get i ∈ L := List.mem_iff_get.mpr ⟨i, rfl⟩
    show (if h : L.get i ∈ L then L.get (l263_partner c (List.mem_iff_get.mp h).choose)
      else L.get i) = _
    rw [dif_pos h, hidx i h]
  refine ⟨σ, fun c v hv => ?_, fun v hv => ?_, fun v hv w => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [hσ, hσ, l263_partner_partner hev]
    refine ⟨List.mem_iff_get.mpr ⟨_, rfl⟩, rfl, fun h => l263_partner_ne hlen c i (hinj h)⟩
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [hσ, hσ]
    intro h
    have h' := hinj h
    rcases l263_partner_cases i with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at h'; exact l263_rot_ne_symm hlen i h'
    · rw [h0, h1] at h'; exact l263_rot_ne_symm hlen i h'.symm
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    rw [hσ, hσ]
    constructor
    · intro h
      rcases l263_cycAdj_cases hL h with rfl | rfl <;>
        rcases l263_partner_cases i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
    · rintro (rfl | rfl)
      · rcases l263_partner_cases i with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0]
        · exact l263_cycAdj_rot L i
        · exact l263_cycAdj_symm L i
      · rcases l263_partner_cases i with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
        · exact l263_cycAdj_symm L i
        · exact l263_cycAdj_rot L i

end L263Cyc

end CKLOT
