/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross12

/-!
# The plan from exact slices (CKLOT, proof of Lemma 2.7.5, second case)

`fc_plan_of_slicing`: see `FewCross12`. The systems are `(i, i', j)` with `j < N₁`; the matching
`t` of the slice `s = (i, i')` becomes the system `(i, i', π_s t)`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The plan.** -/
theorem fc_plan_of_slicing (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {K N₁ L : ℕ}
    {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 0 < K)
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (X : Finset (V × V))
    (hX : ∀ p, p ∈ X ↔ p.1 ∈ A₀ ∪ A ∧ p.2 ∈ B₀ ∪ B ∧ Gs.Adj p.1 p.2)
    (heN : #X ≤ 2 * (K * K * N₁)) (hLN : L ≤ N₁) (τ : V × V → Fin K × Fin K)
    (hsz : ∀ s, #(X.filter fun p => τ p = s) = Crit.sliceSize #X s)
    (hdg : ∀ s v, 2 * edgeDeg (X.filter fun p => τ p = s) v ≤ Crit.sliceSize #X s)
    (hnl : ∀ s, #((X.filter fun p => τ p = s).filter fun p =>
      ¬ (p.1 ∈ A₀ ∪ Acl s.1 ∧ p.2 ∈ B₀ ∪ Bcl s.2)) ≤ L) (d : V) :
    ∃ (E : Finset (Fin K × Fin K × Fin N₁)) (M : Fin K × Fin K × Fin N₁ → Bool → V × V),
      IsFCMatch Gs A A₀ B B₀ E M ∧
      (∀ a b, a ∈ A₀ ∪ A → b ∈ B₀ ∪ B → Gs.Adj a b → ∃ s ∈ E, ∃ c, M s c = (a, b)) ∧
      (∀ s ∈ E, (s.2.2 : ℕ) < N₁ - L → ∀ c,
        (M s c).1 ∈ A₀ ∪ Acl s.1 ∧ (M s c).2 ∈ B₀ ∪ Bcl s.2.1) ∧
      (∀ v ∈ A₀, ∀ i, ∑ i', edgeDeg (X.filter fun p => τ p = (i, i')) v ≤
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L) ∧
      (∀ v ∈ B₀, ∀ i', ∑ i, edgeDeg (X.filter fun p => τ p = (i, i')) v ≤
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L) := by
  classical
  set Y : Fin K × Fin K → Finset (V × V) := fun s => X.filter fun p => τ p = s with hYdef
  set ks : Fin K × Fin K → ℕ := fun s => Crit.sliceSize #X s / 2 with hks
  have hks2 : ∀ s, Crit.sliceSize #X s = 2 * ks s := fun s => by
    obtain ⟨r, hr⟩ := even_sliceSize (e := #X) s
    simp only [hks, hr]; omega
  have hksN : ∀ s, ks s ≤ N₁ := fun s => by
    have := sliceSize_le hK heN s; have := hks2 s; omega
  have hYmem : ∀ s, ∀ p ∈ Y s, p ∈ X ∧ τ p = s := fun s p hp => mem_filter.mp hp
  have hYST : ∀ s, ∀ p ∈ Y s, p.1 ∈ A₀ ∪ A ∧ p.2 ∈ B₀ ∪ B := fun s p hp =>
    ⟨((hX p).mp (hYmem s p hp).1).1, ((hX p).mp (hYmem s p hp).1).2.1⟩
  -- the matchings of every slice
  have hMs : ∀ s, ∃ Ms : Fin (ks s) → Bool → V × V, (∀ t c, Ms t c ∈ Y s) ∧
      (∀ t, (Ms t false).1 ≠ (Ms t true).1 ∧ (Ms t false).2 ≠ (Ms t true).2) ∧
      (∀ t c t' c', Ms t c = Ms t' c' → t = t' ∧ c = c') ∧ (∀ p ∈ Y s, ∃ t c, Ms t c = p) :=
    fun s => exists_twoMatchings_exact hST (ks s) (Y s) (hYST s) (by rw [hsz s, hks2 s])
      (fun v => by
        have h : 2 * edgeDeg (Y s) v ≤ 2 * ks s := by rw [← hks2 s]; exact hdg s v
        omega)
  choose Ms hMs1 hMs2 hMs3 hMs4 using hMs
  -- localized pairs
  set Loc : Fin K × Fin K → V × V → Prop := fun s p => p.1 ∈ A₀ ∪ Acl s.1 ∧ p.2 ∈ B₀ ∪ Bcl s.2
    with hLoc
  set bad : ∀ s, Finset (Fin (ks s)) := fun s => univ.filter fun t => ∃ c, ¬ Loc s (Ms s t c)
    with hbad
  have hbadc : ∀ s, #(bad s) ≤ L := by
    intro s
    refine le_trans ?_ (hnl s)
    choose! cb hcb using fun t (ht : t ∈ bad s) => (mem_filter.mp ht).2
    refine card_le_card_of_injOn (fun t => Ms s t (cb t)) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
    · exact mem_filter.mpr ⟨hMs1 s t _, hcb t ht⟩
    · exact (hMs3 s t _ t' _ h).1
  have hπ : ∀ s, ∃ π : Fin (ks s) → Fin N₁, Function.Injective π ∧
      ∀ t ∈ bad s, N₁ - L ≤ (π t : ℕ) := fun s =>
    exists_slot_map (bad s) (hksN s) (hbadc s) hLN
  choose π hπinj hπbad using hπ
  -- the systems
  set E : Finset (Fin K × Fin K × Fin N₁) :=
    univ.filter fun x => ∃ t, π (x.1, x.2.1) t = x.2.2 with hE
  set M : Fin K × Fin K × Fin N₁ → Bool → V × V := fun x =>
    if h : ∃ t, π (x.1, x.2.1) t = x.2.2 then Ms (x.1, x.2.1) h.choose else fun _ => (d, d)
    with hMdef
  have hMx : ∀ i i' t, M (i, i', π (i, i') t) = Ms (i, i') t := by
    intro i i' t
    have h : ∃ t', π (i, i') t' = π (i, i') t := ⟨t, rfl⟩
    simp only [hMdef, h, ↓reduceDIte]
    rw [hπinj (i, i') h.choose_spec]
  have hEx : ∀ x ∈ E, ∃ i i' t, x = (i, i', π (i, i') t) := by
    intro x hx
    obtain ⟨t, ht⟩ := (mem_filter.mp hx).2
    exact ⟨x.1, x.2.1, t, by rw [ht]⟩
  have hmemE : ∀ i i' t, (i, i', π (i, i') t) ∈ E := fun i i' t =>
    mem_filter.mpr ⟨mem_univ _, t, rfl⟩
  -- the vertices of a system
  have hverts : ∀ i i' t, fcVerts M E (i, i', π (i, i') t) =
      {(Ms (i, i') t false).1, (Ms (i, i') t false).2, (Ms (i, i') t true).1,
        (Ms (i, i') t true).2} := by
    intro i i' t
    simp only [fcVerts, hmemE i i' t, ↓reduceIte, hMx]
  refine ⟨E, M, ⟨fun x hx c => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy c c' h => ?_⟩, fun a b ha hb hab => ?_, fun x hx hlt c => ?_,
    fun v hv i => ?_, fun v hv i' => ?_⟩
  · obtain ⟨i, i', t, rfl⟩ := hEx x hx
    rw [hMx]
    have hp := hMs1 _ t c
    exact ⟨(hYST _ _ hp).1, (hYST _ _ hp).2, ((hX _).mp (hYmem _ _ hp).1).2.2⟩
  · obtain ⟨i, i', t, rfl⟩ := hEx x hx
    rw [hMx]; exact (hMs2 _ t).1
  · obtain ⟨i, i', t, rfl⟩ := hEx x hx
    rw [hMx]; exact (hMs2 _ t).2
  · obtain ⟨i, i', t, rfl⟩ := hEx x hx
    obtain ⟨j, j', t', rfl⟩ := hEx y hy
    rw [hMx, hMx] at h
    have h1 := (hYmem _ _ (hMs1 (i, i') t c)).2
    have h2 := (hYmem _ _ (hMs1 (j, j') t' c')).2
    rw [h] at h1
    have hss : (i, i') = (j, j') := h1.symm.trans h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hss
    obtain ⟨rfl, rfl⟩ := hMs3 (i, i') t c t' c' h
    exact ⟨rfl, rfl⟩
  · have hp : (a, b) ∈ X := (hX _).mpr ⟨ha, hb, hab⟩
    rcases hτab : τ (a, b) with ⟨i, i'⟩
    obtain ⟨t, c, htc⟩ := hMs4 (i, i') (a, b) (mem_filter.mpr ⟨hp, hτab⟩)
    exact ⟨_, hmemE i i' t, c, by rw [hMx, htc]⟩
  · obtain ⟨i, i', t, rfl⟩ := hEx x hx
    rw [hMx]
    by_contra hcon
    have hb : t ∈ bad (i, i') := mem_filter.mpr ⟨mem_univ _, c, hcon⟩
    have := hπbad _ t hb
    simp only at hlt
    omega
  -- balance
  all_goals
    -- per slice: the matchings at `v` are in localized systems or in the pool
    have hslice : ∀ s : Fin K × Fin K, edgeDeg (Y s) v ≤
        #(univ.filter fun x : Fin K × Fin K × Fin N₁ => (x.1 = s.1 ∧ x.2.1 = s.2) ∧
          ((x.2.2 : ℕ) < N₁ - L ∧ v ∈ fcVerts M E x)) + L := by
      intro s
      refine (edgeDeg_le_card_matchings hST (hYST s) (hMs2 s) (hMs4 s) v).trans ?_
      set Tv := univ.filter fun t : Fin (ks s) =>
        ∃ c, (Ms s t c).1 = v ∨ (Ms s t c).2 = v
      have hsplit : #Tv ≤ #(Tv.filter fun t => (π s t : ℕ) < N₁ - L) +
          #(Tv.filter fun t => ¬ (π s t : ℕ) < N₁ - L) :=
        (card_filter_add_card_filter_not _).ge
      refine hsplit.trans (add_le_add ?_ ?_)
      · obtain ⟨i₀, i₀'⟩ := s
        refine card_le_card_of_injOn (fun t => (i₀, i₀', π (i₀, i₀') t)) (fun t ht => ?_)
          (fun t _ t' _ h => hπinj (i₀, i₀') (by simpa using h))
        obtain ⟨ht1, ht2⟩ := mem_filter.mp ht
        obtain ⟨-, hv'⟩ := mem_filter.mp ht1
        refine mem_filter.mpr ⟨mem_univ _, ⟨rfl, rfl⟩, ht2, ?_⟩
        rw [hverts i₀ i₀' t]
        obtain ⟨c, hc | hc⟩ := hv' <;> cases c <;> simp [← hc]
      · have hpool : #((univ : Finset (Fin N₁)).filter fun j : Fin N₁ => ¬ (j : ℕ) < N₁ - L) = L := by
          have := card_filter_add_card_filter_not (s := (univ : Finset (Fin N₁)))
            (fun j : Fin N₁ => (j : ℕ) < N₁ - L)
          rw [card_filter_val_lt (Nat.sub_le N₁ L), card_univ, Fintype.card_fin] at this
          omega
        refine le_trans (card_le_card_of_injOn (π s)
          (t := (univ : Finset (Fin N₁)).filter fun j : Fin N₁ => ¬ (j : ℕ) < N₁ - L)
          (fun t ht => ?_) (fun t _ t' _ h => hπinj s h)) hpool.le
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_coe.mp ht)).2⟩
    first
    | -- the side `A₀`: sum over the second index
      calc ∑ i', edgeDeg (X.filter fun p => τ p = (i, i')) v
          ≤ ∑ i', (#(univ.filter fun x : Fin K × Fin K × Fin N₁ => (x.1 = i ∧ x.2.1 = i') ∧
              ((x.2.2 : ℕ) < N₁ - L ∧ v ∈ fcVerts M E x)) + L) :=
            sum_le_sum fun i' _ => hslice (i, i')
        _ = #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
              (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            congr 1
            rw [card_eq_sum_card_fiberwise (f := fun x : Fin K × Fin K × Fin N₁ => x.2.1)
              (t := univ) (fun _ _ => mem_univ _)]
            refine sum_congr rfl fun i' _ => ?_
            congr 1
            ext x
            simp only [mem_filter, mem_univ, true_and]
            tauto
    | -- the side `B₀`: sum over the first index
      calc ∑ i, edgeDeg (X.filter fun p => τ p = (i, i')) v
          ≤ ∑ i, (#(univ.filter fun x : Fin K × Fin K × Fin N₁ => (x.1 = i ∧ x.2.1 = i') ∧
              ((x.2.2 : ℕ) < N₁ - L ∧ v ∈ fcVerts M E x)) + L) :=
            sum_le_sum fun i _ => hslice (i, i')
        _ = #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
              (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            congr 1
            rw [card_eq_sum_card_fiberwise (f := fun x : Fin K × Fin K × Fin N₁ => x.1)
              (t := univ) (fun _ _ => mem_univ _)]
            refine sum_congr rfl fun i _ => ?_
            congr 1
            ext x
            simp only [mem_filter, mem_univ, true_and]
            tauto

end CKLOT
