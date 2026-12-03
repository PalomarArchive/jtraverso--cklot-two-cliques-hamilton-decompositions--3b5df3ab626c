/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Critical
public import GalvinMultigraph.Local.Konig

/-!
# Exact decompositions into matchings of size two (CKLOT, Proposition 1.4.5, bipartite case)

A bipartite graph between disjoint sets `S`, `T` is given by a set `Y` of ordered pairs from `S`
to `T`, with degrees `edgeDeg Y v`.

* `exists_twoMatching_step`: if `|Y| = 2(m + 1)` and `Δ(Y) ≤ m + 1`, then `Y` contains a matching
  `{p, q}` of size two such that `Δ(Y - p - q) ≤ m` (a colour class of size at least two of a
  Kőnig colouring with `m + 1` colours meets every vertex of degree `m + 1`);
* `exists_twoMatchings_exact`: if `|Y| = 2k` and `Δ(Y) ≤ k`, then `Y` decomposes into exactly
  `k` matchings of size two (Proposition 1.4.5 of the memoir applied with `χ'(Y) = Δ(Y)`, as used
  in §3.4).
-/

@[expose] public section

namespace CKLOT

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem edgeDeg_eq_left {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) {u : V} (hu : u ∈ S) :
    edgeDeg Y u = #(Y.filter fun p => p.1 = u) := by
  unfold edgeDeg
  congr 1
  refine filter_congr fun p hp => ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
  exact absurd (h' ▸ (hY p hp).2) (disjoint_left.mp hST hu)

omit [Fintype V] in
theorem edgeDeg_eq_right {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) {u : V} (hu : u ∈ T) :
    edgeDeg Y u = #(Y.filter fun p => p.2 = u) := by
  unfold edgeDeg
  congr 1
  refine filter_congr fun p hp => ⟨fun h => h.elim (fun h' => ?_) id, Or.inr⟩
  exact absurd (h' ▸ (hY p hp).1) (disjoint_left.mp hST.symm hu)

omit [Fintype V] in
/-- Two vertices of full degree on one side carry all the pairs. -/
theorem fst_mem_of_two_full {Y : Finset (V × V)} {m : ℕ} (hcard : #Y = 2 * m) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (h₁ : m ≤ #(Y.filter fun p => p.1 = u₁))
    (h₂ : m ≤ #(Y.filter fun p => p.1 = u₂)) : ∀ p ∈ Y, p.1 = u₁ ∨ p.1 = u₂ := by
  intro p hp
  by_contra hc
  push Not at hc
  have hdisj : Disjoint (Y.filter fun p => p.1 = u₁) (Y.filter fun p => p.1 = u₂) :=
    disjoint_filter.mpr fun q _ h h' => hne (h.symm.trans h')
  have hsub : (Y.filter fun p => p.1 = u₁) ∪ (Y.filter fun p => p.1 = u₂) ⊆ Y.erase p := by
    intro q hq
    rcases mem_union.mp hq with hq | hq <;> rw [mem_filter] at hq <;>
      refine mem_erase.mpr ⟨fun h => ?_, hq.1⟩ <;> subst h
    · exact hc.1 hq.2
    · exact hc.2 hq.2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hp] at this
  have := card_pos.mpr ⟨p, hp⟩
  omega

omit [Fintype V] in
theorem snd_mem_of_two_full {Y : Finset (V × V)} {m : ℕ} (hcard : #Y = 2 * m) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (h₁ : m ≤ #(Y.filter fun p => p.2 = u₁))
    (h₂ : m ≤ #(Y.filter fun p => p.2 = u₂)) : ∀ p ∈ Y, p.2 = u₁ ∨ p.2 = u₂ := by
  intro p hp
  by_contra hc
  push Not at hc
  have hdisj : Disjoint (Y.filter fun p => p.2 = u₁) (Y.filter fun p => p.2 = u₂) :=
    disjoint_filter.mpr fun q _ h h' => hne (h.symm.trans h')
  have hsub : (Y.filter fun p => p.2 = u₁) ∪ (Y.filter fun p => p.2 = u₂) ⊆ Y.erase p := by
    intro q hq
    rcases mem_union.mp hq with hq | hq <;> rw [mem_filter] at hq <;>
      refine mem_erase.mpr ⟨fun h => ?_, hq.1⟩ <;> subst h
    · exact hc.1 hq.2
    · exact hc.2 hq.2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hp] at this
  have := card_pos.mpr ⟨p, hp⟩
  omega

omit [Fintype V] in
/-- A matching whose first coordinates lie in a two-element set has at most two pairs. -/
theorem card_le_two_of_fst {C : Finset (V × V)} (hC : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1)
    {u₁ u₂ : V} (h : ∀ p ∈ C, p.1 = u₁ ∨ p.1 = u₂) : #C ≤ 2 := by
  have hinj : Set.InjOn Prod.fst (C : Set (V × V)) := fun p hp q hq hpq => by
    by_contra hne; exact hC p hp q hq hne hpq
  calc #C = #(C.image Prod.fst) := (card_image_of_injOn hinj).symm
    _ ≤ #({u₁, u₂} : Finset V) := card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        rcases h p hp with h | h <;> simp [h]
    _ ≤ 2 := card_le_two

omit [Fintype V] in
theorem card_le_two_of_snd {C : Finset (V × V)} (hC : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.2 ≠ q.2)
    {u₁ u₂ : V} (h : ∀ p ∈ C, p.2 = u₁ ∨ p.2 = u₂) : #C ≤ 2 := by
  have hinj : Set.InjOn Prod.snd (C : Set (V × V)) := fun p hp q hq hpq => by
    by_contra hne; exact hC p hp q hq hne hpq
  calc #C = #(C.image Prod.snd) := (card_image_of_injOn hinj).symm
    _ ≤ #({u₁, u₂} : Finset V) := card_le_card fun x hx => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        rcases h p hp with h | h <;> simp [h]
    _ ≤ 2 := card_le_two

/-- **One step.** If `|Y| = 2(m + 1)` and `Δ(Y) ≤ m + 1`, then `Y` contains two disjoint pairs
`p`, `q` such that `Δ(Y - p - q) ≤ m`. -/
theorem exists_twoMatching_step {S T : Finset V} (hST : Disjoint S T) {Y : Finset (V × V)}
    (hY : ∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) {m : ℕ} (hcard : #Y = 2 * (m + 1))
    (hdeg : ∀ v, edgeDeg Y v ≤ m + 1) :
    ∃ p ∈ Y, ∃ q ∈ Y, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ ∀ v, edgeDeg (Y \ {p, q}) v ≤ m := by
  classical
  -- a Kőnig colouring with `m + 1` colours
  have hL : ∀ u, GalvinMultigraph.Local.degLOn Prod.fst Y u ≤ m + 1 := fun u => by
    unfold GalvinMultigraph.Local.degLOn
    exact (card_le_card fun p hp => by
      rw [mem_filter] at hp ⊢; exact ⟨hp.1, Or.inl hp.2⟩).trans (hdeg u)
  have hR : ∀ u, GalvinMultigraph.Local.degROn Prod.snd Y u ≤ m + 1 := fun u => by
    unfold GalvinMultigraph.Local.degROn
    exact (card_le_card fun p hp => by
      rw [mem_filter] at hp ⊢; exact ⟨hp.1, Or.inr hp.2⟩).trans (hdeg u)
  obtain ⟨φ, hφlt, hφ⟩ := GalvinMultigraph.Local.konig_multigraph Prod.fst Prod.snd Y (m + 1) hL hR
  -- a colour class with at least two pairs
  have hsum : #Y = ∑ c ∈ range (m + 1), #(Y.filter fun p => φ p = c) :=
    card_eq_sum_card_fiberwise fun p hp => mem_range.mpr (hφlt p hp)
  obtain ⟨c, hc, hc2⟩ : ∃ c ∈ range (m + 1), 2 ≤ #(Y.filter fun p => φ p = c) := by
    by_contra hcon
    push Not at hcon
    have : ∑ c ∈ range (m + 1), #(Y.filter fun p => φ p = c) ≤ ∑ _c ∈ range (m + 1), 1 :=
      sum_le_sum fun c hc => Nat.le_of_lt_succ (hcon c hc)
    rw [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega
  set C := Y.filter fun p => φ p = c with hCdef
  have hCY : C ⊆ Y := filter_subset _ _
  -- the class is a matching
  have hCm : ∀ p ∈ C, ∀ q ∈ C, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq hpq
    rw [hCdef, mem_filter] at hp hq
    exact ⟨fun h => hφ p hp.1 q hq.1 hpq (Or.inl h) (hp.2.trans hq.2.symm),
      fun h => hφ p hp.1 q hq.1 hpq (Or.inr h) (hp.2.trans hq.2.symm)⟩
  -- every vertex of full degree lies on the class
  have hfull : ∀ v, edgeDeg Y v = m + 1 → ∃ p ∈ C, p.1 = v ∨ p.2 = v := by
    intro v hv
    set Yv := Y.filter fun p => p.1 = v ∨ p.2 = v with hYv
    have hinj : Set.InjOn φ (Yv : Set (V × V)) := by
      intro p hp q hq hpq
      by_contra hne
      simp only [hYv, coe_filter, Set.mem_ofPred_eq] at hp hq
      refine hφ p hp.1 q hq.1 hne ?_ hpq
      rcases hp.2 with h1 | h1 <;> rcases hq.2 with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact absurd (h1 ▸ (hY p hp.1).1) (disjoint_left.mp hST.symm (h2 ▸ (hY q hq.1).2))
      · exact absurd (h2 ▸ (hY q hq.1).1) (disjoint_left.mp hST.symm (h1 ▸ (hY p hp.1).2))
      · exact Or.inr (h1.trans h2.symm)
    have himg : Yv.image φ = range (m + 1) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (hφlt p (mem_filter.mp hp).1)
      · rw [card_image_of_injOn hinj, card_range]
        exact hv.symm.le
    obtain ⟨p, hp, hpc⟩ := mem_image.mp (himg ▸ hc : c ∈ Yv.image φ)
    rw [hYv, mem_filter] at hp
    exact ⟨p, mem_filter.mpr ⟨hp.1, hpc⟩, hp.2⟩
  -- the pairs of the class at full vertices: at most two of them
  set Fv := univ.filter fun v => edgeDeg Y v = m + 1 with hFv
  set Z := C.filter fun p => p.1 ∈ Fv ∨ p.2 ∈ Fv with hZ
  have hZ2 : #Z ≤ 2 := by
    by_cases hS2 : ∃ u₁ u₂, u₁ ≠ u₂ ∧ u₁ ∈ S ∧ u₂ ∈ S ∧ edgeDeg Y u₁ = m + 1 ∧
        edgeDeg Y u₂ = m + 1
    · obtain ⟨u₁, u₂, hne, h1S, h2S, h1, h2⟩ := hS2
      rw [edgeDeg_eq_left hST hY h1S] at h1
      rw [edgeDeg_eq_left hST hY h2S] at h2
      have hall := fst_mem_of_two_full hcard hne h1.ge h2.ge
      exact (card_le_card (filter_subset _ _)).trans
        (card_le_two_of_fst (fun p hp q hq h => (hCm p hp q hq h).1) fun p hp => hall p (hCY hp))
    by_cases hT2 : ∃ u₁ u₂, u₁ ≠ u₂ ∧ u₁ ∈ T ∧ u₂ ∈ T ∧ edgeDeg Y u₁ = m + 1 ∧
        edgeDeg Y u₂ = m + 1
    · obtain ⟨u₁, u₂, hne, h1T, h2T, h1, h2⟩ := hT2
      rw [edgeDeg_eq_right hST hY h1T] at h1
      rw [edgeDeg_eq_right hST hY h2T] at h2
      have hall := snd_mem_of_two_full hcard hne h1.ge h2.ge
      exact (card_le_card (filter_subset _ _)).trans
        (card_le_two_of_snd (fun p hp q hq h => (hCm p hp q hq h).2) fun p hp => hall p (hCY hp))
    push Not at hS2 hT2
    -- at most one full vertex on each side
    have hFS : #(Fv.filter (· ∈ S)) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [hFv, mem_filter, mem_univ, true_and] at ha hb
      by_contra hab
      exact hS2 a b hab ha.2 hb.2 ha.1 hb.1
    have hFT : #(Fv.filter (· ∈ T)) ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [hFv, mem_filter, mem_univ, true_and] at ha hb
      by_contra hab
      exact hT2 a b hab ha.2 hb.2 ha.1 hb.1
    set f : V × V → V := fun p => if p.1 ∈ Fv then p.1 else p.2 with hf
    have hfmem : ∀ p ∈ Z, f p ∈ Fv.filter (· ∈ S) ∪ Fv.filter (· ∈ T) := by
      intro p hp
      rw [hZ, mem_filter] at hp
      have hpY := (hY p (hCY hp.1))
      simp only [hf]
      split_ifs with h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hpY.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hp.2.resolve_left h, hpY.2⟩)
    have hfinj : Set.InjOn f (Z : Set (V × V)) := by
      intro p hp q hq hpq
      simp only [hZ, coe_filter, Set.mem_ofPred_eq] at hp hq
      by_contra hne
      obtain ⟨h1, h2⟩ := hCm p hp.1 q hq.1 hne
      have hpY := hY p (hCY hp.1)
      have hqY := hY q (hCY hq.1)
      simp only [hf] at hpq
      split_ifs at hpq with ha hb hb
      · exact h1 hpq
      · exact disjoint_left.mp hST (hpq ▸ hpY.1) hqY.2
      · exact disjoint_left.mp hST (hpq ▸ hqY.1) hpY.2
      · exact h2 hpq
    calc #Z = #(Z.image f) := (card_image_of_injOn hfinj).symm
      _ ≤ #(Fv.filter (· ∈ S) ∪ Fv.filter (· ∈ T)) := card_le_card fun x hx => by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact hfmem p hp
      _ ≤ #(Fv.filter (· ∈ S)) + #(Fv.filter (· ∈ T)) := card_union_le _ _
      _ ≤ 2 := by omega
  obtain ⟨Q, hZQ, hQC, hQ2⟩ := exists_subsuperset_card_eq (filter_subset _ C) hZ2 hc2
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hQ2
  have hp : p ∈ C := hQC (mem_insert_self _ _)
  have hq : q ∈ C := hQC (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨h1, h2⟩ := hCm p hp q hq hpq
  refine ⟨p, hCY hp, q, hCY hq, h1, h2, fun v => ?_⟩
  by_cases hv : edgeDeg Y v = m + 1
  · obtain ⟨e, he, hev⟩ := hfull v hv
    have heZ : e ∈ ({p, q} : Finset (V × V)) :=
      hZQ (mem_filter.mpr ⟨he, by
        rcases hev with h | h
        · exact Or.inl (by rw [hFv, mem_filter]; exact ⟨mem_univ _, h ▸ hv⟩)
        · exact Or.inr (by rw [hFv, mem_filter]; exact ⟨mem_univ _, h ▸ hv⟩)⟩)
    have hsub : (Y \ {p, q}).filter (fun p => p.1 = v ∨ p.2 = v) ⊆
        (Y.filter fun p => p.1 = v ∨ p.2 = v).erase e := by
      intro x hx
      rw [mem_filter, mem_sdiff] at hx
      refine mem_erase.mpr ⟨fun h => hx.1.2 (h ▸ heZ), mem_filter.mpr ⟨hx.1.1, hx.2⟩⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hCY he, hev⟩)] at this
    have hv' : #(Y.filter fun p => p.1 = v ∨ p.2 = v) = m + 1 := hv
    show #((Y \ {p, q}).filter fun p => p.1 = v ∨ p.2 = v) ≤ m
    omega
  · exact (edgeDeg_mono sdiff_subset v).trans (Nat.le_of_lt_succ (lt_of_le_of_ne (hdeg v) hv))

/-- **Proposition 1.4.5 (bipartite case, `χ' = Δ`).** If `|Y| = 2k` and `Δ(Y) ≤ k`, then `Y`
decomposes into `k` matchings `{M t false, M t true}` of size two. -/
theorem exists_twoMatchings_exact {S T : Finset V} (hST : Disjoint S T) :
    ∀ (k : ℕ) (Y : Finset (V × V)), (∀ p ∈ Y, p.1 ∈ S ∧ p.2 ∈ T) → #Y = 2 * k →
      (∀ v, edgeDeg Y v ≤ k) →
      ∃ M : Fin k → Bool → V × V, (∀ t c, M t c ∈ Y) ∧
        (∀ t, (M t false).1 ≠ (M t true).1 ∧ (M t false).2 ≠ (M t true).2) ∧
        (∀ t c t' c', M t c = M t' c' → t = t' ∧ c = c') ∧ (∀ p ∈ Y, ∃ t c, M t c = p) := by
  intro k
  induction k with
  | zero =>
    intro Y _ hcard _
    have hY0 : Y = ∅ := card_eq_zero.mp (by omega)
    subst hY0
    exact ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun t => Fin.elim0 t, fun p hp => absurd hp (notMem_empty p)⟩
  | succ m ih =>
    intro Y hY hcard hdeg
    obtain ⟨p, hp, q, hq, h1, h2, hdeg'⟩ := exists_twoMatching_step hST hY hcard hdeg
    have hpq : p ≠ q := fun h => h1 (h ▸ rfl)
    have hsub : ({p, q} : Finset (V × V)) ⊆ Y := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [mem_singleton.mp hx]; exact hq
    have hcard' : #(Y \ {p, q}) = 2 * m := by
      rw [card_sdiff_of_subset hsub, card_pair hpq, hcard]
      omega
    obtain ⟨M, hM1, hM2, hM3, hM4⟩ := ih (Y \ {p, q}) (fun x hx => hY x (mem_sdiff.mp hx).1)
      hcard' hdeg'
    let P : Bool → V × V := fun c => if c then q else p
    refine ⟨Fin.cons P M, ?_, ?_, ?_, ?_⟩
    · intro t c
      refine Fin.cases ?_ (fun t => ?_) t
      · cases c
        · exact hp
        · exact hq
      · exact (mem_sdiff.mp (hM1 t c)).1
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · exact ⟨h1, h2⟩
      · exact hM2 t
    · have hPM : ∀ c t c', P c ≠ M t c' := by
        intro c t c' h
        have := (mem_sdiff.mp (hM1 t c')).2
        apply this
        cases c
        · rw [← h]; exact mem_insert_self _ _
        · rw [← h]; exact mem_insert_of_mem (mem_singleton_self _)
      intro t c t' c'
      refine Fin.cases ?_ (fun t => ?_) t <;> refine Fin.cases ?_ (fun t' => ?_) t' <;> intro h
      · simp only [Fin.cons_zero] at h
        refine ⟨rfl, ?_⟩
        cases c <;> cases c'
        · rfl
        · exact absurd h hpq
        · exact absurd h.symm hpq
        · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact absurd h (hPM c t' c')
      · simp only [Fin.cons_zero, Fin.cons_succ] at h
        exact absurd h.symm (hPM c' t c)
      · simp only [Fin.cons_succ] at h
        obtain ⟨rfl, rfl⟩ := hM3 t c t' c' h
        exact ⟨rfl, rfl⟩
    · intro x hx
      by_cases hxpq : x ∈ ({p, q} : Finset (V × V))
      · rcases mem_insert.mp hxpq with rfl | hx'
        · exact ⟨0, false, rfl⟩
        · rw [mem_singleton.mp hx']; exact ⟨0, true, rfl⟩
      · obtain ⟨t, c, htc⟩ := hM4 x (mem_sdiff.mpr ⟨hx, hxpq⟩)
        exact ⟨t.succ, c, by simpa using htc⟩

end CKLOT
