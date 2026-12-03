/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.Pairs

@[expose] public section

/-!
# Lemma 2.6.1: choosing the two `AB`-edges of every Hamilton exceptional system candidate

The cross edges are an abstract set `E` of ordered pairs (first entry in `S = A'`, second in
`T = B'`). For `s < N` we choose `f_s, f'_s ∈ E`, all `2N` distinct, such that the component
`U_s = {a, b, mate a, mate b}` of `f_s = (a, b)` in `M_s + f_s` avoids `w₁` and both ends of `f'_s`,
and

* (2) if `d(w₁) ≥ 2N` then `w₁` is an endpoint of `f'_s`;
* (3) if `d(w₂) ≥ 2N` then `w₂` is an endpoint of `f_s`, unless `s = 0` and `w₁w₂ ∈ M_0`.

This is the edge selection in the proof of Lemma 2.6.1 (Case 1) of the memoir; the counting
needs `e(E) ≥ D - 1`, `Δ ≤ D/2`, `D ≥ 10N` and `N ≥ 8`.
-/

namespace CKLOT

open Finset

variable {V : Type*} [DecidableEq V]

/-- `p` has `v` as an endpoint. -/
def Touches (p : V × V) (v : V) : Prop := p.1 = v ∨ p.2 = v

instance (p : V × V) (v : V) : Decidable (Touches p v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The component `{a, b, mate a, mate b}` of `f = (a, b)` in `M + f`. -/
def comp (m : V → V) (p : V × V) : Finset V := {p.1, p.2, m p.1, m p.2}

/-- The degree of `v` in the set of cross edges `E`. -/
def edeg (E : Finset (V × V)) (v : V) : ℕ := #(E.filter fun p => Touches p v)

/-- The edges chosen before step `s`. -/
def usedE (f : ℕ → (V × V) × (V × V)) (s : ℕ) : Finset (V × V) :=
  (range s).biUnion fun j => {(f j).1, (f j).2}

theorem card_usedE_le (f : ℕ → (V × V) × (V × V)) (s : ℕ) : #(usedE f s) ≤ 2 * s := by
  unfold usedE
  refine (card_biUnion_le).trans ?_
  calc ∑ j ∈ range s, #({(f j).1, (f j).2} : Finset (V × V)) ≤ ∑ _j ∈ range s, 2 :=
        sum_le_sum fun j _ => card_le_two
    _ = 2 * s := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

theorem mem_usedE {f : ℕ → (V × V) × (V × V)} {s : ℕ} {p : V × V} :
    p ∈ usedE f s ↔ ∃ j < s, p = (f j).1 ∨ p = (f j).2 := by
  simp only [usedE, mem_biUnion, mem_range, mem_insert, mem_singleton]

/-- Edges of `E` touching two distinct vertices: at most two (the two orientations). -/
theorem card_touch_two_le (E : Finset (V × V)) {v w : V} (hvw : v ≠ w) :
    #(E.filter fun p => Touches p v ∧ Touches p w) ≤ 2 := by
  have h : (E.filter fun p => Touches p v ∧ Touches p w) ⊆ ({(v, w), (w, v)} : Finset (V × V)) := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    simp only [Touches] at hp'
    simp only [mem_insert, mem_singleton]
    obtain ⟨h1 | h1, h2 | h2⟩ := hp'
    · exact absurd (h1.symm.trans h2) hvw
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h2 h1)
    · exact absurd (h1.symm.trans h2) hvw
  exact (card_le_card h).trans card_le_two

/-- The properties of the choice at step `s`. -/
structure GoodChoice (E : Finset (V × V)) (mate : ℕ → V → V) (w₁ w₂ : V) (N : ℕ)
    (f : ℕ → (V × V) × (V × V)) (s : ℕ) : Prop where
  mem₁ : (f s).1 ∈ E ∧ (f s).1 ∉ usedE f s
  mem₂ : (f s).2 ∈ E ∧ (f s).2 ∉ usedE f s
  sep₁ : (f s).2.1 ∉ comp (mate s) (f s).1
  sep₂ : (f s).2.2 ∉ comp (mate s) (f s).1
  w₁_out : w₁ ∉ comp (mate s) (f s).1
  prop₂ : 2 * N ≤ edeg E w₁ → Touches (f s).2 w₁
  prop₃ : 2 * N ≤ edeg E w₂ → (s ≠ 0 ∨ mate 0 w₁ ≠ w₂) → Touches (f s).1 w₂

/-- `x ∈ comp m p` -/
theorem mem_comp {m : V → V} {p : V × V} {x : V} :
    x ∈ comp m p ↔ x = p.1 ∨ x = p.2 ∨ x = m p.1 ∨ x = m p.2 := by
  simp only [comp, mem_insert, mem_singleton]

/-- If `w ∉ comp m p` (with `m` an involution) then `p` touches neither `w` nor `m w`. -/
theorem not_touch_of_notMem_comp {m : V → V} (hm : ∀ v, m (m v) = v) {p : V × V} {w : V}
    (h : w ∉ comp m p) : ¬ Touches p w ∧ ¬ Touches p (m w) := by
  rw [mem_comp] at h
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · rcases h' with h' | h'
    · exact h (Or.inl h'.symm)
    · exact h (Or.inr (Or.inl h'.symm))
  · rcases h' with h' | h'
    · exact h (Or.inr (Or.inr (Or.inl (by rw [h', hm]))))
    · exact h (Or.inr (Or.inr (Or.inr (by rw [h', hm]))))

theorem notMem_comp_of_not_touch {m : V → V} (hm : ∀ v, m (m v) = v) {p : V × V} {w : V}
    (h1 : ¬ Touches p w) (h2 : ¬ Touches p (m w)) : w ∉ comp m p := by
  rw [mem_comp]
  rintro (h | h | h | h)
  · exact h1 (Or.inl h.symm)
  · exact h1 (Or.inr h.symm)
  · exact h2 (Or.inl (by rw [h, hm]))
  · exact h2 (Or.inr (by rw [h, hm]))

theorem card_comp_le (m : V → V) (p : V × V) : #(comp m p) ≤ 4 := by
  unfold comp
  refine (card_insert_le _ _).trans ?_
  have := card_insert_le p.2 ({m p.1, m p.2} : Finset V)
  have := card_le_two (a := m p.1) (b := m p.2)
  omega

theorem usedE_congr {f g : ℕ → (V × V) × (V × V)} {s : ℕ} (h : ∀ j < s, g j = f j) :
    usedE g s = usedE f s := by
  unfold usedE
  exact biUnion_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]

theorem card_filter_sdiff_ge (E U : Finset (V × V)) (P : V × V → Prop) [DecidablePred P] :
    #(E.filter P) ≤ #((E \ U).filter P) + #(U.filter P) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  rw [mem_filter] at hp
  rw [mem_union, mem_filter, mem_filter, mem_sdiff]
  by_cases hU : p ∈ U
  · exact Or.inr ⟨hU, hp.2⟩
  · exact Or.inl ⟨⟨hp.1, hU⟩, hp.2⟩

theorem card_sdiff_ge (E U : Finset (V × V)) : #E ≤ #(E \ U) + #U := by
  have := card_sdiff_add_card_inter E U
  have := card_le_card (inter_subset_right (s₁ := E) (s₂ := U))
  omega

theorem exists_mem_notMem_of_lt {α : Type*} [DecidableEq α] {X Y : Finset α} (h : #Y < #X) :
    ∃ x ∈ X, x ∉ Y := by
  by_contra hc
  push Not at hc
  exact absurd (card_le_card (fun x hx => hc x hx)) (by omega)

section Step

variable {E : Finset (V × V)} {mate : ℕ → V → V} {w₁ w₂ : V} {N D : ℕ}

/-- Used edges touching `w₁` are second edges `f'_j`. -/
theorem card_used_touch_w₁ (hm : ∀ s v, mate s (mate s v) = v) {f : ℕ → (V × V) × (V × V)}
    {t : ℕ} (hprev : ∀ s < t, GoodChoice E mate w₁ w₂ N f s) :
    #((usedE f t).filter fun p => Touches p w₁) ≤ t := by
  have h : ((usedE f t).filter fun p => Touches p w₁) ⊆ (range t).image fun j => (f j).2 := by
    intro p hp
    rw [mem_filter, mem_usedE] at hp
    obtain ⟨⟨j, hj, rfl | rfl⟩, hw⟩ := hp
    · exact absurd hw (not_touch_of_notMem_comp (hm j) (hprev j hj).w₁_out).1
    · exact mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_range]))

/-- If `d(w₁) ≥ 2N`, the used edges touching `w₂` are first edges `f_j`, or `w₁w₂`. -/
theorem card_used_touch_w₂ (hw : w₁ ≠ w₂) {f : ℕ → (V × V) × (V × V)}
    {t : ℕ} (hprev : ∀ s < t, GoodChoice E mate w₁ w₂ N f s) (h1 : 2 * N ≤ edeg E w₁) :
    #((usedE f t).filter fun p => Touches p w₂) ≤ t + 2 := by
  have h : ((usedE f t).filter fun p => Touches p w₂) ⊆
      ((range t).image fun j => (f j).1) ∪ (E.filter fun p => Touches p w₁ ∧ Touches p w₂) := by
    intro p hp
    rw [mem_filter, mem_usedE] at hp
    obtain ⟨⟨j, hj, rfl | rfl⟩, hw2⟩ := hp
    · exact mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(hprev j hj).mem₂.1, (hprev j hj).prop₂ h1, hw2⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans ?_)
  have := card_touch_two_le E hw
  have := card_image_le (s := range t) (f := fun j => (f j).1)
  rw [card_range] at this
  omega

/-- **One step of the choice.** -/
theorem exists_choice_step (hm : ∀ s v, mate s (mate s v) = v) (hw : w₁ ≠ w₂) (hN : 8 ≤ N)
    (hDN : 10 * N ≤ D) (hE : D ≤ #E + 1) (hΔ : ∀ v, 2 * edeg E v ≤ D)
    (hmax₁ : ∀ v, edeg E v ≤ edeg E w₁) (hmax₂ : ∀ v, v ≠ w₁ → edeg E v ≤ edeg E w₂)
    (hexc : ∀ s, 0 < s → mate s w₁ ≠ w₂)
    (hW₀ : mate 0 w₁ = w₂ → ∃ p ∈ E, ¬ Touches p w₁ ∧ ¬ Touches p w₂)
    (f : ℕ → (V × V) × (V × V)) {t : ℕ} (ht : t < N)
    (hprev : ∀ s < t, GoodChoice E mate w₁ w₂ N f s) :
    ∃ p q : V × V, (p ∈ E ∧ p ∉ usedE f t) ∧ (q ∈ E ∧ q ∉ usedE f t) ∧
      q.1 ∉ comp (mate t) p ∧ q.2 ∉ comp (mate t) p ∧ w₁ ∉ comp (mate t) p ∧
      (2 * N ≤ edeg E w₁ → Touches q w₁) ∧
      (2 * N ≤ edeg E w₂ → (t ≠ 0 ∨ mate 0 w₁ ≠ w₂) → Touches p w₂) := by
  set U := usedE f t with hU
  have hUc : #U ≤ 2 * t := card_usedE_le f t
  have hXc : #E ≤ #(E \ U) + #U := card_sdiff_ge E U
  -- the first edge
  obtain ⟨p, ⟨hpE, hpU⟩, hpw₁, hp₃⟩ : ∃ p : V × V, (p ∈ E ∧ p ∉ U) ∧ w₁ ∉ comp (mate t) p ∧
      (2 * N ≤ edeg E w₂ → (t ≠ 0 ∨ mate 0 w₁ ≠ w₂) → Touches p w₂) := by
    by_cases hA : 2 * N ≤ edeg E w₂ ∧ (t ≠ 0 ∨ mate 0 w₁ ≠ w₂)
    · have h1 : 2 * N ≤ edeg E w₁ := hA.1.trans (hmax₁ w₂)
      have hmw : mate t w₁ ≠ w₂ := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0
          rcases hA.2 with h | h
          · exact absurd rfl h
          · exact h
        · exact hexc t h0
      have hcnt := card_filter_sdiff_ge E U (fun p => Touches p w₂)
      have hused := card_used_touch_w₂ hw hprev h1
      rw [← hU] at hused
      have hY1 := card_touch_two_le E (Ne.symm hw)
      have hY2 := card_touch_two_le E (Ne.symm hmw)
      have hu := card_union_le (E.filter fun p => Touches p w₂ ∧ Touches p w₁)
        (E.filter fun p => Touches p w₂ ∧ Touches p (mate t w₁))
      have hA1 := hA.1
      unfold edeg at hA1
      obtain ⟨p, hpX, hpY⟩ := exists_mem_notMem_of_lt (X := (E \ U).filter fun p => Touches p w₂)
        (Y := (E.filter fun p => Touches p w₂ ∧ Touches p w₁) ∪
          (E.filter fun p => Touches p w₂ ∧ Touches p (mate t w₁))) (by omega)
      rw [mem_filter, mem_sdiff] at hpX
      refine ⟨p, hpX.1, notMem_comp_of_not_touch (hm t) (fun h => hpY ?_) (fun h => hpY ?_),
        fun _ _ => hpX.2⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hpX.1.1, hpX.2, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hpX.1.1, hpX.2, h⟩)
    · by_cases hB : 2 * N ≤ edeg E w₂
      · -- the exceptional case: `t = 0` and `w₁w₂ ∈ M_0`
        have h0 : t = 0 ∧ mate 0 w₁ = w₂ := by
          by_contra hc
          refine hA ⟨hB, ?_⟩
          by_cases ht0 : t = 0
          · exact Or.inr fun h => hc ⟨ht0, h⟩
          · exact Or.inl ht0
        obtain ⟨ht0, hmw⟩ := h0
        subst ht0
        obtain ⟨p, hpE, hp1, hp2⟩ := hW₀ hmw
        refine ⟨p, ⟨hpE, by simp [hU, usedE]⟩,
          notMem_comp_of_not_touch (hm 0) hp1 (by rw [hmw]; exact hp2), fun _ h => ?_⟩
        rcases h with h | h
        · exact absurd rfl h
        · exact absurd hmw h
      · push Not at hB
        have hY : #((E.filter fun p => Touches p w₁) ∪ E.filter fun p => Touches p (mate t w₁))
            * 2 ≤ D + 4 * N := by
          by_cases hmw : mate t w₁ = w₁
          · rw [hmw, union_self]
            have := hΔ w₁
            unfold edeg at this
            omega
          · have h1 := card_union_le (E.filter fun p => Touches p w₁)
              (E.filter fun p => Touches p (mate t w₁))
            have h2 := hmax₂ (mate t w₁) hmw
            have h3 := hΔ w₁
            unfold edeg at h2 h3 hB
            omega
        obtain ⟨p, hpX, hpY⟩ := exists_mem_notMem_of_lt (X := E \ U)
          (Y := (E.filter fun p => Touches p w₁) ∪ E.filter fun p => Touches p (mate t w₁))
          (by omega)
        rw [mem_sdiff] at hpX
        refine ⟨p, hpX, notMem_comp_of_not_touch (hm t) (fun h => hpY ?_) (fun h => hpY ?_),
          fun h => absurd h (by omega)⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hpX.1, h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hpX.1, h⟩)
  -- the second edge
  have hcomp_ne : ∀ c ∈ comp (mate t) p, c ≠ w₁ := fun c hc h => hpw₁ (h ▸ hc)
  obtain ⟨q, ⟨hqE, hqU⟩, hq1, hq2, hq₂⟩ : ∃ q : V × V, (q ∈ E ∧ q ∉ U) ∧
      q.1 ∉ comp (mate t) p ∧ q.2 ∉ comp (mate t) p ∧ (2 * N ≤ edeg E w₁ → Touches q w₁) := by
    by_cases h1 : 2 * N ≤ edeg E w₁
    · have hcnt := card_filter_sdiff_ge E U (fun p => Touches p w₁)
      have hused := card_used_touch_w₁ hm hprev
      rw [← hU] at hused
      have hY : #((comp (mate t) p).biUnion fun c => E.filter fun q => Touches q w₁ ∧ Touches q c)
          ≤ 8 := by
        refine card_biUnion_le.trans ?_
        calc ∑ c ∈ comp (mate t) p, #(E.filter fun q => Touches q w₁ ∧ Touches q c)
            ≤ ∑ _c ∈ comp (mate t) p, 2 :=
              sum_le_sum fun c hc => card_touch_two_le E (Ne.symm (hcomp_ne c hc))
          _ ≤ 8 := by
              rw [sum_const, smul_eq_mul]
              have := card_comp_le (mate t) p
              omega
      have h1' := h1
      unfold edeg at h1'
      obtain ⟨q, hqX, hqY⟩ := exists_mem_notMem_of_lt (X := (E \ U).filter fun p => Touches p w₁)
        (Y := (comp (mate t) p).biUnion fun c => E.filter fun q => Touches q w₁ ∧ Touches q c)
        (by omega)
      rw [mem_filter, mem_sdiff] at hqX
      refine ⟨q, hqX.1, fun h => hqY ?_, fun h => hqY ?_, fun _ => hqX.2⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hqX.1.1, hqX.2, Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hqX.1.1, hqX.2, Or.inr rfl⟩⟩
    · push Not at h1
      have hY : #((comp (mate t) p).biUnion fun c => E.filter fun q => Touches q c) ≤ 8 * N - 4 := by
        refine card_biUnion_le.trans ?_
        calc ∑ c ∈ comp (mate t) p, #(E.filter fun q => Touches q c)
            ≤ ∑ _c ∈ comp (mate t) p, (2 * N - 1) :=
              sum_le_sum fun c _ => by
                have := hmax₁ c
                unfold edeg at this h1
                omega
          _ ≤ 8 * N - 4 := by
              rw [sum_const, smul_eq_mul]
              have := card_comp_le (mate t) p
              calc #(comp (mate t) p) * (2 * N - 1) ≤ 4 * (2 * N - 1) :=
                    Nat.mul_le_mul_right _ this
                _ = 8 * N - 4 := by omega
      obtain ⟨q, hqX, hqY⟩ := exists_mem_notMem_of_lt (X := E \ U)
        (Y := (comp (mate t) p).biUnion fun c => E.filter fun q => Touches q c) (by omega)
      rw [mem_sdiff] at hqX
      refine ⟨q, hqX, fun h => hqY ?_, fun h => hqY ?_, fun h => absurd h (by omega)⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hqX.1, Or.inl rfl⟩⟩
      · exact mem_biUnion.mpr ⟨_, h, mem_filter.mpr ⟨hqX.1, Or.inr rfl⟩⟩
  exact ⟨p, q, ⟨hpE, hpU⟩, ⟨hqE, hqU⟩, hq1, hq2, hpw₁, hq₂, hp₃⟩

/-- **The edge selection of Lemma 2.6.1** (Case 1). -/
theorem exists_good_choices (hm : ∀ s v, mate s (mate s v) = v) (hw : w₁ ≠ w₂) (hN : 8 ≤ N)
    (hDN : 10 * N ≤ D) (hE : D ≤ #E + 1) (hΔ : ∀ v, 2 * edeg E v ≤ D)
    (hmax₁ : ∀ v, edeg E v ≤ edeg E w₁) (hmax₂ : ∀ v, v ≠ w₁ → edeg E v ≤ edeg E w₂)
    (hexc : ∀ s, 0 < s → mate s w₁ ≠ w₂)
    (hW₀ : mate 0 w₁ = w₂ → ∃ p ∈ E, ¬ Touches p w₁ ∧ ¬ Touches p w₂) :
    ∃ f : ℕ → (V × V) × (V × V), ∀ s < N, GoodChoice E mate w₁ w₂ N f s := by
  suffices h : ∀ t ≤ N, ∃ f : ℕ → (V × V) × (V × V), ∀ s < t, GoodChoice E mate w₁ w₂ N f s from
    h N le_rfl
  intro t
  induction t with
  | zero => exact fun _ => ⟨fun _ => ((w₁, w₁), (w₁, w₁)), fun s hs => absurd hs (Nat.not_lt_zero _)⟩
  | succ t ih =>
    intro ht
    obtain ⟨f, hf⟩ := ih (by omega)
    obtain ⟨p, q, hp, hq, h1, h2, h3, h4, h5⟩ := exists_choice_step hm hw hN hDN hE hΔ hmax₁ hmax₂
      hexc hW₀ f (by omega) hf
    let g : ℕ → (V × V) × (V × V) := fun s => if s = t then (p, q) else f s
    have hgt : g t = (p, q) := by simp [g]
    have hgs : ∀ s < t, g s = f s := fun s hs => by simp [g, show s ≠ t by omega]
    refine ⟨g, fun s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
    · have hu : usedE g s = usedE f s := usedE_congr fun j hj => hgs j (by omega)
      have hf' := hf s hs
      exact ⟨by rw [hu, hgs s hs]; exact hf'.mem₁, by rw [hu, hgs s hs]; exact hf'.mem₂,
        by rw [hgs s hs]; exact hf'.sep₁, by rw [hgs s hs]; exact hf'.sep₂,
        by rw [hgs s hs]; exact hf'.w₁_out, by rw [hgs s hs]; exact hf'.prop₂,
        by rw [hgs s hs]; exact hf'.prop₃⟩
    · have hu : usedE g s = usedE f s := usedE_congr hgs
      exact ⟨by rw [hu, hgt]; exact hp, by rw [hu, hgt]; exact hq, by rw [hgt]; exact h1,
        by rw [hgt]; exact h2, by rw [hgt]; exact h3, by rw [hgt]; exact h4,
        by rw [hgt]; exact h5⟩

end Step


end CKLOT
