/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross14

/-!
# The plan in the second case of Lemma 2.7.5 (`e_{G*}(A', B') > 2K²L`)

`fc_large_plan`: initial slices (`fc_initial_slices`), exact slice sizes and exact degrees at the
(at most two) heavy vertices (`exists_heavy_parts`, `exists_three_fix`), then
`fc_plan_of_slicing`; the room in the classes follows from (b4)/(b5) of the slices and (ESch4)
(`fc_bal_real`).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1600000 in
/-- **The plan when `e > 2K²L`.** -/
theorem fc_large_plan (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {K m N₁ L : ℕ} {ε₀ ε : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 0 < K)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hdeg : ∀ v ∈ A₀ ∪ B₀, Gs.degree v = 2 * (K * K * N₁))
    (heven : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (hΔ : ∀ v, 2 * crossDeg Gs (A₀ ∪ clusterUnion Acl) v ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (he : #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ 2 * (K * K * N₁))
    (hlarge : 2 * (K * K * L) < #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ))
    (hLN : L ≤ N₁)
    (hn : #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ Fintype.card V)
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε₀ε : ε₀ ≤ ε) (hε₀0 : 0 ≤ ε₀)
    (hL : 90 * (ε * Fintype.card V) + 4 * (ε₀ * Fintype.card V) + 70 ≤ L) (d : V) :
    ∃ (E : Finset (Fin K × Fin K × Fin N₁)) (M : Fin K × Fin K × Fin N₁ → Bool → V × V),
      IsFCMatch Gs (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ E M ∧
      (∀ a b, a ∈ A₀ ∪ clusterUnion Acl → b ∈ B₀ ∪ clusterUnion Bcl → Gs.Adj a b →
        ∃ s ∈ E, ∃ c, M s c = (a, b)) ∧
      (∀ s ∈ E, (s.2.2 : ℕ) < N₁ - L → ∀ c,
        (M s c).1 ∈ A₀ ∪ Acl s.1 ∧ (M s c).2 ∈ B₀ ∪ Bcl s.2.1) ∧
      (∀ v ∈ A₀, ∀ i, 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
        neighboursIn Gs (Acl i) v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s)) ∧
      (∀ v ∈ B₀, ∀ i', 2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) ≤
        neighboursIn Gs (Bcl i') v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s)) := by
  classical
  set n := Fintype.card V with hndef
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set S := A₀ ∪ A with hSdef
  set X := pairs Gs S Sᶜ with hXdef
  set e := #X with hedef
  have hP := hS.partition
  obtain ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀, -, -, hall⟩ := fcPartition hP
  have hSc : Sᶜ = B₀ ∪ B := by
    ext x
    rw [mem_compl]
    constructor
    · intro h; exact (hall x).resolve_left h
    · intro h h'
      exact (mem_union.mp h').elim
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hA₀B₀ h'')
          (disjoint_left.mp hA₀B h''))
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hAB₀ h'') (disjoint_left.mp hAB h''))
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by rw [← hSc]; exact disjoint_compl_right
  have hXST : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ Sᶜ := fun p hp => by
    simp only [hXdef, pairs, mem_filter, mem_univ, true_and] at hp; exact ⟨hp.1, hp.2.1⟩
  have hXiff : ∀ p, p ∈ X ↔ p.1 ∈ A₀ ∪ A ∧ p.2 ∈ B₀ ∪ B ∧ Gs.Adj p.1 p.2 := fun p => by
    simp only [hXdef, pairs, mem_filter, mem_univ, true_and, hSc]
    exact Iff.rfl
  -- real facts
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hK2' : (K : ℝ) ^ 2 = K * K := by ring
  have hεn0 : 0 ≤ ε * n := by nlinarith
  have hε₀n0 : 0 ≤ ε₀ * n := mul_nonneg hε₀0 (Nat.cast_nonneg _)
  have hε₀εn : ε₀ * n ≤ ε * n := mul_le_mul_of_nonneg_right hε₀ε (Nat.cast_nonneg _)
  have hL70 : (70 : ℝ) ≤ L := by linarith
  have hV₀n : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * n := hP.card_exc
  have heR : (2 * (K : ℝ) ^ 2 * L) < e := by
    have : ((2 * (K * K * L) : ℕ) : ℝ) < e := by exact_mod_cast hlarge
    push_cast at this; nlinarith
  have heK : (e : ℝ) / (K : ℝ) ^ 2 > 2 * L := by
    rw [gt_iff_lt, lt_div_iff₀ (by positivity)]; nlinarith
  -- the initial slices
  obtain ⟨τ₀, hloc0, hsize0, hdeg0⟩ := fc_initial_slices Gs hK hS hA₀ hB₀ hεn hε₀ hn
  set D := ⌊4 * (ε * n)⌋₊ + 3 with hDdef
  have hD1 : 4 * (ε * n) + 2 ≤ (D : ℝ) := by
    have := Nat.lt_floor_add_one (4 * (ε * n)); push_cast [hDdef]; linarith
  have hD2 : (D : ℝ) ≤ 4 * (ε * n) + 3 := by
    have := Nat.floor_le (show 0 ≤ 4 * (ε * n) by linarith); push_cast [hDdef]; linarith
  have hI : 0 < Fintype.card (Fin K × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin]; positivity
  have he16 : 16 < e := by
    have : (16 : ℝ) < e := by nlinarith
    exact_mod_cast this
  -- the heavy vertices lie in `V₀`
  have hdegX : ∀ v, edgeDeg X v = crossDeg Gs S v := fun v => rfl
  have hclus : ∀ v, v ∉ A₀ ∪ B₀ → (edgeDeg X v : ℝ) < ε₀ * n := by
    intro v hv
    rw [hdegX]
    rcases hall v with h | h
    · have hvA : v ∈ A := (mem_union.mp h).resolve_left (fun h' => hv (mem_union_left _ h'))
      rw [crossDeg_of_mem Gs h, hSc]
      exact hS.fewA v hvA
    · have hvB : v ∈ B := (mem_union.mp h).resolve_left (fun h' => hv (mem_union_right _ h'))
      have hvS : v ∉ S := fun h' => disjoint_left.mp hST h' h
      rw [crossDeg_of_notMem Gs hvS]
      exact hS.fewB v hvB
  have hheavyV₀ : ∀ w, 3 * e ≤ 8 * edgeDeg X w → w ∈ A₀ ∪ B₀ := by
    intro w hw
    by_contra hwV
    have h1 := hclus w hwV
    have h2 : (3 * e : ℝ) ≤ 8 * edgeDeg X w := by exact_mod_cast hw
    nlinarith
  obtain ⟨P₁, P₂, a₁, a₂, hP₁, hP₂, hP12, hheavy⟩ :=
    exists_heavy_parts (K := K) disjoint_compl_right hXST he16
  -- facts on the parts
  have hpart : ∀ (P : Finset (V × V)) (a : Fin K × Fin K → ℕ),
      ((P = ∅ ∧ a = 0) ∨ ∃ w, 3 * e ≤ 8 * edgeDeg X w ∧
        P = X.filter (fun p => p.1 = w ∨ p.2 = w) ∧ a = Crit.degTarget (edgeDeg X w)) →
      P ⊆ X ∧ ∑ c, a c = #P ∧ (∀ c, 2 * a c ≤ Crit.sliceSize e c) ∧
      (P ≠ ∅ → ∀ c, 1 ≤ a c) ∧
      (∀ c, a c ≤ #(P.filter fun p => τ₀ p = c) + D ∧ #(P.filter fun p => τ₀ p = c) ≤ a c + D) := by
    intro P a h
    rcases h with ⟨rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · refine ⟨empty_subset _, by simp, fun c => by simp, fun h => absurd rfl h,
        fun c => by simp⟩
    · have hwV := hheavyV₀ w hw
      have hdw : 2 * ((K : ℝ) ^ 2) ≤ edgeDeg X w := by
        have h2 : (3 * e : ℝ) ≤ 8 * edgeDeg X w := by exact_mod_cast hw
        have h70 : (K : ℝ) ^ 2 * 70 ≤ (K : ℝ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left hL70 (by positivity)
        nlinarith
      refine ⟨filter_subset _ _, Crit.sum_degTarget hI _, fun c => Crit.two_mul_degTarget_le hI
        heven (hΔ w) c, fun _ c => ?_, fun c => ?_⟩
      · have := (degTarget_bounds hK (edgeDeg X w) c).1
        have h3 : (edgeDeg X w : ℝ) / (K : ℝ) ^ 2 ≥ 2 := by
          rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
        have : (0 : ℝ) < Crit.degTarget (edgeDeg X w) c := by linarith
        exact_mod_cast this
      · rw [card_touch_filter]
        obtain ⟨t1, t2⟩ := degTarget_bounds hK (edgeDeg X w) c
        have h4 := abs_le.mp (hdeg0 c w hwV)
        have h5 : 2 * (ε * n) / (K : ℝ) ^ 2 ≤ 2 * (ε * n) := div_le_self (by linarith) hK2
        have e1 : 2 * ε * n / (K : ℝ) ^ 2 = 2 * (ε * n) / (K : ℝ) ^ 2 := by ring
        rw [e1] at h4
        constructor
        · have : (Crit.degTarget (edgeDeg X w) c : ℝ) ≤
              (edgeDeg (X.filter fun p => τ₀ p = c) w : ℝ) + D := by linarith
          exact_mod_cast this
        · have : (edgeDeg (X.filter fun p => τ₀ p = c) w : ℝ) ≤
              (Crit.degTarget (edgeDeg X w) c : ℝ) + D := by linarith
          exact_mod_cast this
  obtain ⟨hP₁X, hs₁, h2a₁, hpos₁, hD₁⟩ := hpart P₁ a₁ hP₁
  obtain ⟨hP₂X, hs₂, h2a₂, hpos₂, hD₂⟩ := hpart P₂ a₂ hP₂
  have hfz : ∀ c, #((P₁ ∩ P₂).filter fun p => τ₀ p = c) ≤ a₁ c ∧
      #((P₁ ∩ P₂).filter fun p => τ₀ p = c) ≤ a₂ c := by
    intro c
    by_cases h1 : P₁ = ∅
    · simp [h1]
    by_cases h2 : P₂ = ∅
    · simp [h2]
    have := (card_filter_le (P₁ ∩ P₂) (fun p => τ₀ p = c)).trans hP12
    exact ⟨this.trans (hpos₁ h1 c), this.trans (hpos₂ h2 c)⟩
  -- the slice sizes are close to their targets
  have hcsum : ∑ c : Fin K × Fin K, #(X.filter fun p => τ₀ p = c) = e :=
    (card_eq_sum_card_fiberwise (fun p _ => mem_univ (τ₀ p))).symm
  have hDb : ∀ c, Crit.sliceSize e c ≤ #(X.filter fun p => τ₀ p = c) + D ∧
      #(X.filter fun p => τ₀ p = c) ≤ Crit.sliceSize e c + D := by
    intro c
    obtain ⟨b1, b2⟩ := sliceSize_bounds hK e c
    have hlow := hsize0 c
    -- upper bound from the other slices
    have hsplit := add_sum_erase (univ : Finset (Fin K × Fin K))
      (fun c => #(X.filter fun p => τ₀ p = c)) (mem_univ c)
    have hrest : ∀ c' ∈ (univ : Finset (Fin K × Fin K)).erase c,
        ((e : ℝ) - 4 * ε * n) / (K : ℝ) ^ 2 ≤ #(X.filter fun p => τ₀ p = c') :=
      fun c' _ => hsize0 c'
    have hsumR := sum_le_sum hrest
    rw [sum_const, card_erase_of_mem (mem_univ c), card_univ, nsmul_eq_mul] at hsumR
    have hcard : ((Fintype.card (Fin K × Fin K) - 1 : ℕ) : ℝ) = (K : ℝ) ^ 2 - 1 := by
      have : Fintype.card (Fin K × Fin K) = K * K := by simp
      rw [this, Nat.cast_sub (by nlinarith : 1 ≤ K * K)]; push_cast; ring
    rw [hcard] at hsumR
    have hsplitR : (#(X.filter fun p => τ₀ p = c) : ℝ) +
        ∑ c' ∈ (univ : Finset (Fin K × Fin K)).erase c, (#(X.filter fun p => τ₀ p = c') : ℝ) =
          e := by
      have := congrArg (fun x : ℕ => (x : ℝ)) (hsplit.trans hcsum)
      push_cast at this; exact this
    have hupper : (#(X.filter fun p => τ₀ p = c) : ℝ) ≤ (e : ℝ) / (K : ℝ) ^ 2 + 4 * (ε * n) := by
      have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      have key : ((K : ℝ) ^ 2 - 1) * (((e : ℝ) - 4 * ε * n) / (K : ℝ) ^ 2) =
          e - e / (K : ℝ) ^ 2 - 4 * (ε * n) + 4 * (ε * n) / (K : ℝ) ^ 2 := by
        field_simp; ring
      have h6 : 4 * (ε * n) / (K : ℝ) ^ 2 ≥ 0 := by positivity
      nlinarith
    have hlow' : (e : ℝ) / (K : ℝ) ^ 2 - 4 * (ε * n) ≤ #(X.filter fun p => τ₀ p = c) := by
      have : ((e : ℝ) - 4 * ε * n) / (K : ℝ) ^ 2 ≥ (e : ℝ) / (K : ℝ) ^ 2 - 4 * (ε * n) := by
        rw [sub_div]
        have : 4 * ε * n / (K : ℝ) ^ 2 ≤ 4 * (ε * n) := by
          rw [show 4 * ε * n = 4 * (ε * n) by ring]; exact div_le_self (by linarith) hK2
        linarith
      linarith
    constructor
    · have : (Crit.sliceSize e c : ℝ) ≤ #(X.filter fun p => τ₀ p = c) + D := by linarith
      exact_mod_cast this
    · have : (#(X.filter fun p => τ₀ p = c) : ℝ) ≤ Crit.sliceSize e c + D := by linarith
      exact_mod_cast this
  have hab : ∀ c, a₁ c + a₂ c ≤ Crit.sliceSize e c := fun c => by
    have := h2a₁ c; have := h2a₂ c; omega
  obtain ⟨τ, hτ₁, hτ₂, hτb, hin, hout⟩ := exists_three_fix X P₁ P₂ hP₁X hP₂X τ₀ a₁ a₂
    (Crit.sliceSize e) hs₁ hs₂ (Crit.sum_sliceSize hI heven) (fun c => (hfz c).1)
    (fun c => (hfz c).2) hab hD₁ hD₂ hDb
  -- degrees in the final slices
  have hupdeg : ∀ s v, edgeDeg (X.filter fun p => τ p = s) v ≤
      edgeDeg (X.filter fun p => τ₀ p = s) v + 5 * D := by
    intro s v
    refine le_trans ?_ (Nat.add_le_add_left (hin s) _)
    unfold edgeDeg
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    simp only [mem_filter, mem_union] at hp ⊢
    by_cases h : τ₀ p = s
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨hp.1.1, hp.1.2, h⟩
  have hlowdeg : ∀ s v, edgeDeg (X.filter fun p => τ₀ p = s) v ≤
      edgeDeg (X.filter fun p => τ p = s) v + 5 * D := by
    intro s v
    refine le_trans ?_ (Nat.add_le_add_left (hout s) _)
    unfold edgeDeg
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p hp
    simp only [mem_filter, mem_union] at hp ⊢
    by_cases h : τ p = s
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨hp.1.1, hp.1.2, h⟩
  have hdg : ∀ s v, 2 * edgeDeg (X.filter fun p => τ p = s) v ≤ Crit.sliceSize e s := by
    intro s v
    obtain ⟨b1, -⟩ := sliceSize_bounds hK e s
    by_cases hv : 3 * e ≤ 8 * edgeDeg X v
    · -- heavy: the degree is the target
      have hcase : ∀ (P : Finset (V × V)) (a : Fin K × Fin K → ℕ),
          ((P = ∅ ∧ a = 0) ∨ ∃ w, 3 * e ≤ 8 * edgeDeg X w ∧
            P = X.filter (fun p => p.1 = w ∨ p.2 = w) ∧ a = Crit.degTarget (edgeDeg X w)) →
          P = X.filter (fun p => p.1 = v ∨ p.2 = v) →
          (∀ c, #(P.filter fun p => τ p = c) = a c) →
          2 * edgeDeg (X.filter fun p => τ p = s) v ≤ Crit.sliceSize e s := by
        intro P a h hPv hsz
        rw [← card_touch_filter, ← hPv, hsz s]
        rcases h with ⟨rfl, rfl⟩ | ⟨w, -, hPw, rfl⟩
        · simp
        · have : edgeDeg X w = edgeDeg X v := by
            show #(X.filter _) = #(X.filter _); rw [← hPw, hPv]
          rw [this]; exact Crit.two_mul_degTarget_le hI heven (hΔ v) s
      rcases hheavy v hv with h | h
      · exact hcase P₁ a₁ hP₁ h hτ₁
      · exact hcase P₂ a₂ hP₂ h hτ₂
    · push Not at hv
      have hvR : (8 * edgeDeg X v : ℝ) < 3 * e := by exact_mod_cast hv
      by_cases hvV : v ∈ A₀ ∪ B₀
      · have h1 := (abs_le.mp (hdeg0 s v hvV)).2
        have h2 : (edgeDeg (X.filter fun p => τ p = s) v : ℝ) ≤
            edgeDeg (X.filter fun p => τ₀ p = s) v + 5 * D := by exact_mod_cast hupdeg s v
        have h3 : 2 * ε * n / (K : ℝ) ^ 2 ≤ 2 * (ε * n) := by
          rw [show 2 * ε * n = 2 * (ε * n) by ring]; exact div_le_self (by linarith) hK2
        have h4 : (edgeDeg X v : ℝ) / (K : ℝ) ^ 2 < 3 / 8 * ((e : ℝ) / (K : ℝ) ^ 2) := by
          rw [show 3 / 8 * ((e : ℝ) / (K : ℝ) ^ 2) = (3 / 8 * (e : ℝ)) / (K : ℝ) ^ 2 by ring]
          exact div_lt_div_of_pos_right (by linarith) (by positivity)
        have : (2 * edgeDeg (X.filter fun p => τ p = s) v : ℝ) ≤ Crit.sliceSize e s := by
          push_cast; nlinarith
        exact_mod_cast this
      · have h1 := hclus v hvV
        have h2 : edgeDeg (X.filter fun p => τ p = s) v ≤ edgeDeg X v :=
          edgeDeg_mono (filter_subset _ _) v
        have h2R : (edgeDeg (X.filter fun p => τ p = s) v : ℝ) ≤ edgeDeg X v := by
          exact_mod_cast h2
        have : (2 * edgeDeg (X.filter fun p => τ p = s) v : ℝ) ≤ Crit.sliceSize e s := by
          push_cast; nlinarith
        exact_mod_cast this
  have hnl : ∀ s, #((X.filter fun p => τ p = s).filter fun p =>
      ¬ (p.1 ∈ A₀ ∪ Acl s.1 ∧ p.2 ∈ B₀ ∪ Bcl s.2)) ≤ L := by
    intro s
    refine (card_le_card ?_).trans ((hin s).trans ?_)
    · intro p hp
      simp only [mem_filter] at hp ⊢
      refine ⟨hp.1.1, hp.1.2, fun h => hp.2 ?_⟩
      have := hloc0 p hp.1.1
      rw [h] at this
      exact this
    · have : (5 * D : ℝ) ≤ L := by linarith
      exact_mod_cast this
  obtain ⟨E, M, hM, hMcov, hMloc, hbA, hbB⟩ := fc_plan_of_slicing Gs hK hST X hXiff he hLN τ
    hτb hdg hnl d
  refine ⟨E, M, hM, hMcov, hMloc, fun v hv i => ?_, fun v hv i' => ?_⟩
  · -- the class `i` of `v ∈ A₀`
    have hvS : v ∈ S := mem_union_left _ hv
    have hdsplit : neighboursIn Gs A v + edgeDeg X v = 2 * (K * K * N₁) := by
      have h1 := degree_eq_add Gs S v
      have hu : neighboursIn Gs S v = neighboursIn Gs A₀ v + neighboursIn Gs A v :=
        neighboursIn_union_of_disjoint Gs hAA₀.symm v
      have h2 : neighboursIn Gs A₀ v = 0 := by
        unfold neighboursIn
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx hxA
        exact hA₀ v x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hv, hxA⟩
      have h3 : edgeDeg X v = neighboursIn Gs Sᶜ v := crossDeg_of_mem Gs hvS
      have := hdeg v (mem_union_left _ hv)
      omega
    have hx := abs_le.mp (hS.degA v i)
    have hslice : ∀ i' : Fin K, (edgeDeg X v : ℝ) / (K : ℝ) ^ 2 -
        (2 * (ε * n) / (K : ℝ) ^ 2 + ε₀ * n + 5 * D) ≤
        edgeDeg (X.filter fun p => τ p = (i, i')) v := by
      intro i'
      have h1 := (abs_le.mp (hdeg0 (i, i') v (mem_union_left _ hv))).1
      have h2 : (edgeDeg (X.filter fun p => τ₀ p = (i, i')) v : ℝ) ≤
          edgeDeg (X.filter fun p => τ p = (i, i')) v + 5 * D := by
        exact_mod_cast hlowdeg (i, i') v
      have e1 : 2 * ε * n / (K : ℝ) ^ 2 = 2 * (ε * n) / (K : ℝ) ^ 2 := by ring
      rw [e1] at h1
      linarith
    have hsum := sum_le_sum fun i' (_ : i' ∈ (univ : Finset (Fin K))) => hslice i'
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hbA' := hbA v hv i
    have hbAR : (∑ i' : Fin K, (edgeDeg (X.filter fun p => τ p = (i, i')) v : ℝ)) ≤
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L := by
      exact_mod_cast hbA'
    have hNL : ((N₁ - L : ℕ) : ℝ) = N₁ - L := by push_cast [Nat.cast_sub hLN]; ring
    have hdsR : (neighboursIn Gs A v : ℝ) + edgeDeg X v = 2 * (K * K * N₁) := by
      exact_mod_cast hdsplit
    have hKx : (neighboursIn Gs A v : ℝ) - ε * n ≤ K * (neighboursIn Gs (Acl i) v : ℝ) := by
      have hK0 : (0 : ℝ) < K := by linarith
      have h' : ((neighboursIn Gs A v : ℝ) - ε * n) / K ≤ neighboursIn Gs (Acl i) v := by
        rw [sub_div]; linarith [hx.1]
      rw [div_le_iff₀ hK0] at h'
      linarith
    have hSg : (K : ℝ) * edgeDeg X v - K * (2 * (ε * n) + K * K * (ε₀ * n) + 5 * (K * K) * D) ≤
        K * K * ∑ i' : Fin K, (edgeDeg (X.filter fun p => τ p = (i, i')) v : ℝ) := by
      have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      have key : (K : ℝ) * K * ((K : ℝ) * ((edgeDeg X v : ℝ) / (K : ℝ) ^ 2 -
          (2 * (ε * n) / (K : ℝ) ^ 2 + ε₀ * n + 5 * D))) =
          (K : ℝ) * edgeDeg X v - K * (2 * (ε * n) + K * K * (ε₀ * n) + 5 * (K * K) * D) := by
        field_simp
      have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ K * K)
      linarith
    have hfin := fc_bal_real (K := (K : ℝ)) (N₁ := (N₁ : ℝ)) (L := (L : ℝ))
      (x := (neighboursIn Gs (Acl i) v : ℝ)) (yA := (neighboursIn Gs A v : ℝ))
      (d := (edgeDeg X v : ℝ)) (a := 4 + 2 * (#(A₀ ∪ B₀) : ℝ)) (D := (D : ℝ))
      (ε₀n := ε₀ * n) (εn := ε * n) hKR hKx hdsR hSg hbAR (by linarith) hD2 hL
      hεn0 hε₀n0
    have : ((2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) : ℕ) : ℝ) ≤
        ((neighboursIn Gs (Acl i) v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.1 = i ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hLN]; linarith
    exact_mod_cast this
  · -- the class `i'` of `v ∈ B₀`
    have hvS : v ∉ S := fun h => (mem_union.mp h).elim (fun h' => disjoint_left.mp hA₀B₀ h' hv)
      (fun h' => disjoint_left.mp hAB₀ h' hv)
    have hdsplit : neighboursIn Gs B v + edgeDeg X v = 2 * (K * K * N₁) := by
      have h1 := degree_eq_add Gs S v
      have hu : neighboursIn Gs Sᶜ v = neighboursIn Gs B₀ v + neighboursIn Gs B v := by
        rw [hSc]; exact neighboursIn_union_of_disjoint Gs hBB₀.symm v
      have h2 : neighboursIn Gs B₀ v = 0 := by
        unfold neighboursIn
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx hxB
        exact hB₀ v x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hv, hxB⟩
      have h3 : edgeDeg X v = neighboursIn Gs S v := crossDeg_of_notMem Gs hvS
      have := hdeg v (mem_union_right _ hv)
      omega
    have hx := abs_le.mp (hS.degB v i')
    have hslice : ∀ i : Fin K, (edgeDeg X v : ℝ) / (K : ℝ) ^ 2 -
        (2 * (ε * n) / (K : ℝ) ^ 2 + ε₀ * n + 5 * D) ≤
        edgeDeg (X.filter fun p => τ p = (i, i')) v := by
      intro i
      have h1 := (abs_le.mp (hdeg0 (i, i') v (mem_union_right _ hv))).1
      have h2 : (edgeDeg (X.filter fun p => τ₀ p = (i, i')) v : ℝ) ≤
          edgeDeg (X.filter fun p => τ p = (i, i')) v + 5 * D := by
        exact_mod_cast hlowdeg (i, i') v
      have e1 : 2 * ε * n / (K : ℝ) ^ 2 = 2 * (ε * n) / (K : ℝ) ^ 2 := by ring
      rw [e1] at h1
      linarith
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin K))) => hslice i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hbB' := hbB v hv i'
    have hbBR : (∑ i : Fin K, (edgeDeg (X.filter fun p => τ p = (i, i')) v : ℝ)) ≤
        #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) + K * L := by
      exact_mod_cast hbB'
    have hNL : ((N₁ - L : ℕ) : ℝ) = N₁ - L := by push_cast [Nat.cast_sub hLN]; ring
    have hdsR : (neighboursIn Gs B v : ℝ) + edgeDeg X v = 2 * (K * K * N₁) := by
      exact_mod_cast hdsplit
    have hKx : (neighboursIn Gs B v : ℝ) - ε * n ≤ K * (neighboursIn Gs (Bcl i') v : ℝ) := by
      have hK0 : (0 : ℝ) < K := by linarith
      have h' : ((neighboursIn Gs B v : ℝ) - ε * n) / K ≤ neighboursIn Gs (Bcl i') v := by
        rw [sub_div]; linarith [hx.1]
      rw [div_le_iff₀ hK0] at h'
      linarith
    have hSg : (K : ℝ) * edgeDeg X v - K * (2 * (ε * n) + K * K * (ε₀ * n) + 5 * (K * K) * D) ≤
        K * K * ∑ i : Fin K, (edgeDeg (X.filter fun p => τ p = (i, i')) v : ℝ) := by
      have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      have key : (K : ℝ) * K * ((K : ℝ) * ((edgeDeg X v : ℝ) / (K : ℝ) ^ 2 -
          (2 * (ε * n) / (K : ℝ) ^ 2 + ε₀ * n + 5 * D))) =
          (K : ℝ) * edgeDeg X v - K * (2 * (ε * n) + K * K * (ε₀ * n) + 5 * (K * K) * D) := by
        field_simp
      have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ K * K)
      linarith
    have hfin := fc_bal_real (K := (K : ℝ)) (N₁ := (N₁ : ℝ)) (L := (L : ℝ))
      (x := (neighboursIn Gs (Bcl i') v : ℝ)) (yA := (neighboursIn Gs B v : ℝ))
      (d := (edgeDeg X v : ℝ)) (a := 4 + 2 * (#(A₀ ∪ B₀) : ℝ)) (D := (D : ℝ))
      (ε₀n := ε₀ * n) (εn := ε * n) hKR hKx hdsR hSg hbBR (by linarith) hD2 hL
      hεn0 hε₀n0
    have : ((2 * (K * (N₁ - L)) + (4 + 2 * #(A₀ ∪ B₀)) : ℕ) : ℝ) ≤
        ((neighboursIn Gs (Bcl i') v + #(univ.filter fun s : Fin K × Fin K × Fin N₁ =>
          (s.2.1 = i' ∧ (s.2.2 : ℕ) < N₁ - L) ∧ v ∈ fcVerts M E s) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hLN]; linarith
    exact_mod_cast this

end CKLOT
