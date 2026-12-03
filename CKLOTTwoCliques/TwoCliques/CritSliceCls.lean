/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritTwo
public import CKLOTTwoCliques.TwoCliques.CritCand

/-!
# Lemma 3.3.3 in one slice, from global degree conditions (CKLOT, proof of Lemma 2.7.4)

A slice `X` of the `A'B'`-pairs `P` (with `e = |P|`, `k = K²` slices) has about `e / k` pairs, and
every vertex of `V₀` has about `d_P(v) / k` pairs in `X`; for the tracked vertices `w₁, w₂` this
is exact up to rounding (Lemma 3.3.1). `crit_slice_classes` turns global conditions on the
degrees `dP = d_P` (`CritCaseOne`: one high-degree vertex `w₁`; `CritCaseTwo`: two high-degree
vertices `w₁, w₂` and possibly a third one in `W₃`) into the hypotheses of `crit_classes_one` /
`crit_classes_two` for the slice, and returns the classes: `L` edge-disjoint classes covering
`X`, the first `t + r` of which are plain matchings with degree one at every vertex of `Wb`
(`Wb = {w₁}`, resp. `{w₁, w₂}`).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global conditions of the critical case with one high-degree vertex `w₁`. -/
structure CritCaseOne (V₀ : Finset V) (dP : V → ℕ) (k e L t r c₀ ζu : ℕ) (w₁ : V) : Prop where
  par : e + k * (t + r + 4) ≤ 2 * k * L + dP w₁
  top : dP w₁ ≤ k * L
  gap : ∀ v ∈ V₀, v ≠ w₁ → dP v + k * (ζu + t + r + 3) ≤ dP w₁
  card : #V₀ ≤ t + r
  cl : c₀ + 1 + (t + r) ≤ L
  load : k * (2 * c₀ + t + r + 9) ≤ dP w₁
  size : e + 2 * k + 2 * k * (t + r) ≤ 4 * k * L

/-- Global conditions of the critical case with two high-degree vertices `w₁, w₂` (and possibly
a third one, the element of `W₃`). -/
structure CritCaseTwo (V₀ : Finset V) (dP : V → ℕ) (k e L t r c₀ ζu ζl : ℕ) (w₁ w₂ : V)
    (W₃ : Finset V) : Prop where
  w₂mem : w₂ ∈ V₀
  ne : w₁ ≠ w₂
  W₃sub : W₃ ⊆ V₀
  W₃₁ : w₁ ∉ W₃
  W₃₂ : w₂ ∉ W₃
  W₃card : #W₃ ≤ 1
  two : 2 ≤ t + r
  card : #V₀ ≤ t + r
  top₁ : dP w₁ ≤ k * L
  top₂ : dP w₂ ≤ k * L
  gap : ∀ v ∈ V₀, v ≠ w₁ → v ≠ w₂ → v ∉ W₃ → dP v + k * (ζu + t + r + #V₀ + 2) ≤ k * L
  cl : c₀ + t + r + #V₀ + 2 ≤ L
  load₁ : k * (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 13) ≤ dP w₁
  load₂ : k * (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 13) ≤ dP w₂
  load₃ : ∀ u ∈ W₃, k * (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 12 + ζl) ≤ dP u
  nonW : e + k * (2 * (t + r + #V₀) + 12) ≤ 2 * k * L + dP w₁ + dP w₂
  exc₃ : ∀ u ∈ W₃, 2 * (dP u + k * (ζu + 2 * #V₀ + t + r + 3)) ≤ e
  big : W₃.Nonempty → 2 * k * (L + #V₀ + 2) ≤ e
  size : e + 2 * k + 2 * k * (t + r + #V₀ + 1) ≤ 4 * k * L

theorem le_of_mul_lt_mul_succ {k a b : ℕ} (h : k * a < k * (b + 1)) : a ≤ b := by
  have := Nat.lt_of_mul_lt_mul_left h
  omega

/-- The pairs at both `w₁ ≠ w₂`: at most one. -/
theorem card_both_le_one {S T : Finset V} (hST : Disjoint S T) {X : Finset (V × V)}
    (hX : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ T) {w₁ w₂ : V} (hne : w₁ ≠ w₂) :
    #(X.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) ≤ 1 := by
  have := card_pairs_at_le (W := {w₁}) (Y := {w₂})
    (X := X.filter fun p : V × V => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) hST (by simp)
    (fun p hp => hX p (mem_filter.mp hp).1) (fun p hp => by
      obtain ⟨-, h1 | h1, h2 | h2⟩ := mem_filter.mp hp
      · exact absurd (h1.symm.trans h2) hne
      · exact Or.inl ⟨mem_singleton.mpr h1, mem_singleton.mpr h2⟩
      · exact Or.inr ⟨mem_singleton.mpr h1, mem_singleton.mpr h2⟩
      · exact absurd (h1.symm.trans h2) hne)
  simpa using this

/-- Pairs avoiding `w₁, w₂`: `#X + #(pairs at both) = #avoid + d_X(w₁) + d_X(w₂)`. -/
theorem card_avoid_two (X : Finset (V × V)) (w₁ w₂ : V) :
    #X + #(X.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) =
      #(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) +
        edgeDeg X w₁ + edgeDeg X w₂ := by
  have e1 : #(X.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∨ (p.1 = w₂ ∨ p.2 = w₂)) +
      #(X.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) =
      #(X.filter fun p => p.1 = w₁ ∨ p.2 = w₁) + #(X.filter fun p => p.1 = w₂ ∨ p.2 = w₂) := by
    rw [filter_or, filter_and]
    exact card_union_add_card_inter _ _
  have e2 := card_filter_add_card_filter_not (s := X)
    (p := fun p : V × V => (p.1 = w₁ ∨ p.2 = w₁) ∨ (p.1 = w₂ ∨ p.2 = w₂))
  have e3 : X.filter (fun p => ¬ ((p.1 = w₁ ∨ p.2 = w₁) ∨ (p.1 = w₂ ∨ p.2 = w₂))) =
      X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ :=
    filter_congr fun p _ => by tauto
  rw [e3] at e2
  rw [edgeDeg_eq_card_filter, edgeDeg_eq_card_filter]
  omega

set_option maxHeartbeats 1000000 in
/-- **Lemma 3.3.3 in one slice.** See the module docstring. -/
theorem crit_slice_classes {S T Acl V₀ : Finset V} (hST : Disjoint S T)
    (X : Finset (V × V)) (hE : ∀ p ∈ X, p.1 ∈ S ∧ p.2 ∈ T)
    (hends : ∀ p ∈ X, (p.1 ∈ Acl ∨ p.1 ∈ V₀) ∧ (p.2 ∈ Acl ∨ p.2 ∈ V₀)) (hAV : Disjoint Acl V₀)
    (dP : V → ℕ) {k e L t r c₀ ζu ζl : ℕ} (hk : 0 < k)
    (hx2 : 2 * L ≤ #X) (hxev : Even #X) (hxup : k * #X ≤ e + 2 * k)
    (hxlo : e < k * #X + 2 * k)
    (hup : ∀ v ∈ V₀, k * edgeDeg X v ≤ dP v + k * ζu)
    (hlo : ∀ v ∈ V₀, dP v ≤ k * (edgeDeg X v + ζl))
    (hcl : ∀ v ∈ Acl, edgeDeg X v ≤ c₀)
    (w₁ w₂ : V) (hw₁ : w₁ ∈ V₀)
    (hT₁ : k * edgeDeg X w₁ < dP w₁ + k) (hT₁' : dP w₁ < k * edgeDeg X w₁ + k)
    (hT₂ : k * edgeDeg X w₂ < dP w₂ + k) (hT₂' : dP w₂ < k * edgeDeg X w₂ + k)
    (Wb W₃ : Finset V)
    (hcase : (Wb = {w₁} ∧ CritCaseOne V₀ dP k e L t r c₀ ζu w₁) ∨
      (Wb = {w₁, w₂} ∧ CritCaseTwo V₀ dP k e L t r c₀ ζu ζl w₁ w₂ W₃)) :
    ∃ (Mc : ℕ → Finset (V × V)) (Cc : ℕ → Finset (V × V × V)),
      (∀ s < L, IsClass S T Acl (Mc s) (Cc s)) ∧
      (∀ s < L, Mc s ∪ chPairs S (Cc s) ⊆ X) ∧
      (∀ p ∈ X, ∃ s < L, p ∈ Mc s ∪ chPairs S (Cc s)) ∧
      (∀ s < L, ∀ s' < L, ∀ p, p ∈ Mc s ∪ chPairs S (Cc s) → p ∈ Mc s' ∪ chPairs S (Cc s') →
        s = s') ∧
      (∀ s < t + r, Cc s = ∅ ∧ ∀ w ∈ Wb, edgeDeg (Mc s) w = 1) := by
  classical
  obtain ⟨Tt, hTt⟩ : ∃ Tt, #X = 2 * L + 2 * Tt := by
    obtain ⟨m, hm⟩ := hxev
    exact ⟨m - L, by omega⟩
  have hxup' : k * (2 * L + 2 * Tt) ≤ e + 2 * k := hTt ▸ hxup
  have hxlo' : e < k * (2 * L + 2 * Tt) + 2 * k := hTt ▸ hxlo
  rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · -- one high-degree vertex
    have hd₁ : edgeDeg X w₁ ≤ L := le_of_mul_lt_mul_succ (by nlinarith [h.top])
    have hpar : 2 * Tt + (t + r) + 1 ≤ edgeDeg X w₁ :=
      le_of_mul_lt_mul_succ (by nlinarith [h.par])
    have hTtle : Tt + (t + r) ≤ L := le_of_mul_lt_mul_succ (by nlinarith [h.size])
    have hgap : ∀ v ∈ V₀, v ≠ w₁ → edgeDeg X v + (t + r + 1) ≤ edgeDeg X w₁ := by
      intro v hv hne
      have h1 := h.gap v hv hne
      have h2 := hup v hv
      exact le_of_mul_lt_mul_succ (b := edgeDeg X w₁) (by nlinarith)
    have hload : 2 * c₀ + 8 + (t + r) ≤ edgeDeg X w₁ :=
      le_of_mul_lt_mul_succ (by nlinarith [h.load])
    obtain ⟨Mc, Cc, h1, h2, h3, h4, h5, -⟩ := crit_classes_one hST (equitableMatchings hST) X hE
      hends hAV w₁ hw₁ (N := L) (Tt := Tt) (P := t + r) (δ := c₀) (gap := t + r + 1) hTt
      hTtle hd₁ hpar hcl h.card hgap le_rfl h.cl hload
    exact ⟨Mc, Cc, h1, h2, h3, h4, fun s hs => ⟨(h5 s hs).1, fun w hw => by
      rw [mem_singleton.mp hw]; exact (h5 s hs).2⟩⟩
  · -- two (or three) high-degree vertices
    have hd₁ : edgeDeg X w₁ ≤ L := le_of_mul_lt_mul_succ (by nlinarith [h.top₁])
    have hd₂ : edgeDeg X w₂ ≤ L := le_of_mul_lt_mul_succ (by nlinarith [h.top₂])
    have hgap : ∀ v ∈ V₀, v ≠ w₁ → v ≠ w₂ → v ∉ W₃ →
        edgeDeg X v + (t + r + #V₀ + 2) ≤ L := by
      intro v hv h1 h2 h3
      have a := h.gap v hv h1 h2 h3
      have b := hup v hv
      exact le_of_mul_lt_mul_succ (b := L) (by nlinarith)
    have hload₁ : 2 * c₀ + 2 * (t + r) + 3 * #V₀ + 12 ≤ edgeDeg X w₁ :=
      le_of_mul_lt_mul_succ (by nlinarith [h.load₁])
    have hload₂ : 2 * c₀ + 2 * (t + r) + 3 * #V₀ + 12 ≤ edgeDeg X w₂ :=
      le_of_mul_lt_mul_succ (by nlinarith [h.load₂])
    have hload₃ : ∀ u ∈ W₃, 2 * c₀ + 2 * (t + r) + 3 * #V₀ + 12 ≤ edgeDeg X u := by
      intro u hu
      have a := h.load₃ u hu
      have b := hlo u (h.W₃sub hu)
      have : k * (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 12 + ζl) ≤ k * (edgeDeg X u + ζl) :=
        a.trans b
      have := Nat.le_of_mul_le_mul_left this hk
      omega
    have hboth := card_both_le_one hST hE h.ne
    have havoid := card_avoid_two X w₁ w₂
    have hnonW : #(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.1 ∉ W₃ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ ∧
        p.2 ∉ W₃) + 3 + 2 * (t + r + #V₀ + 1) ≤ 2 * L := by
      have hsub : #(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.1 ∉ W₃ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ ∧
          p.2 ∉ W₃) ≤ #(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) :=
        card_le_card fun p hp => by
          obtain ⟨hp, a, b, -, c, d, -⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨hp, a, b, c, d⟩
      have A : #(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) +
          edgeDeg X w₁ + edgeDeg X w₂ ≤ #X + 1 := by omega
      have B := Nat.mul_le_mul_left k A
      have := h.nonW
      have key : k * (#(X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) + 3 +
          2 * (t + r + #V₀ + 1)) < k * (2 * L + 1) := by nlinarith
      have := le_of_mul_lt_mul_succ key
      omega
    have hexc₃ : ∀ u ∈ W₃, edgeDeg X u + 2 * #V₀ + (t + r) + 1 ≤ L + Tt := by
      intro u hu
      have a := h.exc₃ u hu
      have b := hup u (h.W₃sub hu)
      have : k * (2 * (edgeDeg X u + 2 * #V₀ + (t + r) + 1)) < k * (2 * L + 2 * Tt + 1) := by
        nlinarith
      have := le_of_mul_lt_mul_succ this
      omega
    have hbigX : W₃.Nonempty → 2 * L + 2 * #V₀ + 3 ≤ #X := by
      intro hne
      have a := h.big hne
      have : k * (2 * L + 2 * #V₀ + 3) < k * (#X + 1) := by nlinarith
      have := le_of_mul_lt_mul_succ this
      omega
    have hV₀Tt : W₃.Nonempty → #V₀ ≤ Tt := fun hne => by have := hbigX hne; omega
    have hTtle : Tt + (t + r) + #V₀ + 1 ≤ L := by
      have := h.size
      have : k * (2 * Tt + 2 * (t + r) + 2 * #V₀ + 2) < k * (2 * L + 1) := by nlinarith
      have := le_of_mul_lt_mul_succ this
      omega
    have hfill : rowPair S w₁ w₂ ∈ X → ∃ e ∈ X, e.1 ≠ w₁ ∧ e.1 ≠ w₂ ∧ e.2 ≠ w₁ ∧ e.2 ≠ w₂ ∧
        (e.1 ∈ Acl ∨ e.2 ∈ Acl ∨ ∀ u ∈ W₃, e.1 ≠ u ∧ e.2 ≠ u) := by
      intro hw
      set Av := X.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ with hAv
      have hb1 : 1 ≤ #(X.filter fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) :=
        card_pos.mpr ⟨_, mem_filter.mpr ⟨hw, rowPair_at S w₁ w₂, rowPair_other S w₁ w₂⟩⟩
      -- pairs of `Av` at the vertex of `W₃` with the other end in `V₀`
      set Bd := Av.filter fun p => (p.1 ∈ W₃ ∧ p.2 ∈ V₀) ∨ (p.2 ∈ W₃ ∧ p.1 ∈ V₀) with hBd
      have hBdc : #Bd ≤ #V₀ := card_pairs_at_le hST h.W₃card
        (fun p hp => hE p (mem_filter.mp (mem_filter.mp hp).1).1)
        (fun p hp => (mem_filter.mp hp).2)
      have hAvc : #Bd < #Av := by
        rcases W₃.eq_empty_or_nonempty with h0 | hne
        · have : Bd = ∅ := by
            rw [hBd, filter_eq_empty_iff]
            intro p _
            simp [h0]
          rw [this, card_empty]
          omega
        · have := hbigX hne
          omega
      obtain ⟨p, hpAv, hpBd⟩ := exists_mem_notMem_of_card_lt_card hAvc
      obtain ⟨hpX, a1, a2, a3, a4⟩ := mem_filter.mp hpAv
      refine ⟨p, hpX, a1, a2, a3, a4, ?_⟩
      by_cases hu : ∀ u ∈ W₃, p.1 ≠ u ∧ p.2 ≠ u
      · exact Or.inr (Or.inr hu)
      push Not at hu
      obtain ⟨u, huW, hu⟩ := hu
      have hn : ¬ ((p.1 ∈ W₃ ∧ p.2 ∈ V₀) ∨ (p.2 ∈ W₃ ∧ p.1 ∈ V₀)) := fun hh =>
        hpBd (mem_filter.mpr ⟨hpAv, hh⟩)
      by_cases h1 : p.1 = u
      · have : p.2 ∉ V₀ := fun h2 => hn (Or.inl ⟨h1 ▸ huW, h2⟩)
        exact Or.inr (Or.inl (((hends p hpX).2.resolve_right this)))
      · have h2 := hu h1
        have : p.1 ∉ V₀ := fun h1' => hn (Or.inr ⟨h2 ▸ huW, h1'⟩)
        exact Or.inl ((hends p hpX).1.resolve_right this)
    obtain ⟨Mc, Cc, h1, h2, h3, h4, h5, -⟩ := crit_classes_two hST (equitableMatchings hST) X hE
      hends hAV w₁ w₂ hw₁ h.w₂mem h.ne W₃ h.W₃sub h.W₃₁ h.W₃₂ h.W₃card (N := L) (Tt := Tt)
      (P := t + r) (δ := c₀) (gap := t + r + #V₀ + 2) hTt h.two h.card hd₁ hd₂ hcl hgap le_rfl
      (by have := h.cl; omega) hload₁ hload₂ hload₃ hnonW hexc₃ hV₀Tt hTtle hfill
    refine ⟨Mc, Cc, h1, h2, h3, h4, fun s hs => ⟨(h5 s hs).1, fun w hw => ?_⟩⟩
    rcases mem_insert.mp hw with rfl | hw
    · exact (h5 s hs).2.1
    · rw [mem_singleton.mp hw]; exact (h5 s hs).2.2

end Crit

end CKLOT
