/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritTwoBasic
public import CKLOTTwoCliques.TwoCliques.CritOneMain

/-!
# Lemma 3.3.3 (CKLOT) with two or three high-degree vertices

`crit_classes_two`: `W* = {w₁, w₂} ∪ W₃` with `W₀ = {w₁, w₂}` and `|W₃| ≤ 1`. The reserved
classes of the first step are
* the special classes `{w₁ z, w₂ φ(z)}`, `z ∈ Z₁` (`exists_pairing`), which absorb all edges
  between `w₁` or `w₂` and `V₀` except `w₁w₂`;
* the classes `{u y, w₁ γ}` for the edges `uy` between `u ∈ W₃` and `V₀ \ {w₁, w₂}` (`γ` a
  cluster neighbour of `w₁`);
* if `w₁w₂` is an edge, the class `{w₁w₂, e₀}` with a filler edge `e₀`.
The rest is decomposed by `crit_classes_combine`. Every class has exactly two `AB`-connections.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two vertex-disjoint pairs form a matching of size two. -/
theorem two_pair_class {a b : V × V}
    (h : ∀ x, (x = a.1 ∨ x = a.2) → x ≠ b.1 ∧ x ≠ b.2) :
    #({a, b} : Finset (V × V)) = 2 ∧
      ∀ p ∈ ({a, b} : Finset (V × V)), ∀ p' ∈ ({a, b} : Finset (V × V)), p ≠ p' →
        p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
  have hab : a ≠ b := fun he => (h a.1 (Or.inl rfl)).1 (by rw [he])
  refine ⟨card_pair hab, ?_⟩
  intro p hp p' hp' hpp
  simp only [mem_insert, mem_singleton] at hp hp'
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
  · exact absurd rfl hpp
  · exact ⟨(h _ (Or.inl rfl)).1, (h _ (Or.inr rfl)).2⟩
  · exact ⟨fun e => (h _ (Or.inl rfl)).1 e.symm, fun e => (h _ (Or.inr rfl)).2 e.symm⟩
  · exact absurd rfl hpp

/-- The excess bound of the core of Lemma 3.3.3 (with a third high-degree vertex). -/
theorem excess_three {a0 a1 a2 N K Tt P m b d1 d2 du Vn : ℕ} (h0 : a0 + P + m + b ≤ d1)
    (h1 : a1 + P + b ≤ d2) (h2 : a2 ≤ du) (hd1 : d1 ≤ N) (hd2 : d2 ≤ N) (hK : K = P + m + b)
    (hm : m ≤ Vn) (hexc : du + 2 * Vn + P + 1 ≤ N + Tt) (hb : b ≤ 1) (hKN : K ≤ N)
    (hVT : Vn ≤ Tt) :
    a0 - (N - K) + (a1 - (N - K)) + (a2 - (N - K)) ≤ Tt := by
  omega

/-- The excess bound of the core of Lemma 3.3.3 (no third high-degree vertex). -/
theorem excess_two {a0 a1 a2 N K Tt P m b d1 d2 : ℕ} (h0 : a0 + P + m + b ≤ d1)
    (h1 : a1 + P + b ≤ d2) (h2 : a2 ≤ 0) (hd1 : d1 ≤ N) (hd2 : d2 ≤ N) (hK : K = P + m + b)
    (hm : m = 0) (hKN : K ≤ N) :
    a0 - (N - K) + (a1 - (N - K)) + (a2 - (N - K)) ≤ Tt := by
  omega

set_option maxHeartbeats 4000000 in
/-- **Lemma 3.3.3 (two or three high-degree vertices, two connections per class).** -/
theorem crit_classes_two {S T Acl V₀ : Finset V} (hST : Disjoint S T)
    (hcol : EquitableMatchings S T) (E : Finset (V × V)) (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T)
    (hends : ∀ p ∈ E, (p.1 ∈ Acl ∨ p.1 ∈ V₀) ∧ (p.2 ∈ Acl ∨ p.2 ∈ V₀)) (hAV : Disjoint Acl V₀)
    (w₁ w₂ : V) (hw₁ : w₁ ∈ V₀) (hw₂ : w₂ ∈ V₀) (hw₁₂ : w₁ ≠ w₂)
    (W₃ : Finset V) (hW₃ : W₃ ⊆ V₀) (hW₃₁ : w₁ ∉ W₃) (hW₃₂ : w₂ ∉ W₃) (hW₃1 : #W₃ ≤ 1)
    {N Tt P δ gap : ℕ}
    (hEcard : #E = 2 * N + 2 * Tt) (hP2 : 2 ≤ P) (hV₀P : #V₀ ≤ P)
    (hd₁ : edgeDeg E w₁ ≤ N) (hd₂ : edgeDeg E w₂ ≤ N)
    (hcl : ∀ v ∈ Acl, edgeDeg E v ≤ δ)
    (hgap : ∀ v ∈ V₀, v ≠ w₁ → v ≠ w₂ → v ∉ W₃ → edgeDeg E v + gap ≤ N)
    (hgapK : P + #V₀ + 2 ≤ gap) (hδN : δ + P + #V₀ + 2 ≤ N)
    (hload₁ : 2 * δ + 2 * P + 3 * #V₀ + 12 ≤ edgeDeg E w₁)
    (hload₂ : 2 * δ + 2 * P + 3 * #V₀ + 12 ≤ edgeDeg E w₂)
    (hload₃ : ∀ u ∈ W₃, 2 * δ + 2 * P + 3 * #V₀ + 12 ≤ edgeDeg E u)
    (hnonW : #(E.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.1 ∉ W₃ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ ∧
      p.2 ∉ W₃) + 3 + 2 * (P + #V₀ + 1) ≤ 2 * N)
    (hexc₃ : ∀ u ∈ W₃, edgeDeg E u + 2 * #V₀ + P + 1 ≤ N + Tt)
    (hV₀Tt : W₃.Nonempty → #V₀ ≤ Tt)
    (hTt : Tt + P + #V₀ + 1 ≤ N)
    (hfill : rowPair S w₁ w₂ ∈ E → ∃ e ∈ E, e.1 ≠ w₁ ∧ e.1 ≠ w₂ ∧ e.2 ≠ w₁ ∧ e.2 ≠ w₂ ∧
      (e.1 ∈ Acl ∨ e.2 ∈ Acl ∨ ∀ u ∈ W₃, e.1 ≠ u ∧ e.2 ≠ u)) :
    ∃ (Mc : ℕ → Finset (V × V)) (Cc : ℕ → Finset (V × V × V)),
      (∀ s < N, IsClass S T Acl (Mc s) (Cc s)) ∧
      (∀ s < N, Mc s ∪ chPairs S (Cc s) ⊆ E) ∧
      (∀ p ∈ E, ∃ s < N, p ∈ Mc s ∪ chPairs S (Cc s)) ∧
      (∀ s < N, ∀ s' < N, ∀ p, p ∈ Mc s ∪ chPairs S (Cc s) → p ∈ Mc s' ∪ chPairs S (Cc s') →
        s = s') ∧
      (∀ s < P, Cc s = ∅ ∧ edgeDeg (Mc s) w₁ = 1 ∧ edgeDeg (Mc s) w₂ = 1) ∧
      #((range N).filter fun s => (Cc s).Nonempty) = Tt := by
  classical
  set d₁ := edgeDeg E w₁ with hd₁def
  set d₂ := edgeDeg E w₂ with hd₂def
  have hw₁cl : w₁ ∉ Acl := fun h => disjoint_left.mp hAV h hw₁
  have hw₂cl : w₂ ∉ Acl := fun h => disjoint_left.mp hAV h hw₂
  have hV₀cl : ∀ v ∈ V₀, v ∉ Acl := fun v hv h => disjoint_left.mp hAV h hv
  have hdeg0 : ∀ v, v ∉ Acl → v ∉ V₀ → edgeDeg E v = 0 := by
    intro v h1 h2
    rw [edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    intro p hp
    have := hends p hp
    rintro (rfl | rfl)
    · exact this.1.elim h1 h2
    · exact this.2.elim h1 h2
  have hW₃eq : ∀ a ∈ W₃, ∀ b ∈ W₃, a = b := fun a ha b hb => card_le_one.mp hW₃1 a ha b hb
  -- neighbourhoods
  set Nb₁ := nbrsOf E w₁ with hNb₁
  set Nb₂ := nbrsOf E w₂ with hNb₂
  have hNb₁card : #Nb₁ = d₁ := card_nbrsOf hST hE w₁
  have hNb₂card : #Nb₂ = d₂ := card_nbrsOf hST hE w₂
  have hside : ∀ w, 0 < edgeDeg E w → w ∈ S ∨ w ∈ T := by
    intro w hw
    by_contra h
    push Not at h
    have : edgeDeg E w = 0 := by
      rw [edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      intro p hp
      rintro (he | he)
      · exact h.1 (he ▸ (hE p hp).1)
      · exact h.2 (he ▸ (hE p hp).2)
    omega
  have hw₁side := hside w₁ (by omega)
  have hw₂side := hside w₂ (by omega)
  have hmemNb : ∀ w, w ∈ S ∨ w ∈ T → ∀ v, v ∈ nbrsOf E w ↔ rowPair S w v ∈ E :=
    fun w hw v => by rw [mem_nbrsOf hST hE]; exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
  have hNbends : ∀ w, ∀ v ∈ nbrsOf E w, v ∈ Acl ∨ v ∈ V₀ := by
    intro w v hv
    have h := hends _ ((mem_nbrsOf hST hE).mp hv).1
    rcases rowPair_other S w v with h' | h'
    · rw [← h']; exact h.1
    · rw [← h']; exact h.2
  have hNbside : ∀ w, ∀ v ∈ nbrsOf E w, (w ∈ S ∧ v ∈ T) ∨ (w ∈ T ∧ v ∈ S) := by
    intro w v hv
    have hp := hE _ ((mem_nbrsOf hST hE).mp hv).1
    unfold rowPair at hp
    split_ifs at hp with h
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨hp.2, hp.1⟩
  -- the edges between `W₃` and `V₀ \ {w₁, w₂}`
  set TC := E.filter fun p => (p.1 ∈ W₃ ∧ p.2 ∈ V₀ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) ∨
    (p.2 ∈ W₃ ∧ p.1 ∈ V₀ ∧ p.1 ≠ w₁ ∧ p.1 ≠ w₂) with hTC
  have hTCmem : ∀ p, p ∈ TC ↔ p ∈ E ∧ ((p.1 ∈ W₃ ∧ p.2 ∈ V₀ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) ∨
      (p.2 ∈ W₃ ∧ p.1 ∈ V₀ ∧ p.1 ≠ w₁ ∧ p.1 ≠ w₂)) := fun p => mem_filter
  set m := #TC with hm
  have hmV₀ : m ≤ #V₀ := card_pairs_at_le hST hW₃1 (fun p hp => hE p ((hTCmem p).mp hp).1)
    (fun p hp => by
      rcases ((hTCmem p).mp hp).2 with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr ⟨h.1, h.2.1⟩)
  have hTCends : ∀ p ∈ TC, p.1 ∈ V₀ ∧ p.2 ∈ V₀ ∧ p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂ := by
    intro p hp
    rcases ((hTCmem p).mp hp).2 with h | h
    · exact ⟨hW₃ h.1, h.2.1, fun e => hW₃₁ (e ▸ h.1), fun e => hW₃₂ (e ▸ h.1), h.2.2.1,
        h.2.2.2⟩
    · exact ⟨h.2.1, hW₃ h.1, h.2.2.1, h.2.2.2, fun e => hW₃₁ (e ▸ h.1),
        fun e => hW₃₂ (e ▸ h.1)⟩
  -- the cluster neighbours of `w₁` for the classes of `TC`
  set C₁ := Nb₁.filter (· ∈ Acl) with hC₁
  have hC₁card : d₁ ≤ #C₁ + #V₀ := by
    have h1 : Nb₁ ⊆ C₁ ∪ V₀ := fun v hv => by
      rcases hNbends w₁ v hv with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
      · exact mem_union_right _ h
    have := card_le_card h1
    have := card_union_le C₁ V₀
    omega
  obtain ⟨Γ, -, hΓC, hΓcard⟩ := exists_subsuperset_card_eq (empty_subset C₁)
    (by simp : #(∅ : Finset V) ≤ m) (by omega : m ≤ #C₁)
  have hΓcl : ∀ g ∈ Γ, g ∈ Acl := fun g hg => (mem_filter.mp (hΓC hg)).2
  have hΓNb : ∀ g ∈ Γ, g ∈ Nb₁ := fun g hg => (mem_filter.mp (hΓC hg)).1
  -- the pairing
  set Y₁ := (Nb₁.filter (· ∈ V₀)).erase w₂ with hY₁
  set Y₂ := (Nb₂.filter (· ∈ V₀)).erase w₁ with hY₂
  have hY₁V : #Y₁ ≤ P := (card_le_card fun v hv =>
    (mem_filter.mp (mem_erase.mp hv).2).2).trans hV₀P
  have hY₂V : #Y₂ ≤ P := (card_le_card fun v hv =>
    (mem_filter.mp (mem_erase.mp hv).2).2).trans hV₀P
  have hN₁card : P ≤ #((Nb₁.erase w₂) \ Γ) := by
    have h1 := card_le_card (show Nb₁ ⊆ insert w₂ ((Nb₁.erase w₂) \ Γ ∪ Γ) from fun v hv => by
      by_cases h : v = w₂
      · exact mem_insert.mpr (Or.inl h)
      · refine mem_insert_of_mem ?_
        by_cases hg : v ∈ Γ
        · exact mem_union_right _ hg
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h, hv⟩, hg⟩))
    have h2 := card_insert_le w₂ ((Nb₁.erase w₂) \ Γ ∪ Γ)
    have h3 := card_union_le ((Nb₁.erase w₂) \ Γ) Γ
    omega
  have hN₂card : P ≤ #(Nb₂.erase w₁) := by
    have := card_le_card (show Nb₂ ⊆ insert w₁ (Nb₂.erase w₁) from fun v hv => by
      by_cases h : v = w₁
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨h, hv⟩))
    have := card_insert_le w₁ (Nb₂.erase w₁)
    omega
  obtain ⟨Z₁, Z₂, φ, hYZ₁, hZN₁, hYZ₂, hZN₂, hZ₁card, hφ, hφinj, hφsurj⟩ :=
    exists_pairing ((Nb₁.erase w₂) \ Γ) (Nb₂.erase w₁) Y₁ Y₂ P
      (fun v hv => by
        obtain ⟨hv2, hv⟩ := mem_erase.mp hv
        obtain ⟨hvN, hvV⟩ := mem_filter.mp hv
        exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv2, hvN⟩, fun hg => hV₀cl v hvV (hΓcl v hg)⟩)
      (fun v hv => by
        obtain ⟨hv1, hv⟩ := mem_erase.mp hv
        exact mem_erase.mpr ⟨hv1, (mem_filter.mp hv).1⟩)
      hY₁V hY₂V hN₁card hN₂card hP2
  have hZ₁N : ∀ z ∈ Z₁, z ∈ Nb₁ ∧ z ≠ w₂ ∧ z ∉ Γ := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp (hZN₁ hz)
    exact ⟨(mem_erase.mp h1).2, (mem_erase.mp h1).1, h2⟩
  have hZ₂N : ∀ y ∈ Z₂, y ∈ Nb₂ ∧ y ≠ w₁ := fun y hy =>
    ⟨(mem_erase.mp (hZN₂ hy)).2, (mem_erase.mp (hZN₂ hy)).1⟩
  -- enumerations
  set ez := Z₁.equivFin with hez
  set zz : ℕ → V := fun s => if h : s < P then (ez.symm ⟨s, by omega⟩).1 else w₁ with hzz
  have hzzZ : ∀ s < P, zz s ∈ Z₁ := fun s hs => by simp [hzz, hs]
  have hzzinj : ∀ s < P, ∀ s' < P, zz s = zz s' → s = s' := by
    intro s hs s' hs' he
    simp only [hzz, hs, hs', dif_pos] at he
    have := ez.symm.injective (Subtype.ext he)
    simpa using this
  set eT := TC.equivFin with heT
  set tc : ℕ → V × V := fun k => if h : k < m then (eT.symm ⟨k, h⟩).1 else (w₁, w₁) with htc
  have htcT : ∀ k < m, tc k ∈ TC := fun k hk => by simp [htc, hk]
  have htcinj : ∀ k < m, ∀ k' < m, tc k = tc k' → k = k' := by
    intro k hk k' hk' he
    simp only [htc, hk, hk', dif_pos] at he
    have := eT.symm.injective (Subtype.ext he)
    simpa using this
  have htcsurj : ∀ c ∈ TC, ∃ k < m, tc k = c := by
    intro c hc
    have hlt : (eT ⟨c, hc⟩).val < m := (eT ⟨c, hc⟩).isLt
    refine ⟨_, hlt, ?_⟩
    simp only [htc, hlt, dif_pos]
    have : (⟨(eT ⟨c, hc⟩).val, hlt⟩ : Fin m) = eT ⟨c, hc⟩ := rfl
    rw [this, Equiv.symm_apply_apply]
  set eG := Γ.equivFin with heG
  set gm : ℕ → V := fun k => if h : k < m then (eG.symm ⟨k, by omega⟩).1 else w₁ with hgm
  have hgmG : ∀ k < m, gm k ∈ Γ := fun k hk => by simp [hgm, hk]
  have hgminj : ∀ k < m, ∀ k' < m, gm k = gm k' → k = k' := by
    intro k hk k' hk' he
    simp only [hgm, hk, hk', dif_pos] at he
    have := eG.symm.injective (Subtype.ext he)
    simpa using this
  -- the filler
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = if rowPair S w₁ w₂ ∈ E then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : V × V, rowPair S w₁ w₂ ∈ E → e₀ ∈ E ∧ e₀.1 ≠ w₁ ∧ e₀.1 ≠ w₂ ∧
      e₀.2 ≠ w₁ ∧ e₀.2 ≠ w₂ ∧ (e₀.1 ∈ Acl ∨ e₀.2 ∈ Acl ∨ ∀ u ∈ W₃, e₀.1 ≠ u ∧ e₀.2 ≠ u) := by
    by_cases h : rowPair S w₁ w₂ ∈ E
    · obtain ⟨e, he⟩ := hfill h
      exact ⟨e, fun _ => he⟩
    · exact ⟨(w₁, w₁), fun h' => absurd h' h⟩
  have he₀TC : rowPair S w₁ w₂ ∈ E → e₀ ∉ TC := by
    intro h hT
    obtain ⟨-, -, -, -, -, h6⟩ := he₀ h
    have h1 := hTCends e₀ hT
    rcases h6 with h6 | h6 | h6
    · exact hV₀cl _ h1.1 h6
    · exact hV₀cl _ h1.2.1 h6
    · rcases ((hTCmem e₀).mp hT).2 with h' | h'
      · exact (h6 _ h'.1).1 rfl
      · exact (h6 _ h'.1).2 rfl
  -- the reserved classes
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = P + m + b := ⟨_, rfl⟩
  have hKN : K + Tt ≤ N := by
    have : b ≤ 1 := by rw [hb]; split_ifs <;> omega
    omega
  set Q : ℕ → Finset (V × V) := fun s =>
    if s < P then {rowPair S w₁ (zz s), rowPair S w₂ (φ (zz s))}
    else if s < P + m then {tc (s - P), rowPair S w₁ (gm (s - P))}
    else {rowPair S w₁ w₂, e₀} with hQ
  have hQA : ∀ s < P, Q s = {rowPair S w₁ (zz s), rowPair S w₂ (φ (zz s))} := fun s hs => by
    simp [hQ, hs]
  have hQC : ∀ s, P ≤ s → s < P + m → Q s = {tc (s - P), rowPair S w₁ (gm (s - P))} :=
    fun s h1 h2 => by simp [hQ, show ¬ s < P by omega, h2]
  have hQE : ∀ s, P + m ≤ s → Q s = {rowPair S w₁ w₂, e₀} :=
    fun s h1 => by simp [hQ, show ¬ s < P by omega, show ¬ s < P + m by omega]
  have hbK : ∀ s < K, P + m ≤ s → rowPair S w₁ w₂ ∈ E := by
    intro s hs h1
    by_contra h
    rw [hK, hb, if_neg h] at hs
    omega
  -- ends of the pairs
  have ends_rp : ∀ w v x, (x = (rowPair S w v).1 ∨ x = (rowPair S w v).2) → x = w ∨ x = v :=
    fun w v x h => rowPair_ends h
  have disj_of : ∀ (a b : V × V) (x₁ y₁ x₂ y₂ : V),
      (∀ x, (x = a.1 ∨ x = a.2) → x = x₁ ∨ x = y₁) →
      (∀ x, (x = b.1 ∨ x = b.2) → x = x₂ ∨ x = y₂) →
      (x₁ ≠ x₂ ∧ x₁ ≠ y₂ ∧ y₁ ≠ x₂ ∧ y₁ ≠ y₂) →
      ∀ x, (x = a.1 ∨ x = a.2) → x ≠ b.1 ∧ x ≠ b.2 := by
    intro a b x₁ y₁ x₂ y₂ ha hb h x hx
    have hx' := ha x hx
    have key : ∀ z, (z = b.1 ∨ z = b.2) → x ≠ z := by
      intro z hz hxz
      have hz' := hb z hz
      rw [← hxz] at hz'
      rcases hx' with h1 | h1 <;> rcases hz' with h2 | h2
      · exact h.1 (h1.symm.trans h2)
      · exact h.2.1 (h1.symm.trans h2)
      · exact h.2.2.1 (h1.symm.trans h2)
      · exact h.2.2.2 (h1.symm.trans h2)
    exact ⟨key b.1 (Or.inl rfl), key b.2 (Or.inr rfl)⟩
  have triv : ∀ q : V × V, ∀ x, (x = q.1 ∨ x = q.2) → x = q.1 ∨ x = q.2 := fun _ _ h => h
  -- the reserved classes are matchings of two pairs of `E`
  have hQclass : ∀ s < K, Q s ⊆ E ∧ #(Q s) = 2 ∧
      ∀ p ∈ Q s, ∀ p' ∈ Q s, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2 := by
    intro s hs
    by_cases h1 : s < P
    · rw [hQA s h1]
      have hz := hzzZ s h1
      obtain ⟨hzN, hzw₂, -⟩ := hZ₁N _ hz
      have hφz := hφ _ hz
      obtain ⟨hyN, hyw₁⟩ := hZ₂N _ hφz.1
      refine ⟨fun p hp => ?_, two_pair_class (disj_of _ _ w₁ (zz s) w₂ (φ (zz s))
        (ends_rp _ _) (ends_rp _ _) ⟨hw₁₂, fun e => hyw₁ e.symm, hzw₂,
          fun e => hφz.2 e.symm⟩)⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact (hmemNb w₁ hw₁side _).mp hzN
      · exact (hmemNb w₂ hw₂side _).mp hyN
    by_cases h2 : s < P + m
    · rw [hQC s (by omega) h2]
      have hc := htcT (s - P) (by omega)
      have hg := hgmG (s - P) (by omega)
      have hce := hTCends _ hc
      have hgA := hΓcl _ hg
      refine ⟨fun p hp => ?_, two_pair_class (disj_of _ _ (tc (s - P)).1 (tc (s - P)).2 w₁
        (gm (s - P)) (triv _) (ends_rp _ _) ⟨hce.2.2.1,
          fun e => hV₀cl _ hce.1 (by rw [e]; exact hgA), hce.2.2.2.2.1,
          fun e => hV₀cl _ hce.2.1 (by rw [e]; exact hgA)⟩)⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ((hTCmem _).mp hc).1
      · exact (hmemNb w₁ hw₁side _).mp (hΓNb _ hg)
    · rw [hQE s (by omega)]
      have hbE := hbK s hs (by omega)
      obtain ⟨he₀E, h1', h2', h3', h4', -⟩ := he₀ hbE
      refine ⟨fun p hp => ?_, two_pair_class (disj_of _ _ w₁ w₂ e₀.1 e₀.2 (ends_rp _ _)
        (triv _) ⟨fun e => h1' e.symm, fun e => h3' e.symm, fun e => h2' e.symm,
          fun e => h4' e.symm⟩)⟩
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hbE
      · exact he₀E
  -- pairs at a vertex versus pairs avoiding it
  have notat : ∀ w v (q : V × V), q.1 ≠ w → q.2 ≠ w → rowPair S w v ≠ q := by
    intro w v q h1 h2 he
    rcases rowPair_at S w v with h | h
    · exact h1 (he ▸ h)
    · exact h2 (he ▸ h)
  have hTCw : ∀ c ∈ TC, c.1 ≠ w₁ ∧ c.2 ≠ w₁ ∧ c.1 ≠ w₂ ∧ c.2 ≠ w₂ := fun c hc =>
    ⟨(hTCends c hc).2.2.1, (hTCends c hc).2.2.2.2.1, (hTCends c hc).2.2.2.1,
      (hTCends c hc).2.2.2.2.2⟩
  -- the reserved classes are pairwise disjoint
  have hQdisj : ∀ s < K, ∀ s' < K, s ≠ s' → Disjoint (Q s) (Q s') := by
    have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
    intro s hs s' hs' hne
    rw [disjoint_left]
    intro p hp hp'
    apply hne
    by_cases h1 : s < P <;> by_cases h1' : s' < P
    · rw [hQA s h1] at hp
      rw [hQA s' h1'] at hp'
      simp only [mem_insert, mem_singleton] at hp hp'
      have hz := hzzZ s h1
      have hz' := hzzZ s' h1'
      have hy := (hZ₂N _ (hφ _ hz).1).2
      have hy' := (hZ₂N _ (hφ _ hz').1).2
      rcases hp with rfl | rfl <;> rcases hp' with he | he
      · exact hzzinj s h1 s' h1' (rowPair_left_inj he)
      · rcases rowPair_eq_cases he with h | h
        · exact absurd h.1 hw₁₂
        · exact absurd h.1.symm hy'
      · rcases rowPair_eq_cases he with h | h
        · exact absurd h.1.symm hw₁₂
        · exact absurd h.2 hy
      · exact hzzinj s h1 s' h1' (hφinj hz hz' (rowPair_left_inj he))
    · -- `s` special, `s'` not
      exfalso
      rw [hQA s h1] at hp
      have hz := hzzZ s h1
      obtain ⟨-, hzw₂, hzΓ⟩ := hZ₁N _ hz
      have hy := (hZ₂N _ (hφ _ hz).1).2
      simp only [mem_insert, mem_singleton] at hp
      by_cases h2' : s' < P + m
      · rw [hQC s' (by omega) h2'] at hp'
        simp only [mem_insert, mem_singleton] at hp'
        have hc := hTCw _ (htcT (s' - P) (by omega))
        have hg := hgmG (s' - P) (by omega)
        rcases hp with rfl | rfl <;> rcases hp' with he | he
        · exact notat _ _ _ hc.1 hc.2.1 he
        · exact hzΓ (rowPair_left_inj he ▸ hg)
        · exact notat _ _ _ hc.2.2.1 hc.2.2.2 he
        · rcases rowPair_eq_cases he with h | h
          · exact hw₁₂ h.1.symm
          · exact hw₂cl (h.1 ▸ hΓcl _ hg)
      · rw [hQE s' (by omega)] at hp'
        simp only [mem_insert, mem_singleton] at hp'
        obtain ⟨-, e1, e2, e3, e4, -⟩ := he₀ (hbK s' hs' (by omega))
        rcases hp with rfl | rfl <;> rcases hp' with he | he
        · exact hzw₂ (rowPair_left_inj he)
        · exact notat _ _ _ e1 e3 he
        · rcases rowPair_eq_cases he with h | h
          · exact hw₁₂ h.1.symm
          · exact hy h.2
        · exact notat _ _ _ e2 e4 he
    · -- `s'` special, `s` not (symmetric)
      exfalso
      rw [hQA s' h1'] at hp'
      have hz := hzzZ s' h1'
      obtain ⟨-, hzw₂, hzΓ⟩ := hZ₁N _ hz
      have hy := (hZ₂N _ (hφ _ hz).1).2
      simp only [mem_insert, mem_singleton] at hp'
      by_cases h2 : s < P + m
      · rw [hQC s (by omega) h2] at hp
        simp only [mem_insert, mem_singleton] at hp
        have hc := hTCw _ (htcT (s - P) (by omega))
        have hg := hgmG (s - P) (by omega)
        rcases hp' with rfl | rfl <;> rcases hp with he | he
        · exact notat _ _ _ hc.1 hc.2.1 he
        · exact hzΓ (rowPair_left_inj he ▸ hg)
        · exact notat _ _ _ hc.2.2.1 hc.2.2.2 he
        · rcases rowPair_eq_cases he with h | h
          · exact hw₁₂ h.1.symm
          · exact hw₂cl (h.1 ▸ hΓcl _ hg)
      · rw [hQE s (by omega)] at hp
        simp only [mem_insert, mem_singleton] at hp
        obtain ⟨-, e1, e2, e3, e4, -⟩ := he₀ (hbK s hs (by omega))
        rcases hp' with rfl | rfl <;> rcases hp with he | he
        · exact hzw₂ (rowPair_left_inj he)
        · exact notat _ _ _ e1 e3 he
        · rcases rowPair_eq_cases he with h | h
          · exact hw₁₂ h.1.symm
          · exact hy h.2
        · exact notat _ _ _ e2 e4 he
    · by_cases h2 : s < P + m <;> by_cases h2' : s' < P + m
      · rw [hQC s (by omega) h2] at hp
        rw [hQC s' (by omega) h2'] at hp'
        simp only [mem_insert, mem_singleton] at hp hp'
        have hc := hTCw _ (htcT (s - P) (by omega))
        have hc' := hTCw _ (htcT (s' - P) (by omega))
        rcases hp with rfl | rfl <;> rcases hp' with he | he
        · have := htcinj _ (by omega) _ (by omega) he; omega
        · exact absurd he.symm (notat _ _ _ hc.1 hc.2.1)
        · exact absurd he (notat _ _ _ hc'.1 hc'.2.1)
        · have := hgminj _ (by omega) _ (by omega) (rowPair_left_inj he); omega
      · exfalso
        rw [hQC s (by omega) h2] at hp
        rw [hQE s' (by omega)] at hp'
        simp only [mem_insert, mem_singleton] at hp hp'
        have hbE := hbK s' hs' (by omega)
        obtain ⟨-, e1, e2, e3, e4, -⟩ := he₀ hbE
        have hc := htcT (s - P) (by omega)
        have hg := hgmG (s - P) (by omega)
        have hcw := hTCw _ hc
        rcases hp with rfl | rfl <;> rcases hp' with he | he
        · exact notat _ _ _ hcw.1 hcw.2.1 he.symm
        · exact he₀TC hbE (he ▸ hc)
        · exact hw₂cl (rowPair_left_inj he ▸ hΓcl _ hg)
        · exact notat _ _ _ e1 e3 he
      · exfalso
        rw [hQE s (by omega)] at hp
        rw [hQC s' (by omega) h2'] at hp'
        simp only [mem_insert, mem_singleton] at hp hp'
        have hbE := hbK s hs (by omega)
        obtain ⟨-, e1, e2, e3, e4, -⟩ := he₀ hbE
        have hc := htcT (s' - P) (by omega)
        have hg := hgmG (s' - P) (by omega)
        have hcw := hTCw _ hc
        rcases hp' with rfl | rfl <;> rcases hp with he | he
        · exact notat _ _ _ hcw.1 hcw.2.1 he.symm
        · exact he₀TC hbE (he ▸ hc)
        · exact hw₂cl (rowPair_left_inj he ▸ hΓcl _ hg)
        · exact notat _ _ _ e1 e3 he
      · omega
  -- membership in the reserved set
  have hb1 : b ≤ 1 := by rw [hb]; split_ifs <;> omega
  set R := (range K).biUnion Q with hR
  have hzzsurj : ∀ z ∈ Z₁, ∃ s < P, zz s = z := by
    intro z hz
    have hlt : (ez ⟨z, hz⟩).val < P := by have := (ez ⟨z, hz⟩).isLt; omega
    refine ⟨(ez ⟨z, hz⟩).val, hlt, ?_⟩
    simp only [hzz, hlt, dif_pos]
    have : (⟨(ez ⟨z, hz⟩).val, by omega⟩ : Fin #Z₁) = ez ⟨z, hz⟩ := rfl
    rw [this, Equiv.symm_apply_apply]
  have hgmsurj : ∀ g ∈ Γ, ∃ k < m, gm k = g := by
    intro g hg
    have hlt : (eG ⟨g, hg⟩).val < m := by have := (eG ⟨g, hg⟩).isLt; omega
    refine ⟨(eG ⟨g, hg⟩).val, hlt, ?_⟩
    simp only [hgm, hlt, dif_pos]
    have : (⟨(eG ⟨g, hg⟩).val, by omega⟩ : Fin #Γ) = eG ⟨g, hg⟩ := rfl
    rw [this, Equiv.symm_apply_apply]
  have hRA : ∀ z ∈ Z₁, rowPair S w₁ z ∈ R ∧ rowPair S w₂ (φ z) ∈ R := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hzzsurj z hz
    exact ⟨mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), by rw [hQA s hs]; simp⟩,
      mem_biUnion.mpr ⟨s, mem_range.mpr (by omega), by rw [hQA s hs]; simp⟩⟩
  have hRC : ∀ c ∈ TC, c ∈ R := by
    intro c hc
    obtain ⟨k, hk, rfl⟩ := htcsurj c hc
    refine mem_biUnion.mpr ⟨P + k, mem_range.mpr (by omega), ?_⟩
    rw [hQC (P + k) (by omega) (by omega), show P + k - P = k by omega]; simp
  have hRG : ∀ g ∈ Γ, rowPair S w₁ g ∈ R := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := hgmsurj g hg
    refine mem_biUnion.mpr ⟨P + k, mem_range.mpr (by omega), ?_⟩
    rw [hQC (P + k) (by omega) (by omega), show P + k - P = k by omega]; simp
  have hRE : rowPair S w₁ w₂ ∈ E → rowPair S w₁ w₂ ∈ R := by
    intro h
    have hb' : b = 1 := by simp [hb, h]
    refine mem_biUnion.mpr ⟨P + m, mem_range.mpr (by omega), ?_⟩
    rw [hQE (P + m) le_rfl]; simp
  have hRsub : R ⊆ E := fun p hp => by
    obtain ⟨s, hs, hp⟩ := mem_biUnion.mp hp
    exact (hQclass s (mem_range.mp hs)).1 hp
  -- reserved pairs at a vertex with a cluster end
  have hRat : ∀ p ∈ R, ∀ x v, v ∈ Acl → p = rowPair S x v →
      (x = w₁ ∧ (v ∈ Z₁ ∨ v ∈ Γ)) ∨ (x = w₂ ∧ v ∈ Z₂) ∨ v = e₀.1 ∨ v = e₀.2 := by
    intro p hp x v hv hpe
    obtain ⟨s, hs, hp⟩ := mem_biUnion.mp hp
    have hs' := mem_range.mp hs
    have hvV : ∀ y ∈ V₀, v ≠ y := fun y hy he => hV₀cl y hy (he ▸ hv)
    by_cases h1 : s < P
    · rw [hQA s h1] at hp
      simp only [mem_insert, mem_singleton] at hp
      have hz := hzzZ s h1
      rcases hp with rfl | rfl <;> rcases rowPair_eq_cases hpe with h | h
      · exact Or.inl ⟨h.1.symm, Or.inl (h.2 ▸ hz)⟩
      · exact absurd h.1.symm (hvV _ hw₁)
      · exact Or.inr (Or.inl ⟨h.1.symm, h.2 ▸ (hφ _ hz).1⟩)
      · exact absurd h.1.symm (hvV _ hw₂)
    by_cases h2 : s < P + m
    · rw [hQC s (by omega) h2] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · have hce := hTCends _ (htcT (s - P) (by omega))
        rcases rowPair_other S x v with h | h
        · exact (hvV _ hce.1 (by rw [hpe]; exact h.symm)).elim
        · exact (hvV _ hce.2.1 (by rw [hpe]; exact h.symm)).elim
      · rcases rowPair_eq_cases hpe with h | h
        · exact Or.inl ⟨h.1.symm, Or.inr (h.2 ▸ hgmG (s - P) (by omega))⟩
        · exact absurd h.1.symm (hvV _ hw₁)
    · rw [hQE s (by omega)] at hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · rcases rowPair_eq_cases hpe with h | h
        · exact (hw₂cl (h.2 ▸ hv : w₂ ∈ Acl)).elim
        · exact absurd h.1.symm (hvV _ hw₁)
      · rcases rowPair_other S x v with h | h
        · exact Or.inr (Or.inr (Or.inl (hpe ▸ h).symm))
        · exact Or.inr (Or.inr (Or.inr (hpe ▸ h).symm))
  -- the rows
  set u : V := if h : W₃.Nonempty then h.choose else w₁ with hu
  have huW : W₃.Nonempty → u ∈ W₃ := fun h => by simp only [hu, h, dif_pos]; exact h.choose_spec
  have hW₃u : ∀ x ∈ W₃, x = u := fun x hx => hW₃eq x hx u (huW ⟨x, hx⟩)
  set w : Fin 3 → V := fun i => if i = 0 then w₁ else if i = 1 then w₂ else u with hwdef
  have hw0 : w 0 = w₁ := by simp [hwdef]
  have hw1 : w 1 = w₂ := by simp [hwdef]
  have hw2 : w 2 = u := by simp [hwdef]
  have hEsub : E \ R ⊆ E := sdiff_subset
  have hE₁ : ∀ p ∈ E \ R, p.1 ∈ S ∧ p.2 ∈ T := fun p hp => hE p (hEsub hp)
  set nb : Fin 3 → Finset V := fun i =>
    if i = 2 ∧ W₃ = ∅ then ∅ else (nbrsOf (E \ R) (w i)).filter (· ∈ Acl) with hnbdef
  have hnbi : ∀ i, nb i ⊆ (nbrsOf (E \ R) (w i)).filter (· ∈ Acl) := by
    intro i v hv
    simp only [hnbdef] at hv
    split_ifs at hv
    · simp at hv
    · exact hv
  have hnb01 : ∀ i, i ≠ 2 ∨ W₃.Nonempty → nb i = (nbrsOf (E \ R) (w i)).filter (· ∈ Acl) := by
    intro i hi
    simp only [hnbdef]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact hi.ne_empty h2
  have hrowW : ∀ i, w i = w₁ ∨ w i = w₂ ∨ (W₃.Nonempty ∧ w i = u) ∨ nb i = ∅ := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl hw0
    · exact Or.inr (Or.inl hw1)
    · by_cases h : W₃.Nonempty
      · exact Or.inr (Or.inr (Or.inl ⟨h, hw2⟩))
      · refine Or.inr (Or.inr (Or.inr ?_))
        simp [hnbdef, not_nonempty_iff_eq_empty.mp h]
  -- pairs of `E \ R` at the high-degree vertices with an end in `V₀` do not exist
  have hsw : ∀ a c, rowPair S a c ∈ E → (a ∈ S ↔ c ∉ S) := by
    intro a c hac
    have hs := hE _ hac
    by_cases h : a ∈ S
    · have e : rowPair S a c = (a, c) := by simp [rowPair, h]
      rw [e] at hs
      exact ⟨fun _ hc => disjoint_left.mp hST hc hs.2, fun _ => h⟩
    · have e : rowPair S a c = (c, a) := by simp [rowPair, h]
      rw [e] at hs
      exact ⟨fun h' => absurd h' h, fun hc => absurd hs.1 hc⟩
  have hnoV₀ : ∀ x, (x = w₁ ∨ x = w₂ ∨ x ∈ W₃) → ∀ v ∈ V₀, rowPair S x v ∉ E \ R := by
    intro x hx v hv hp
    obtain ⟨hpE, hpR⟩ := mem_sdiff.mp hp
    apply hpR
    rcases hx with hx | hx | hxW
    · rw [hx] at hpE ⊢
      by_cases hv2 : v = w₂
      · rw [hv2] at hpE ⊢
        exact hRE hpE
      · exact (hRA v (hYZ₁ (mem_erase.mpr ⟨hv2, mem_filter.mpr
          ⟨(hmemNb w₁ hw₁side v).mpr hpE, hv⟩⟩))).1
    · rw [hx] at hpE ⊢
      by_cases hv1 : v = w₁
      · rw [hv1] at hpE ⊢
        have hsw' := rowPair_swap (hsw _ _ hpE)
        rw [hsw'] at hpE ⊢
        exact hRE hpE
      · obtain ⟨z, hz, he⟩ := hφsurj v (hYZ₂ (mem_erase.mpr ⟨hv1, mem_filter.mpr
          ⟨(hmemNb w₂ hw₂side v).mpr hpE, hv⟩⟩))
        rw [← he]
        exact (hRA z hz).2
    · have hxV := hW₃ hxW
      have hx1 : x ≠ w₁ := fun e => hW₃₁ (e ▸ hxW)
      have hx2 : x ≠ w₂ := fun e => hW₃₂ (e ▸ hxW)
      by_cases hv1 : v = w₁
      · rw [hv1] at hpE ⊢
        have hsw' := rowPair_swap (hsw _ _ hpE)
        rw [hsw'] at hpE ⊢
        exact (hRA x (hYZ₁ (mem_erase.mpr ⟨hx2, mem_filter.mpr
          ⟨(hmemNb w₁ hw₁side x).mpr hpE, hxV⟩⟩))).1
      by_cases hv2 : v = w₂
      · rw [hv2] at hpE ⊢
        have hsw' := rowPair_swap (hsw _ _ hpE)
        rw [hsw'] at hpE ⊢
        obtain ⟨z, hz, he⟩ := hφsurj x (hYZ₂ (mem_erase.mpr ⟨hx1, mem_filter.mpr
          ⟨(hmemNb w₂ hw₂side x).mpr hpE, hxV⟩⟩))
        rw [← he]
        exact (hRA z hz).2
      · refine hRC _ ((hTCmem _).mpr ⟨hpE, ?_⟩)
        unfold rowPair
        split_ifs
        · exact Or.inl ⟨hxW, hv, hv1, hv2⟩
        · exact Or.inr ⟨hxW, hv, hv1, hv2⟩
  -- the rows are the high-degree vertices
  have hnbmono : ∀ x v, v ∈ nbrsOf (E \ R) x → v ∈ nbrsOf E x := by
    intro x v hv
    obtain ⟨h1, h2⟩ := (mem_nbrsOf hST hE₁).mp hv
    exact (mem_nbrsOf hST hE).mpr ⟨hEsub h1, h2⟩
  have hnb2e : ¬ W₃.Nonempty → nb 2 = ∅ := by
    intro h
    simp [hnbdef, not_nonempty_iff_eq_empty.mp h]
  have hwrow : ∀ i, (nb i).Nonempty → (w i = w₁ ∨ w i = w₂ ∨ w i ∈ W₃) := by
    intro i hi
    rcases hrowW i with h | h | ⟨hW, h⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ huW hW))
    · rw [h] at hi; simp at hi
  have hnbfull : ∀ x, (x = w₁ ∨ x = w₂ ∨ x ∈ W₃) →
      ∃ i, w i = x ∧ nb i = (nbrsOf (E \ R) x).filter (· ∈ Acl) := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact ⟨0, hw0.trans hx.symm, by rw [hnb01 0 (Or.inl (by decide)), hw0, hx]⟩
    · exact ⟨1, hw1.trans hx.symm, by rw [hnb01 1 (Or.inl (by decide)), hw1, hx]⟩
    · have hu' := hW₃u x hx
      exact ⟨2, by rw [hw2, hu'], by rw [hnb01 2 (Or.inr ⟨x, hx⟩), hw2, hu']⟩
  set EW := edgesW S w nb with hEW
  have havoid : ∀ p ∈ (E \ R) \ EW, ∀ x, (x = w₁ ∨ x = w₂ ∨ x ∈ W₃) → p.1 ≠ x ∧ p.2 ≠ x := by
    intro p hp x hx
    obtain ⟨hp1, hpW⟩ := mem_sdiff.mp hp
    by_contra hcon
    rw [not_and_or, not_not, not_not] at hcon
    obtain ⟨v, hv, rfl⟩ := exists_nbr_of_at hST hE₁ hp1 hcon
    rcases hNbends x v (hnbmono x v hv) with hva | hvV
    · obtain ⟨i, hwi, hnbi'⟩ := hnbfull x hx
      apply hpW
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨v, ?_, by rw [hwi]⟩⟩
      rw [hnbi']
      exact mem_filter.mpr ⟨hv, hva⟩
    · exact hnoV₀ x hx v hvV hp1
  have hwside : ∀ i, w i ∈ S ∨ w i ∈ T := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hw0]; exact hw₁side
    · rw [hw1]; exact hw₂side
    · rw [hw2]
      by_cases h : W₃.Nonempty
      · exact hside u (by have := hload₃ u (huW h); omega)
      · have : u = w₁ := by simp [hu, h]
        rw [this]; exact hw₁side
  have hwcl : ∀ i, w i ∉ Acl := by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [hw0]; exact hw₁cl
    · rw [hw1]; exact hw₂cl
    · rw [hw2]
      by_cases h : W₃.Nonempty
      · exact hV₀cl _ (hW₃ (huW h))
      · have : u = w₁ := by simp [hu, h]
        rw [this]; exact hw₁cl
  -- upper bounds for the rows
  have hZ₂img : Z₂ = Z₁.image φ := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, rfl⟩ := hφsurj y hy
      exact mem_image.mpr ⟨z, hz, rfl⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact (hφ z hz).1
  have hZ₂card : #Z₂ = P := by rw [hZ₂img, card_image_of_injOn hφinj, hZ₁card]
  have hnotin : ∀ x v, rowPair S x v ∈ R → v ∉ nbrsOf (E \ R) x := by
    intro x v hR hv
    exact (mem_sdiff.mp ((mem_nbrsOf hST hE₁).mp hv).1).2 hR
  have hub₀ : #(nb 0) + P + m + b ≤ d₁ := by
    have hsub0 : nb 0 ∪ Z₁ ∪ Γ ⊆ Nb₁ := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · rcases mem_union.mp hv with hv | hv
        · have := hnbi 0 hv
          rw [hw0] at this
          exact hnbmono _ _ (mem_filter.mp this).1
        · exact (hZ₁N v hv).1
      · exact hΓNb v hv
    have hd01 : Disjoint (nb 0) Z₁ := by
      rw [disjoint_left]
      intro v hv hz
      have := hnbi 0 hv
      rw [hw0] at this
      exact hnotin _ _ (hRA v hz).1 (mem_filter.mp this).1
    have hd02 : Disjoint (nb 0 ∪ Z₁) Γ := by
      rw [disjoint_left]
      intro v hv hg
      rcases mem_union.mp hv with hv | hv
      · have := hnbi 0 hv
        rw [hw0] at this
        exact hnotin _ _ (hRG v hg) (mem_filter.mp this).1
      · exact (hZ₁N v hv).2.2 hg
    have hcard : #(nb 0 ∪ Z₁ ∪ Γ) = #(nb 0) + P + m := by
      rw [card_union_of_disjoint hd02, card_union_of_disjoint hd01, hZ₁card, hΓcard]
    by_cases hb12 : rowPair S w₁ w₂ ∈ E
    · have hbv : b = 1 := by simp [hb, hb12]
      have hw₂N : w₂ ∈ Nb₁ := (hmemNb w₁ hw₁side w₂).mpr hb12
      have hw₂n : w₂ ∉ nb 0 ∪ Z₁ ∪ Γ := by
        intro h
        rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact hw₂cl (hnbi 0 h |> mem_filter.mp |>.2)
          · exact (hZ₁N _ h).2.1 rfl
        · exact hw₂cl (hΓcl _ h)
      have := card_le_card (insert_subset hw₂N hsub0)
      rw [card_insert_of_notMem hw₂n, hcard] at this
      omega
    · have hbv : b = 0 := by simp [hb, hb12]
      have := card_le_card hsub0
      rw [hcard] at this
      omega
  have hub₁ : #(nb 1) + P + b ≤ d₂ := by
    have hsub1 : nb 1 ∪ Z₂ ⊆ Nb₂ := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · have := hnbi 1 hv
        rw [hw1] at this
        exact hnbmono _ _ (mem_filter.mp this).1
      · exact (hZ₂N v hv).1
    have hd : Disjoint (nb 1) Z₂ := by
      rw [disjoint_left]
      intro v hv hz
      have := hnbi 1 hv
      rw [hw1] at this
      obtain ⟨z, hz', rfl⟩ := hφsurj v hz
      exact hnotin _ _ (hRA z hz').2 (mem_filter.mp this).1
    have hcard : #(nb 1 ∪ Z₂) = #(nb 1) + P := by
      rw [card_union_of_disjoint hd, hZ₂card]
    by_cases hb12 : rowPair S w₁ w₂ ∈ E
    · have hbv : b = 1 := by simp [hb, hb12]
      have hiff : w₂ ∈ S ↔ w₁ ∉ S := by
        have h0 := hsw _ _ hb12
        constructor
        · intro h1 h2; exact h0.mp h2 h1
        · intro h1; by_contra h2; exact h1 (h0.mpr h2)
      have hw₁N : w₁ ∈ Nb₂ := (hmemNb w₂ hw₂side w₁).mpr (by rw [rowPair_swap hiff]; exact hb12)
      have hw₁n : w₁ ∉ nb 1 ∪ Z₂ := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hw₁cl (hnbi 1 h |> mem_filter.mp |>.2)
        · exact (hZ₂N _ h).2 rfl
      have := card_le_card (insert_subset hw₁N hsub1)
      rw [card_insert_of_notMem hw₁n, hcard] at this
      omega
    · have hbv : b = 0 := by simp [hb, hb12]
      have := card_le_card hsub1
      rw [hcard] at this
      omega
  have hub₂ : #(nb 2) ≤ (if W₃.Nonempty then edgeDeg E u else 0) := by
    split_ifs with h
    · rw [← card_nbrsOf hST hE u]
      refine card_le_card fun v hv => ?_
      have := hnbi 2 hv
      rw [hw2] at this
      exact hnbmono _ _ (mem_filter.mp this).1
    · rw [hnb2e h]; simp
  have hm0 : ¬ W₃.Nonempty → m = 0 := by
    intro h
    rw [hm, card_eq_zero, filter_eq_empty_iff]
    intro p _ hp
    rcases hp with hp | hp
    · exact h ⟨_, hp.1⟩
    · exact h ⟨_, hp.1⟩
  -- the combination
  have hKP : K ≤ P + #V₀ + 1 := by omega
  obtain ⟨r', hr'⟩ : ∃ r', r' + K = N := ⟨N - K, Nat.sub_add_cancel (by omega)⟩
  have hNK : N - K = r' := Nat.sub_eq_of_eq_add hr'.symm
  obtain ⟨Mc, Cc, hcls, hsubE, hcov, hdisj, hres, hcount⟩ := crit_classes_combine hST hcol E hE
    (K := K) (N := N) (Tt := Tt) (by omega) Q
    (fun s hs => (hQclass s hs).1) (fun s hs => (hQclass s hs).2.1)
    (fun s hs => (hQclass s hs).2.2) hQdisj w nb
    (fun i => by
      have hsub : nb i ⊆ nbrsOf E (w i) := fun v hv => hnbmono _ _ (mem_filter.mp (hnbi i hv)).1
      rcases hwside i with h | h
      · refine Or.inl ⟨h, fun v hv => ?_⟩
        rcases hNbside (w i) v (hsub hv) with h' | h'
        · exact h'.2
        · exact absurd h'.1 (disjoint_left.mp hST h)
      · refine Or.inr ⟨h, fun v hv => ?_⟩
        rcases hNbside (w i) v (hsub hv) with h' | h'
        · exact absurd h (disjoint_left.mp hST h'.1)
        · exact h'.2)
    (fun i v hv => (mem_filter.mp (hnbi i hv)).2) hwcl
    (fun i i' hi hi' he => by
      have hW : (nb 2).Nonempty → W₃.Nonempty := fun h => by
        by_contra h'
        rw [hnb2e h'] at h
        simp at h
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases i' with rfl | rfl | rfl
      all_goals first
        | rfl
        | (exfalso; rw [hw0, hw1] at he; exact hw₁₂ he)
        | (exfalso; rw [hw1, hw0] at he; exact hw₁₂ he.symm)
        | (exfalso; rw [hw0, hw2] at he; exact hW₃₁ (he ▸ huW (hW hi')))
        | (exfalso; rw [hw2, hw0] at he; exact hW₃₁ (he.symm ▸ huW (hW hi)))
        | (exfalso; rw [hw1, hw2] at he; exact hW₃₂ (he ▸ huW (hW hi')))
        | (exfalso; rw [hw2, hw1] at he; exact hW₃₂ (he.symm ▸ huW (hW hi))))
    (fun i v hv => ((mem_nbrsOf hST hE₁).mp (mem_filter.mp (hnbi i hv)).1).1)
    (fun p hp hpW i hi => havoid p (mem_sdiff.mpr ⟨hp, hpW⟩) (w i) (hwrow i hi))
    hEcard (by omega)
    (fun v => by
      show edgeDeg ((E \ R) \ EW) v + 1 ≤ N - K
      rw [hNK]
      have hsub' : (E \ R) \ EW ⊆ E := fun p hp => hEsub (mem_sdiff.mp hp).1
      have h1 := edgeDeg_mono hsub' v
      by_cases hvx : v = w₁ ∨ v = w₂ ∨ v ∈ W₃
      · have : edgeDeg ((E \ R) \ EW) v = 0 := by
          rw [edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
          intro p hp hpv
          have := havoid p hp v hvx
          rcases hpv with hpv | hpv
          · exact this.1 hpv
          · exact this.2 hpv
        omega
      push Not at hvx
      by_cases hva : v ∈ Acl
      · have := hcl v hva; omega
      by_cases hvv : v ∈ V₀
      · have := hgap v hvv hvx.1 hvx.2.1 hvx.2.2; omega
      · have := hdeg0 v hva hvv; omega)
    (fun i v hv => by
      have hvA : v ∈ Acl := (mem_filter.mp (hnbi i hv)).2
      have hdv := hcl v hvA
      have hx := hwrow i ⟨v, hv⟩
      have hnbeq : nb i = (nbrsOf (E \ R) (w i)).filter (· ∈ Acl) := by
        apply hnb01
        by_cases h2 : i = 2
        · right
          by_contra h'
          rw [h2, hnb2e h'] at hv
          simp at hv
        · left; exact h2
      have hwsi := hwside i
      set x := w i with hxdef
      set U := Z₁ ∪ Γ ∪ Z₂ ∪ {e₀.1, e₀.2} with hU
      have hUcard : #U ≤ 2 * P + #V₀ + 2 := by
        have h1 : #U ≤ #(Z₁ ∪ Γ ∪ Z₂) + #({e₀.1, e₀.2} : Finset V) := card_union_le _ _
        have h2 := card_union_le (Z₁ ∪ Γ) Z₂
        have h3 := card_union_le Z₁ Γ
        have h4 : #({e₀.1, e₀.2} : Finset V) ≤ 2 := card_le_two
        omega
      have hCsub : ((nbrsOf E x).filter (· ∈ Acl)) \ U ⊆ nb i := by
        intro y hy
        obtain ⟨hyC, hyU⟩ := mem_sdiff.mp hy
        obtain ⟨hyN, hyA⟩ := mem_filter.mp hyC
        rw [hnbeq]
        refine mem_filter.mpr ⟨(mem_nbrsOf hST hE₁).mpr ⟨mem_sdiff.mpr
          ⟨((mem_nbrsOf hST hE).mp hyN).1, fun hR => ?_⟩, hwsi⟩, hyA⟩
        apply hyU
        rcases hRat _ hR x y hyA rfl with ⟨-, h | h⟩ | ⟨-, h⟩ | h | h
        · simp [hU, h]
        · simp [hU, h]
        · simp [hU, h]
        · simp [hU, h]
        · simp [hU, h]
      have hCcard : edgeDeg E x ≤ #((nbrsOf E x).filter (· ∈ Acl)) + #V₀ := by
        rw [← card_nbrsOf hST hE x]
        have h1 : nbrsOf E x ⊆ (nbrsOf E x).filter (· ∈ Acl) ∪ V₀ := fun y hy => by
          rcases hNbends x y hy with h | h
          · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
          · exact mem_union_right _ h
        have := card_le_card h1
        have := card_union_le ((nbrsOf E x).filter (· ∈ Acl)) V₀
        omega
      have hlow := card_le_card hCsub
      have hsd := le_card_sdiff U ((nbrsOf E x).filter (· ∈ Acl))
      have hdx : 2 * δ + 2 * P + 3 * #V₀ + 12 ≤ edgeDeg E x := by
        rcases hx with h | h | h
        · rw [h]; exact hload₁
        · rw [h]; exact hload₂
        · exact hload₃ x h
      omega)
    (by
      show ∑ i, #(nb i) % 2 + #((E \ R) \ EW) ≤ 2 * (N - K)
      rw [hNK]
      have hsubN : (E \ R) \ EW ⊆ E.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.1 ∉ W₃ ∧
          p.2 ≠ w₁ ∧ p.2 ≠ w₂ ∧ p.2 ∉ W₃ := by
        intro p hp
        refine mem_filter.mpr ⟨hEsub (mem_sdiff.mp hp).1, ?_⟩
        have a1 := havoid p hp w₁ (Or.inl rfl)
        have a2 := havoid p hp w₂ (Or.inr (Or.inl rfl))
        refine ⟨a1.1, a2.1, fun h => (havoid p hp _ (Or.inr (Or.inr h))).1 rfl, a1.2, a2.2,
          fun h => (havoid p hp _ (Or.inr (Or.inr h))).2 rfl⟩
      have := card_le_card hsubN
      rw [Fin.sum_univ_three]
      have := Nat.mod_lt #(nb 0) (by norm_num : 0 < 2)
      have := Nat.mod_lt #(nb 1) (by norm_num : 0 < 2)
      have := Nat.mod_lt #(nb 2) (by norm_num : 0 < 2)
      omega)
    (by
      rw [Fin.sum_univ_three]
      have hKN' : K ≤ N := by omega
      by_cases h : W₃.Nonempty
      · have h2 := hub₂
        rw [if_pos h] at h2
        exact excess_three hub₀ hub₁ h2 hd₁ hd₂ hK hmV₀ (hexc₃ u (huW h)) hb1 hKN' (hV₀Tt h)
      · have h2 := hub₂
        rw [if_neg h] at h2
        exact excess_two hub₀ hub₁ h2 hd₁ hd₂ hK (hm0 h) hKN')
  refine ⟨Mc, Cc, hcls, hsubE, hcov, hdisj, fun s hs => ?_, hcount⟩
  obtain ⟨hMs, hCs⟩ := hres s (by omega)
  refine ⟨hCs, ?_, ?_⟩ <;> rw [hMs, hQA s hs, edgeDeg_eq_card_filter]
  · have hz := hzzZ s hs
    have hy := (hZ₂N _ (hφ _ hz).1).2
    rw [filter_insert, if_pos (rowPair_at S w₁ _), filter_singleton, if_neg]
    · simp
    · intro h
      rcases rowPair_ends (h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) with e | e
      · exact hw₁₂ e
      · exact hy e.symm
  · have hz := hzzZ s hs
    have hzw := (hZ₁N _ hz).2.1
    rw [filter_insert, if_neg, filter_singleton, if_pos (rowPair_at S w₂ _)]
    · simp
    · intro h
      rcases rowPair_ends (h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) with e | e
      · exact hw₁₂ e.symm
      · exact hzw e.symm

end Crit

end CKLOT
