/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit4

/-!
# Non-critical graphs and balanced slices (CKLOT, §3.2.1)

* `sum_edgeDeg_eq_touch_add_inner`, `card_add_sum_edgeDeg_le`: counting pairs at a vertex set;
* `noncrit_bound`: if `G` is not critical and `U` (`1 ≤ |U| ≤ 3`) consists of vertices of
  degree at least `11D/40` in `G[S, Sᶜ]`, then
  `41D + 40 Σ_{u ∈ U} d(u) < 40 e(S, Sᶜ) + 11|U|D + 80` (the contradiction in the proof of
  Lemma 3.2.1(b6));
* `exists_even_reductions`, `exists_distribution`, `exists_balanced_assignment`: moving few pairs
  between the slices so that every slice has an even number `≥ 2L` of pairs (the first part of
  the proof of Lemma 3.2.1).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Counting pairs at a vertex set -/

theorem sum_edgeDeg_eq_touch_add_inner (P : Finset (V × V)) (hP : ∀ p ∈ P, p.1 ≠ p.2)
    (U : Finset V) :
    ∑ u ∈ U, edgeDeg P u = #(P.filter fun p => p.1 ∈ U ∨ p.2 ∈ U) +
      #(P.filter fun p => p.1 ∈ U ∧ p.2 ∈ U) := by
  unfold edgeDeg
  simp_rw [card_filter]
  rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← card_filter]
  have : U.filter (fun u => p.1 = u ∨ p.2 = u) =
      (if p.1 ∈ U then {p.1} else ∅) ∪ (if p.2 ∈ U then {p.2} else ∅) := by
    ext u
    simp only [mem_filter, mem_union]
    split_ifs with h1 h2 h2 <;> simp only [mem_singleton, notMem_empty] <;>
      constructor <;> intro h <;> aesop
  rw [this]
  have hne := hP p hp
  by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U
  · rw [if_pos h1, if_pos h2, card_union_of_disjoint (disjoint_singleton.mpr hne),
      card_singleton, card_singleton, if_pos (Or.inl h1), if_pos ⟨h1, h2⟩]
  · rw [if_pos h1, if_neg h2, union_empty, card_singleton, if_pos (Or.inl h1),
      if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_pos h2, empty_union, card_singleton, if_pos (Or.inr h2),
      if_neg (fun h => h1 h.1)]
  · rw [if_neg h1, if_neg h2, empty_union, card_empty, if_neg (fun h => h.elim h1 h2),
      if_neg (fun h => h1 h.1)]

theorem card_filter_touch_le (F : Finset (V × V)) (U : Finset V) :
    #(F.filter fun p => p.1 ∈ U ∨ p.2 ∈ U) ≤ ∑ u ∈ U, edgeDeg F u := by
  unfold edgeDeg
  have : F.filter (fun p => p.1 ∈ U ∨ p.2 ∈ U) =
      U.biUnion fun u => F.filter fun p => p.1 = u ∨ p.2 = u := by
    ext p
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hp, h | h⟩
      · exact ⟨p.1, h, hp, Or.inl rfl⟩
      · exact ⟨p.2, h, hp, Or.inr rfl⟩
    · rintro ⟨u, hu, hp, h | h⟩
      · exact ⟨hp, Or.inl (h ▸ hu)⟩
      · exact ⟨hp, Or.inr (h ▸ hu)⟩
  rw [this]
  exact card_biUnion_le

/-- For `F ⊆ P`: `e(F) + Σ_{u ∈ U} d_P(u) ≤ e(P) + Σ_{u ∈ U} d_F(u) + e(P[U])`. -/
theorem card_add_sum_edgeDeg_le {P F : Finset (V × V)} (hFP : F ⊆ P) (hP : ∀ p ∈ P, p.1 ≠ p.2)
    (U : Finset V) :
    #F + ∑ u ∈ U, edgeDeg P u ≤
      #P + ∑ u ∈ U, edgeDeg F u + #(P.filter fun p => p.1 ∈ U ∧ p.2 ∈ U) := by
  rw [sum_edgeDeg_eq_touch_add_inner P hP U]
  have h1 := card_filter_touch_le F U
  have h2 := card_filter_add_card_filter_not (s := F)
    (fun p : V × V => p.1 ∈ U ∨ p.2 ∈ U)
  have h3 := card_filter_add_card_filter_not (s := P)
    (fun p : V × V => p.1 ∈ U ∨ p.2 ∈ U)
  have h4 : #(F.filter fun p => ¬ (p.1 ∈ U ∨ p.2 ∈ U)) ≤
      #(P.filter fun p => ¬ (p.1 ∈ U ∨ p.2 ∈ U)) := card_le_card (filter_subset_filter _ hFP)
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **The non-critical bound.** If `G` is not critical with respect to `S` and `D`, and
`1 ≤ |U| ≤ 3` with `d_{G[S, Sᶜ]}(u) ≥ 11D/40` for `u ∈ U`, then
`41D + 40 Σ_{u ∈ U} d_{G[S, Sᶜ]}(u) < 40 e_G(S, Sᶜ) + 11|U|D + 80`. -/
theorem noncrit_bound {S : Finset V} {D : ℕ} (hnc : ¬ IsCritical G S D) {U : Finset V}
    (hU : U.Nonempty) (hU3 : #U ≤ 3) (hhigh : ∀ u ∈ U, 11 * D ≤ 40 * crossDeg G S u) :
    41 * D + 40 * ∑ u ∈ U, crossDeg G S u < 40 * #(pairs G S Sᶜ) + 11 * #U * D + 80 := by
  unfold IsCritical at hnc
  push Not at hnc
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨F, hFP, hFdeg, hF⟩ := hnc ⟨u₀, hhigh u₀ hu₀⟩
  have hloop : ∀ p ∈ pairs G S Sᶜ, p.1 ≠ p.2 := by
    intro p hp h
    simp only [pairs, mem_filter, mem_univ, true_and, mem_compl] at hp
    exact hp.2.1 (h ▸ hp.1)
  have key := card_add_sum_edgeDeg_le hFP hloop U
  have hinner : 4 * #((pairs G S Sᶜ).filter fun p => p.1 ∈ U ∧ p.2 ∈ U) ≤ #U * #U :=
    four_mul_card_innerPairs_le G S U
  have hFs : 40 * ∑ u ∈ U, edgeDeg F u ≤ 11 * #U * D := by
    rw [mul_sum]
    have := sum_le_card_nsmul U (fun u => 40 * edgeDeg F u) (11 * D) (fun u _ => hFdeg u)
    have e : #U • (11 * D) = 11 * #U * D := by rw [smul_eq_mul]; ring
    rw [e] at this
    exact this
  have hU9 : #U * #U ≤ 9 := Nat.mul_le_mul hU3 hU3
  have hin2 : #((pairs G S Sᶜ).filter fun p => p.1 ∈ U ∧ p.2 ∈ U) ≤ 2 := by omega
  unfold crossDeg
  rw [mul_sum]
  have e2 : ∑ u ∈ U, 40 * edgeDeg (pairs G S Sᶜ) u = 40 * ∑ u ∈ U, edgeDeg (pairs G S Sᶜ) u :=
    (mul_sum _ _ _).symm
  rw [e2]
  omega

/-! ### Balancing the slices -/

/-- Even reductions: if `E` is even and the even capacities `u i` add up to at least `E`, then
there are even `r i ≤ u i` adding up to `E`. -/
theorem exists_even_reductions {I : Type*} [DecidableEq I] (s : Finset I) (u : I → ℕ)
    (hu : ∀ i ∈ s, Even (u i)) :
    ∀ E : ℕ, Even E → E ≤ ∑ i ∈ s, u i →
      ∃ r : I → ℕ, (∀ i ∈ s, r i ≤ u i ∧ Even (r i)) ∧ ∑ i ∈ s, r i = E := by
  induction s using Finset.induction_on with
  | empty => intro E _ hE; exact ⟨fun _ => 0, by simp, by simp at hE ⊢; omega⟩
  | insert a s ha ih =>
    intro E hE hEs
    rw [sum_insert ha] at hEs
    have hua := hu a (mem_insert_self _ _)
    obtain ⟨r, hr, hrs⟩ := ih (fun i hi => hu i (mem_insert_of_mem hi)) (E - min (u a) E)
      (by
        obtain ⟨x, hx⟩ := hE; obtain ⟨y, hy⟩ := hua
        rcases le_total (u a) E with h | h
        · rw [min_eq_left h]; exact ⟨x - y, by omega⟩
        · rw [min_eq_right h]; exact ⟨0, by omega⟩)
      (by omega)
    refine ⟨Function.update r a (min (u a) E), fun i hi => ?_, ?_⟩
    · rcases mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        refine ⟨min_le_left _ _, ?_⟩
        rcases le_total (u i) E with h | h
        · rw [min_eq_left h]; exact hua
        · rw [min_eq_right h]; exact hE
      · have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hne]
        exact hr i hi
    · rw [sum_insert ha, Function.update_self]
      have : ∑ i ∈ s, Function.update r a (min (u a) E) i = ∑ i ∈ s, r i :=
        sum_congr rfl fun i hi => Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
      rw [this, hrs]
      have := min_le_right (u a) E
      omega

/-- Distribution: a set `Q` with `|Q| = Σ_{i ∈ s} need i` can be split into parts of sizes
`need i`. -/
theorem exists_distribution {α I : Type*} [DecidableEq α] [DecidableEq I] (need : I → ℕ)
    (d : I) : ∀ (s : Finset I) (Q : Finset α), ∑ i ∈ s, need i = #Q →
      ∃ τ : α → I, (∀ p ∈ Q, τ p ∈ s) ∧ ∀ i ∈ s, #(Q.filter fun p => τ p = i) = need i := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Q hQ
    simp only [sum_empty] at hQ
    have : Q = ∅ := card_eq_zero.mp hQ.symm
    subst this
    exact ⟨fun _ => d, by simp, by simp⟩
  | insert a s ha ih =>
    intro Q hQ
    rw [sum_insert ha] at hQ
    obtain ⟨Qa, hQaQ, hQa⟩ := exists_subset_card_eq (s := Q) (n := need a) (by omega)
    obtain ⟨τ, hτ1, hτ2⟩ := ih (Q \ Qa) (by rw [card_sdiff_of_subset hQaQ]; omega)
    refine ⟨fun p => if p ∈ Qa then a else τ p, fun p hp => ?_, fun i hi => ?_⟩
    · by_cases h : p ∈ Qa
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact mem_insert_of_mem (hτ1 p (mem_sdiff.mpr ⟨hp, h⟩))
    · rcases mem_insert.mp hi with rfl | hi
      · have : Q.filter (fun p => (if p ∈ Qa then i else τ p) = i) = Qa := by
          ext p
          simp only [mem_filter]
          constructor
          · rintro ⟨hp, h⟩
            by_contra hpa
            simp only [hpa, ↓reduceIte] at h
            exact ha (h ▸ hτ1 p (mem_sdiff.mpr ⟨hp, hpa⟩))
          · intro hp
            simp [hp, hQaQ hp]
        rw [this, hQa]
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        have : Q.filter (fun p => (if p ∈ Qa then a else τ p) = i) =
            (Q \ Qa).filter fun p => τ p = i := by
          ext p
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨hp, h⟩
            by_cases hpa : p ∈ Qa
            · simp only [hpa, ↓reduceIte] at h; exact absurd h.symm hia
            · simp only [hpa, ↓reduceIte] at h; exact ⟨⟨hp, hpa⟩, h⟩
          · rintro ⟨⟨hp, hpa⟩, h⟩
            simp only [hpa, ↓reduceIte]
            exact ⟨hp, h⟩
        rw [this, hτ2 i hi]

/-- **Balancing the slices.** Let the pairs of `P` (`|P|` even, `|P| ≥ 2L |I|`) be distributed
over the slices `i ∈ I` by `σ₀`, with `a i` pairs in slice `i`. Then they can be redistributed by
`κ` so that every slice has an even number `≥ 2L` of pairs, slice `i` receiving at most
`(2L - a i) + 1` pairs from other slices and giving away at most
`Σ_j ((2L - a j) + 1)` of its pairs. -/
theorem exists_balanced_assignment {α I : Type*} [DecidableEq α] [Fintype I] [DecidableEq I]
    (d : I) (P : Finset α) (σ₀ : α → I) (L : ℕ) (hev : Even #P)
    (hbig : 2 * L * Fintype.card I ≤ #P) :
    ∃ κ : α → I, (∀ i, Even #(P.filter fun p => κ p = i) ∧
        2 * L ≤ #(P.filter fun p => κ p = i)) ∧
      (∀ i, #(P.filter fun p => κ p = i ∧ σ₀ p ≠ i) ≤
        (2 * L - #(P.filter fun p => σ₀ p = i)) + 1) ∧
      (∀ i, #(P.filter fun p => σ₀ p = i ∧ κ p ≠ i) ≤
        ∑ j, ((2 * L - #(P.filter fun p => σ₀ p = j)) + 1)) := by
  classical
  set a : I → ℕ := fun i => #(P.filter fun p => σ₀ p = i) with hadef
  have hsuma : ∑ i, a i = #P :=
    (card_eq_sum_card_fiberwise (fun p _ => mem_coe.mpr (mem_univ (σ₀ p)))).symm
  set c : I → ℕ := fun i => if a i < 2 * L then 2 * L else a i + a i % 2 with hcdef
  have hc : ∀ i, Even (c i) ∧ a i ≤ c i ∧ 2 * L ≤ c i ∧ c i ≤ a i + ((2 * L - a i) + 1) := by
    intro i
    simp only [hcdef]
    split_ifs with h
    · exact ⟨⟨L, by ring⟩, by omega, le_rfl, by omega⟩
    · refine ⟨?_, by omega, by omega, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one (a i) with h' | h'
      · exact ⟨(a i) / 2, by omega⟩
      · exact ⟨(a i) / 2 + 1, by omega⟩
  have hsumc : #P ≤ ∑ i, c i := hsuma ▸ sum_le_sum fun i _ => (hc i).2.1
  have hevc : Even (∑ i, c i) := Finset.even_sum c fun i _ => (hc i).1
  set E := ∑ i, c i - #P with hE
  have hEev : Even E := by
    obtain ⟨x, hx⟩ := hevc; obtain ⟨y, hy⟩ := hev
    exact ⟨x - y, by omega⟩
  have hcap : E ≤ ∑ i, (c i - 2 * L) := by
    have h1 : ∑ i, (c i - 2 * L) + ∑ _i : I, 2 * L = ∑ i, c i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by have := (hc i).2.2.1; omega
    rw [sum_const, card_univ, smul_eq_mul] at h1
    have : 2 * L * Fintype.card I = Fintype.card I * (2 * L) := by ring
    omega
  obtain ⟨r, hr, hrs⟩ := exists_even_reductions univ (fun i => c i - 2 * L)
    (fun i _ => by
      obtain ⟨x, hx⟩ := (hc i).1
      have := (hc i).2.2.1
      exact ⟨x - L, by omega⟩) E hEev hcap
  set b : I → ℕ := fun i => c i - r i with hbdef
  have hb : ∀ i, Even (b i) ∧ 2 * L ≤ b i := by
    intro i
    have h1 := hr i (mem_univ _)
    obtain ⟨x, hx⟩ := (hc i).1
    obtain ⟨y, hy⟩ := h1.2
    have := (hc i).2.2.1
    exact ⟨⟨x - y, by simp only [hbdef]; omega⟩, by simp only [hbdef]; omega⟩
  have hsumb : ∑ i, b i + E = ∑ i, c i := by
    rw [← hrs, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      have := (hr i (mem_univ _)).1; simp only [hbdef]; omega
  -- keep `min (a i) (b i)` pairs of each slice
  have hK : ∀ i, ∃ Ki ⊆ P.filter (fun p => σ₀ p = i), #Ki = min (a i) (b i) := fun i =>
    exists_subset_card_eq (min_le_left _ _)
  choose K hKsub hKcard using hK
  have hKdisj : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    refine disjoint_left.mpr fun p h1 h2 => hij ?_
    exact (mem_filter.mp (hKsub i h1)).2.symm.trans (mem_filter.mp (hKsub j h2)).2
  set Kall := univ.biUnion K with hKall
  have hKallcard : #Kall = ∑ i, min (a i) (b i) := by
    rw [hKall, card_biUnion (fun i _ j _ hij => hKdisj i j hij)]
    exact sum_congr rfl fun i _ => hKcard i
  have hKallP : Kall ⊆ P := by
    intro p hp
    obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp (hKsub i hi)).1
  set Q := P \ Kall with hQ
  have hQcard : #Q + ∑ i, min (a i) (b i) = #P := by
    rw [← hKallcard]; exact card_sdiff_add_card_eq_card hKallP
  set need : I → ℕ := fun i => b i - min (a i) (b i) with hneed
  have hsumneed : ∑ i, need i = #Q := by
    have h1 : ∑ i, need i + ∑ i, min (a i) (b i) = ∑ i, b i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [hneed]; have := min_le_right (a i) (b i); omega
    omega
  obtain ⟨τ, -, hτ⟩ := exists_distribution need d univ Q hsumneed
  refine ⟨fun p => if p ∈ Q then τ p else σ₀ p, ?_, ?_, ?_⟩
  · -- the counts
    intro i
    have hsplit : P.filter (fun p => (if p ∈ Q then τ p else σ₀ p) = i) =
        K i ∪ Q.filter fun p => τ p = i := by
      ext p
      simp only [mem_filter, mem_union, hQ, mem_sdiff]
      constructor
      · rintro ⟨hp, h⟩
        by_cases hpQ : p ∈ P ∧ p ∉ Kall
        · simp only [hpQ, and_self, ↓reduceIte] at h
          exact Or.inr ⟨hpQ, h⟩
        · simp only [hpQ, ↓reduceIte] at h
          have hpK : p ∈ Kall := by tauto
          obtain ⟨j, -, hj⟩ := mem_biUnion.mp hpK
          have := (mem_filter.mp (hKsub j hj)).2
          rw [h] at this
          subst this
          exact Or.inl hj
      · rintro (h | ⟨hpQ, h⟩)
        · have hpK : p ∈ Kall := mem_biUnion.mpr ⟨i, mem_univ _, h⟩
          have hnQ : ¬ (p ∈ P ∧ p ∉ Kall) := fun h' => h'.2 hpK
          simp only [hnQ, ↓reduceIte]
          exact ⟨(mem_filter.mp (hKsub i h)).1, (mem_filter.mp (hKsub i h)).2⟩
        · simp only [hpQ, and_self, ↓reduceIte]
          exact ⟨by simp [hpQ.1], h⟩
    have hdisj : Disjoint (K i) (Q.filter fun p => τ p = i) := by
      refine disjoint_left.mpr fun p h1 h2 => ?_
      exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_biUnion.mpr ⟨i, mem_univ _, h1⟩)
    rw [hsplit, card_union_of_disjoint hdisj, hKcard, hτ i (mem_univ _)]
    have : min (a i) (b i) + need i = b i := by
      simp only [hneed]; have := min_le_right (a i) (b i); omega
    rw [this]
    exact hb i
  · -- received pairs
    intro i
    have hsub : P.filter (fun p => (if p ∈ Q then τ p else σ₀ p) = i ∧ σ₀ p ≠ i) ⊆
        Q.filter fun p => τ p = i := by
      intro p hp
      rw [mem_filter] at hp ⊢
      by_cases hpQ : p ∈ Q
      · simp only [hpQ, ↓reduceIte] at hp; exact ⟨hpQ, hp.2.1⟩
      · simp only [hpQ, ↓reduceIte] at hp; exact absurd hp.2.1 hp.2.2
    refine (card_le_card hsub).trans ?_
    rw [hτ i (mem_univ _)]
    have h1 : c i ≤ #(P.filter fun p => σ₀ p = i) +
        ((2 * L - #(P.filter fun p => σ₀ p = i)) + 1) := (hc i).2.2.2
    have h3 : need i ≤ c i - #(P.filter fun p => σ₀ p = i) := by
      show need i ≤ c i - a i
      have hb' : b i ≤ c i := Nat.sub_le _ _
      rcases le_total (a i) (b i) with h | h
      · have e : need i = b i - a i := by simp only [hneed, min_eq_left h]
        omega
      · have e : need i = 0 := by simp only [hneed, min_eq_right h, Nat.sub_self]
        omega
    omega
  · -- given pairs
    intro i
    have hsub : P.filter (fun p => σ₀ p = i ∧ (if p ∈ Q then τ p else σ₀ p) ≠ i) ⊆
        P.filter (fun p => σ₀ p = i) \ K i := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_sdiff, mem_filter]
      refine ⟨⟨hp.1, hp.2.1⟩, fun hpK => ?_⟩
      have hpKall : p ∈ Kall := mem_biUnion.mpr ⟨i, mem_univ _, hpK⟩
      have hnQ : p ∉ Q := fun h => (mem_sdiff.mp h).2 hpKall
      simp only [hnQ, ↓reduceIte] at hp
      exact hp.2.2 hp.2.1
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset (hKsub i), hKcard]
    have h1 : r i ≤ E := by
      rw [← hrs]; exact single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    have h2 : E ≤ ∑ j, ((2 * L - a j) + 1) := by
      have : ∑ j, c j ≤ ∑ j, (a j + ((2 * L - a j) + 1)) :=
        sum_le_sum fun j _ => (hc j).2.2.2
      rw [sum_add_distrib, hsuma] at this
      omega
    have h3 := (hc i).2.1
    have h4 : a i - min (a i) (b i) ≤ r i := by simp only [hbdef]; omega
    simp only [hadef] at h4 h2 ⊢
    omega

end CKLOT
