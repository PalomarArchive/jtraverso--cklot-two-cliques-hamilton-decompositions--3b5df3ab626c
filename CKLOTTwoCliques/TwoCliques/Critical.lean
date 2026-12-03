/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Counting22

/-!
# Critical graphs (CKLOT, §2.7.1 and §3.1)

For a partition `S = A'`, `Sᶜ = B'` of `V(G)`, the bipartite graph `G[S, Sᶜ]` is represented by
the ordered pairs `pairs G S Sᶜ` (every edge appears once, oriented from `S` to `Sᶜ`); a subgraph
`H ⊆ G[S, Sᶜ]` is a subset `F ⊆ pairs G S Sᶜ`, with degrees `edgeDeg F v`.

* `crossDeg G S v = d_{G[S, Sᶜ]}(v)`;
* `IsCritical G S D`: `Δ(G[S, Sᶜ]) ≥ 11D/40`, and `e(H) ≤ 41D/40` for every `H ⊆ G[S, Sᶜ]` with
  `Δ(H) ≤ 11D/40`;
* `IsCritical.forty_mul_le`: the counting argument of the proof of Lemma 3.1.1 (stars of
  prescribed degree at the vertices of a set `U`, plus a subgraph avoiding `U`);
* `IsCritical.card_le_three`: at most three vertices have `d_{G[S,Sᶜ]} ≥ 21D/80`;
* `IsCritical.forty_mul_card_pairs_sdiff_le`: inequality (3.1.2);
* `IsCritical.lemma_3_1_1`: **Lemma 3.1.1 (= Lemma 2.7.1)** (i)–(v);
* `corollary_2_7_2`: **Corollary 2.7.2** (the trichotomy (a)/(b)/(c)).

The memoir assumes `0 < 1/n ≪ 1`; here `n ≥ 2642` (which gives `D ≥ 1321`).
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [DecidableEq V]

/-! ### Degrees in sets of ordered pairs -/

/-- The degree of `v` in the edge set `F` (a set of ordered pairs, each edge listed once). -/
def edgeDeg (F : Finset (V × V)) (v : V) : ℕ := #(F.filter fun p => p.1 = v ∨ p.2 = v)

theorem edgeDeg_mono {F₁ F₂ : Finset (V × V)} (h : F₁ ⊆ F₂) (v : V) :
    edgeDeg F₁ v ≤ edgeDeg F₂ v :=
  card_le_card (filter_subset_filter _ h)

theorem edgeDeg_union {F₁ F₂ : Finset (V × V)} (h : Disjoint F₁ F₂) (v : V) :
    edgeDeg (F₁ ∪ F₂) v = edgeDeg F₁ v + edgeDeg F₂ v := by
  unfold edgeDeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem edgeDeg_eq_zero {F : Finset (V × V)} {v : V} (h : ∀ p ∈ F, p.1 ≠ v ∧ p.2 ≠ v) :
    edgeDeg F v = 0 := by
  unfold edgeDeg
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro p hp (hv | hv)
  · exact (h p hp).1 hv
  · exact (h p hp).2 hv

theorem edgeDeg_empty (v : V) : edgeDeg (∅ : Finset (V × V)) v = 0 := by
  simp [edgeDeg]

theorem edgeDeg_le_card (F : Finset (V × V)) (v : V) : edgeDeg F v ≤ #F :=
  card_filter_le _ _

/-- If all pairs of `F` contain `u`, then any `v ≠ u` lies in at most two of them. -/
theorem edgeDeg_le_two {F : Finset (V × V)} {u v : V} (h : ∀ p ∈ F, p.1 = u ∨ p.2 = u)
    (huv : v ≠ u) : edgeDeg F v ≤ 2 := by
  unfold edgeDeg
  have hsub : F.filter (fun p => p.1 = v ∨ p.2 = v) ⊆ {(u, v), (v, u)} := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpF, hpv⟩ := hp
    rw [mem_insert, mem_singleton]
    rcases h p hpF with h1 | h1 <;> rcases hpv with h2 | h2
    · exact absurd (h2.symm.trans h1) huv
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h2 h1)
    · exact absurd (h2.symm.trans h1) huv
  exact (card_le_card hsub).trans card_le_two

/-- If all pairs of `F` lie in `X × X`, every degree is at most `2 |X|`. -/
theorem edgeDeg_le_two_mul_card {F : Finset (V × V)} {X : Finset V}
    (h : ∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ X) (v : V) : edgeDeg F v ≤ 2 * #X := by
  unfold edgeDeg
  have hsub : F.filter (fun p => p.1 = v ∨ p.2 = v) ⊆
      X.image (fun x => (v, x)) ∪ X.image (fun x => (x, v)) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_union, mem_image, mem_image]
    rcases hp.2 with h2 | h2
    · exact Or.inl ⟨p.2, (h p hp.1).2, Prod.ext h2.symm rfl⟩
    · exact Or.inr ⟨p.1, (h p hp.1).1, Prod.ext rfl h2.symm⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ #X + #X := (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    _ = 2 * #X := by ring

/-- Handshake: if all pairs of `F` are non-loops inside `X × X`, the degrees over `X` sum to
`2 |F|`. -/
theorem sum_edgeDeg {F : Finset (V × V)} {X : Finset V}
    (h : ∀ p ∈ F, p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2) : ∑ v ∈ X, edgeDeg F v = 2 * #F := by
  unfold edgeDeg
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h12⟩ := h p hp
  rw [← card_filter]
  have : X.filter (fun v => p.1 = v ∨ p.2 = v) = {p.1, p.2} := by
    ext v
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hv | hv⟩
      · exact Or.inl hv.symm
      · exact Or.inr hv.symm
    · rintro (rfl | rfl)
      · exact ⟨h1, Or.inl rfl⟩
      · exact ⟨h2, Or.inr rfl⟩
  rw [this, card_pair h12, mul_one]

/-! ### Degrees in `G[S, Sᶜ]` and critical graphs -/

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `d_{G[S, Sᶜ]}(v)`. -/
def crossDeg (S : Finset V) (v : V) : ℕ := edgeDeg (pairs G S Sᶜ) v

/-- `G` is **critical** with respect to `S, Sᶜ` and `D` (CKLOT, §2.7.1):
`Δ(G[S, Sᶜ]) ≥ 11D/40`, and `e(H) ≤ 41D/40` for all `H ⊆ G[S, Sᶜ]` with `Δ(H) ≤ 11D/40`. -/
def IsCritical (S : Finset V) (D : ℕ) : Prop :=
  (∃ v, 11 * D ≤ 40 * crossDeg G S v) ∧
    ∀ F ⊆ pairs G S Sᶜ, (∀ v, 40 * edgeDeg F v ≤ 11 * D) → 40 * #F ≤ 41 * D

/-- The set `W` of Lemma 3.1.1: vertices with `d_{G[S, Sᶜ]}(w) ≥ 11D/40`. -/
def highSet (S : Finset V) (D : ℕ) : Finset V :=
  univ.filter fun w => 11 * D ≤ 40 * crossDeg G S w

/-- Crossing pairs with both ends in `U` (the edges of `G[S, Sᶜ]` inside `U`). -/
def innerPairs (S U : Finset V) : Finset (V × V) :=
  (pairs G S Sᶜ).filter fun p => p.1 ∈ U ∧ p.2 ∈ U

/-- Crossing pairs at `u` whose other end is outside `U` (for `u ∈ U`). -/
def starOut (S U : Finset V) (u : V) : Finset (V × V) :=
  (pairs G S Sᶜ).filter fun p => (p.1 = u ∨ p.2 = u) ∧ ¬(p.1 ∈ U ∧ p.2 ∈ U)

theorem crossDeg_of_mem {S : Finset V} {v : V} (hv : v ∈ S) :
    crossDeg G S v = neighboursIn G Sᶜ v := by
  have h : (pairs G S Sᶜ).filter (fun p => p.1 = v ∨ p.2 = v) = pairs G {v} Sᶜ := by
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton, mem_compl]
    constructor
    · rintro ⟨⟨-, h2, h3⟩, h4 | h4⟩
      · exact ⟨h4, h2, h3⟩
      · exact absurd (by rw [h4]; exact hv) h2
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨by rw [h1]; exact hv, h2, h3⟩, Or.inl h1⟩
  rw [crossDeg, edgeDeg, h, card_pairs, sum_singleton]

theorem crossDeg_of_notMem {S : Finset V} {v : V} (hv : v ∉ S) :
    crossDeg G S v = neighboursIn G S v := by
  have h : (pairs G S Sᶜ).filter (fun p => p.1 = v ∨ p.2 = v) = pairs G S {v} := by
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, mem_singleton, mem_compl]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4 | h4⟩
      · exact absurd (by rw [← h4]; exact h1) hv
      · exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, by rw [h2]; exact hv, h3⟩, Or.inr h2⟩
  rw [crossDeg, edgeDeg, h, card_pairs_comm, card_pairs, sum_singleton]

/-- `Δ(G[S, Sᶜ]) ≤ D/2` in the form used by Proposition 2.2.3. -/
theorem two_mul_neighboursIn_le_of_crossDeg {S : Finset V} {D : ℕ}
    (hΔ : ∀ v, 2 * crossDeg G S v ≤ D) :
    (∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ D) ∧ (∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ D) :=
  ⟨fun v hv => by rw [← crossDeg_of_mem G hv]; exact hΔ v,
    fun v hv => by rw [← crossDeg_of_notMem G (mem_compl.mp hv)]; exact hΔ v⟩

theorem edgeDeg_innerPairs_add_card_starOut (S U : Finset V) (u : V) :
    edgeDeg (innerPairs G S U) u + #(starOut G S U u) = crossDeg G S u := by
  unfold crossDeg edgeDeg
  rw [← card_filter_add_card_filter_not (s := (pairs G S Sᶜ).filter fun p => p.1 = u ∨ p.2 = u)
    (fun p => p.1 ∈ U ∧ p.2 ∈ U)]
  congr 1
  · congr 1
    ext p
    simp only [innerPairs, mem_filter]
    tauto
  · congr 1
    ext p
    simp only [starOut, mem_filter]
    tauto

theorem innerPairs_eq (S U : Finset V) : innerPairs G S U = pairs G (U ∩ S) (U \ S) := by
  ext p
  simp only [innerPairs, pairs, mem_filter, mem_univ, true_and, mem_compl, mem_inter, mem_sdiff]
  tauto

theorem four_mul_card_innerPairs_le (S U : Finset V) :
    4 * #(innerPairs G S U) ≤ #U * #U := by
  rw [innerPairs_eq]
  have h1 := card_pairs_le_mul G (U ∩ S) (U \ S)
  have h2 := card_inter_add_card_sdiff U S
  have h3 : 4 * (#(U ∩ S) * #(U \ S)) ≤ #U * #U := by
    rw [← h2]
    have : (4 * (#(U ∩ S) * #(U \ S)) : ℤ) ≤ (#(U ∩ S) + #(U \ S)) * (#(U ∩ S) + #(U \ S)) := by
      nlinarith [sq_nonneg ((#(U ∩ S) : ℤ) - #(U \ S))]
    exact_mod_cast this
  omega

theorem mem_innerPairs_ne {S U : Finset V} {p : V × V} (hp : p ∈ innerPairs G S U) :
    p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2 := by
  simp only [innerPairs, pairs, mem_filter, mem_univ, true_and, mem_compl] at hp
  refine ⟨hp.2.1, hp.2.2, fun h => hp.1.2.1 ?_⟩
  rw [← h]
  exact hp.1.1

theorem sum_edgeDeg_innerPairs (S U : Finset V) :
    ∑ u ∈ U, edgeDeg (innerPairs G S U) u = 2 * #(innerPairs G S U) :=
  sum_edgeDeg fun _ hp => mem_innerPairs_ne G hp

theorem edgeDeg_innerPairs_le (S U : Finset V) (v : V) :
    edgeDeg (innerPairs G S U) v ≤ 2 * #U :=
  edgeDeg_le_two_mul_card (fun _ hp => ⟨(mem_innerPairs_ne G hp).1, (mem_innerPairs_ne G hp).2.1⟩) v

theorem edgeDeg_innerPairs_of_notMem (S U : Finset V) {v : V} (hv : v ∉ U) :
    edgeDeg (innerPairs G S U) v = 0 :=
  edgeDeg_eq_zero fun _ hp =>
    ⟨fun h => hv (h ▸ (mem_innerPairs_ne G hp).1), fun h => hv (h ▸ (mem_innerPairs_ne G hp).2.1)⟩

/-! ### The counting argument of the proof of Lemma 3.1.1 -/

variable {G}

/-- **The counting step of Lemma 3.1.1.** Let `G` be critical, `U` a vertex set and `t` with
`40 t ≤ 11 D` and `d_{G[S,Sᶜ]}(u) ≥ t` for `u ∈ U`. Let `O ⊆ G[S ∖ U, Sᶜ ∖ U]` be such that every
`v ∉ U` has `40 d(v) ≤ 11 D` or `40 (d_O(v) + 2|U|) ≤ 11 D`. Taking `O`, the edges of
`G[S, Sᶜ]` inside `U` and, at every `u ∈ U`, a star to `V ∖ U` completing the degree of `u` to
`t`, criticality gives `40 (e(O) + |U| t) ≤ 41 D + 40 e(G[S, Sᶜ][U])`. -/
theorem IsCritical.forty_mul_le {S : Finset V} {D : ℕ} (hc : IsCritical G S D)
    (U : Finset V) (t : ℕ) (ht : 40 * t ≤ 11 * D) (hU2 : 80 * #U ≤ 11 * D)
    (hU : ∀ u ∈ U, t ≤ crossDeg G S u)
    (O : Finset (V × V)) (hO : O ⊆ (pairs G S Sᶜ).filter fun p => p.1 ∉ U ∧ p.2 ∉ U)
    (hOdeg : ∀ v ∉ U, 40 * crossDeg G S v ≤ 11 * D ∨ 40 * (edgeDeg O v + 2 * #U) ≤ 11 * D) :
    40 * (#O + #U * t) ≤ 41 * D + 40 * #(innerPairs G S U) := by
  have hex : ∀ u, ∃ E ⊆ starOut G S U u, u ∈ U → #E = t - edgeDeg (innerPairs G S U) u := by
    intro u
    by_cases hu : u ∈ U
    · have h1 := edgeDeg_innerPairs_add_card_starOut G S U u
      have h2 := hU u hu
      obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq (s := starOut G S U u)
        (n := t - edgeDeg (innerPairs G S U) u) (by omega)
      exact ⟨E, hE, fun _ => hEc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hu⟩
  choose E hEs hEc using hex
  have hEmem : ∀ u p, p ∈ E u →
      p ∈ pairs G S Sᶜ ∧ (p.1 = u ∨ p.2 = u) ∧ ¬(p.1 ∈ U ∧ p.2 ∈ U) := by
    intro u p hp
    have := hEs u hp
    simp only [starOut, mem_filter] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  -- pairs of different stars at vertices of `U` are different
  have hdisjE : (U : Set V).PairwiseDisjoint E := by
    intro u hu u' hu' hne
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    obtain ⟨-, h1, h3⟩ := hEmem u p hp
    obtain ⟨-, h2, -⟩ := hEmem u' p hp'
    have hu : u ∈ U := hu
    have hu' : u' ∈ U := hu'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne (h1.symm.trans h2)
    · exact h3 ⟨h1 ▸ hu, h2 ▸ hu'⟩
    · exact h3 ⟨h2 ▸ hu', h1 ▸ hu⟩
    · exact hne (h1.symm.trans h2)
  set I := innerPairs G S U with hI
  set B := U.biUnion E with hB
  have hOI : Disjoint O I := by
    rw [disjoint_left]
    intro p hp hpI
    have h1 := (mem_filter.mp (hO hp)).2.1
    exact h1 (mem_innerPairs_ne G hpI).1
  have hOIB : Disjoint (O ∪ I) B := by
    rw [disjoint_left]
    intro p hp hpB
    obtain ⟨u, hu, hpu⟩ := mem_biUnion.mp hpB
    obtain ⟨-, h1, h3⟩ := hEmem u p hpu
    rcases mem_union.mp hp with hp | hp
    · have h2 := (mem_filter.mp (hO hp)).2
      rcases h1 with h1 | h1
      · exact h2.1 (h1 ▸ hu)
      · exact h2.2 (h1 ▸ hu)
    · exact h3 ⟨(mem_innerPairs_ne G hp).1, (mem_innerPairs_ne G hp).2.1⟩
  have hHP : O ∪ I ∪ B ⊆ pairs G S Sᶜ := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · exact (mem_filter.mp (hO hp)).1
      · exact (mem_filter.mp hp).1
    · obtain ⟨u, -, hpu⟩ := mem_biUnion.mp hp
      exact (hEmem u p hpu).1
  -- degrees in `B`
  have hBdeg : ∀ v, edgeDeg B v ≤ ∑ u ∈ U, edgeDeg (E u) v := by
    intro v
    unfold edgeDeg
    rw [hB, filter_biUnion]
    exact card_biUnion_le
  have hdeg : ∀ v, 40 * edgeDeg (O ∪ I ∪ B) v ≤ 11 * D := by
    intro v
    rw [edgeDeg_union hOIB, edgeDeg_union hOI]
    by_cases hv : v ∈ U
    · have hO0 : edgeDeg O v = 0 := edgeDeg_eq_zero fun p hp => by
        have h2 := (mem_filter.mp (hO hp)).2
        exact ⟨fun h => h2.1 (h ▸ hv), fun h => h2.2 (h ▸ hv)⟩
      have hsum : ∑ u ∈ U, edgeDeg (E u) v = edgeDeg (E v) v := by
        refine sum_eq_single_of_mem v hv fun u hu hne => edgeDeg_eq_zero fun p hp => ?_
        obtain ⟨-, h1, h3⟩ := hEmem u p hp
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases h1 with h1 | h1
        · exact hne (h1.symm.trans h)
        · exact h3 ⟨h ▸ hv, h1 ▸ hu⟩
        · exact h3 ⟨h1 ▸ hu, h ▸ hv⟩
        · exact hne (h1.symm.trans h)
      have h1 := hBdeg v
      have h2 := edgeDeg_le_card (E v) v
      have h3 := hEc v hv
      have h4 := edgeDeg_innerPairs_le G S U v
      rw [← hI] at h4
      omega
    · have hI0 := edgeDeg_innerPairs_of_notMem G S U hv
      rw [← hI] at hI0
      have h1 : ∑ u ∈ U, edgeDeg (E u) v ≤ ∑ _u ∈ U, 2 :=
        sum_le_sum fun u hu => edgeDeg_le_two (fun p hp => (hEmem u p hp).2.1)
          (fun h => hv (h ▸ hu))
      rw [sum_const, smul_eq_mul] at h1
      have h2 := hBdeg v
      have h3 := edgeDeg_mono hHP v
      rw [edgeDeg_union hOIB, edgeDeg_union hOI] at h3
      rcases hOdeg v hv with h | h
      · exact (Nat.mul_le_mul_left 40 h3).trans (by unfold crossDeg at h; exact h)
      · omega
  have hcard := hc.2 _ hHP hdeg
  rw [card_union_of_disjoint hOIB, card_union_of_disjoint hOI, hB, card_biUnion hdisjE] at hcard
  have hEsum : ∑ u ∈ U, #(E u) = ∑ u ∈ U, (t - edgeDeg I u) :=
    sum_congr rfl fun u hu => hEc u hu
  have hsum2 := sum_edgeDeg_innerPairs G S U
  rw [← hI] at hsum2
  have hle : #U * t ≤ ∑ u ∈ U, (t - edgeDeg I u) + ∑ u ∈ U, edgeDeg I u := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u _ => by omega
  generalize #U * t = m at hle ⊢
  omega

/-- At most three vertices have `d_{G[S, Sᶜ]}(v) ≥ 21D/80` (proof of Lemma 3.1.1(i)). -/
theorem IsCritical.card_le_three {S : Finset V} {D : ℕ} (hc : IsCritical G S D)
    (hD : 319 ≤ D) : #(univ.filter fun v => 21 * D ≤ 80 * crossDeg G S v) ≤ 3 := by
  by_contra hlt
  obtain ⟨U, hUL, hU4⟩ := exists_subset_card_eq
    (show 4 ≤ #(univ.filter fun v => 21 * D ≤ 80 * crossDeg G S v) by omega)
  have hUdeg : ∀ u ∈ U, 21 * D / 80 ≤ crossDeg G S u := fun u hu => by
    have := (mem_filter.mp (hUL hu)).2
    omega
  have key := hc.forty_mul_le U (21 * D / 80) (by omega) (by rw [hU4]; omega) hUdeg ∅
    (empty_subset _) (fun v _ => Or.inr (by rw [edgeDeg_empty, hU4]; omega))
  have hI := four_mul_card_innerPairs_le G S U
  rw [hU4, card_empty] at key
  rw [hU4] at hI
  omega

theorem highSet_subset (S : Finset V) (D : ℕ) :
    highSet G S D ⊆ univ.filter fun v => 21 * D ≤ 80 * crossDeg G S v := by
  intro v hv
  simp only [highSet, mem_filter, mem_univ, true_and] at hv ⊢
  omega

theorem IsCritical.card_highSet_le {S : Finset V} {D : ℕ} (hc : IsCritical G S D)
    (hD : 319 ≤ D) : #(highSet G S D) ≤ 3 :=
  (card_le_card (highSet_subset S D)).trans (hc.card_le_three hD)

theorem IsCritical.one_le_card_highSet {S : Finset V} {D : ℕ} (hc : IsCritical G S D) :
    1 ≤ #(highSet G S D) := by
  obtain ⟨v, hv⟩ := hc.1
  exact card_pos.mpr ⟨v, by simp [highSet, hv]⟩

theorem filter_notMem_eq_pairs_sdiff (S U : Finset V) :
    (pairs G S Sᶜ).filter (fun p => p.1 ∉ U ∧ p.2 ∉ U) = pairs G (S \ U) (Sᶜ \ U) := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, mem_sdiff, mem_compl]
  tauto

/-- **Inequality (3.1.2):** `e_{G-W}(S, Sᶜ) ≤ (41 - 11|W|) D/40 + 5`. -/
theorem IsCritical.forty_mul_card_pairs_sdiff_le {S : Finset V} {D : ℕ}
    (hc : IsCritical G S D) (hD : 319 ≤ D) :
    40 * #(pairs G (S \ highSet G S D) (Sᶜ \ highSet G S D)) + 11 * #(highSet G S D) * D ≤
      41 * D + 200 := by
  have hW3 := hc.card_highSet_le hD
  have key := hc.forty_mul_le (highSet G S D) (11 * D / 40) (by omega) (by omega)
    (fun u hu => by
      simp only [highSet, mem_filter, mem_univ, true_and] at hu
      omega)
    _ subset_rfl
    (fun v hv => Or.inl (by
      simp only [highSet, mem_filter, mem_univ, true_and] at hv
      omega))
  rw [filter_notMem_eq_pairs_sdiff] at key
  have hI := four_mul_card_innerPairs_le G S (highSet G S D)
  obtain h | h | h | h : #(highSet G S D) = 0 ∨ #(highSet G S D) = 1 ∨
      #(highSet G S D) = 2 ∨ #(highSet G S D) = 3 := by omega
  all_goals rw [h] at key hI ⊢; omega

/-! ### Lemma 3.1.1 (= Lemma 2.7.1) -/

/-- The gap argument of Lemma 3.1.1(v): at most two vertices lie in
`63D/240 ≤ d < 66D/240`, so one of the three windows `[kD/240, (k+1)D/240)`, `k = 63, 64, 65`,
contains no degree. -/
theorem IsCritical.exists_gap {S : Finset V} {D : ℕ} (hc : IsCritical G S D) (hD : 319 ≤ D) :
    ∃ k, 63 ≤ k ∧ k ≤ 65 ∧
      ∀ v, ¬(k * D ≤ 240 * crossDeg G S v ∧ 240 * crossDeg G S v < (k + 1) * D) := by
  by_contra hne
  push Not at hne
  obtain ⟨a, ha1, ha2⟩ := hne 63 le_rfl (by norm_num)
  obtain ⟨b, hb1, hb2⟩ := hne 64 (by norm_num) (by norm_num)
  obtain ⟨c, hc1, hc2⟩ := hne 65 (by norm_num) le_rfl
  obtain ⟨w, hw⟩ := hc.1
  have hsub : ({w, a, b, c} : Finset V) ⊆
      univ.filter fun v => 21 * D ≤ 80 * crossDeg G S v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hab : a ≠ b := by rintro rfl; omega
  have hac : a ≠ c := by rintro rfl; omega
  have hbc : b ≠ c := by rintro rfl; omega
  have hwa : w ≠ a := by rintro rfl; omega
  have hwb : w ≠ b := by rintro rfl; omega
  have hwc : w ≠ c := by rintro rfl; omega
  have hw' : w ∉ ({a, b, c} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hwa, hwb, hwc⟩
  have ha' : a ∉ ({b, c} : Finset V) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hac⟩
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hw', card_insert_of_notMem ha', card_pair hbc] at hcard
  have := hc.card_le_three hD
  omega

/-- **Lemma 3.1.1 (= Lemma 2.7.1).** Let `G` be `D`-regular on `n ≥ 2642` vertices with
`D ≥ n - 2⌊n/4⌋ - 1`, let `S, Sᶜ` be a partition with `|S|, |Sᶜ| ≥ D/2` and
`Δ(G[S, Sᶜ]) ≤ D/2`, let `G` be critical and `W = {w : d_{G[S,Sᶜ]}(w) ≥ 11D/40}`. Then
(i) `1 ≤ |W| ≤ 3`;
(ii) `D = (n - 1)/2` and `n ≡ 1 (mod 4)` (and then `|W| = 1`), or `D = n/2 - 1` and
  `n ≡ 0 (mod 4)`;
(iii) `e(S, Sᶜ) ≤ 17D/10 + 5 < n`;
(iv) `e_{G-W}(S, Sᶜ) ≤ 3D/4 + 5`, `D/2 + 5`, `D/5 + 5` for `|W| = 1, 2, 3`;
(v) some `W' ⊇ W` with `|W'| ≤ 3` has `d(w') ≥ 21D/80`, `d(v) < 11D/40` and
  `d(w') - d(v) ≥ D/240` for all `w' ∈ W'`, `v ∉ W'` (degrees in `G[S, Sᶜ]`). -/
theorem IsCritical.lemma_3_1_1 {S : Finset V} {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hS : D ≤ 2 * #S) (hSc : D ≤ 2 * #Sᶜ) (hΔ : ∀ v, 2 * crossDeg G S v ≤ D)
    (hc : IsCritical G S D) (hn : 2642 ≤ Fintype.card V)
    (W : Finset V) (hW : ∀ w, w ∈ W ↔ 11 * D ≤ 40 * crossDeg G S w) :
    (1 ≤ #W ∧ #W ≤ 3) ∧
    ((Fintype.card V % 4 = 1 ∧ D = (Fintype.card V - 1) / 2 ∧ #W = 1) ∨
      (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1)) ∧
    (10 * #(pairs G S Sᶜ) ≤ 17 * D + 50 ∧ #(pairs G S Sᶜ) < Fintype.card V) ∧
    ((#W = 1 → 4 * #(pairs G (S \ W) (Sᶜ \ W)) ≤ 3 * D + 20) ∧
      (#W = 2 → 2 * #(pairs G (S \ W) (Sᶜ \ W)) ≤ D + 10) ∧
      (#W = 3 → 5 * #(pairs G (S \ W) (Sᶜ \ W)) ≤ D + 25)) ∧
    ∃ W' : Finset V, W ⊆ W' ∧ #W' ≤ 3 ∧ ∀ w ∈ W', ∀ v ∉ W',
      21 * D ≤ 80 * crossDeg G S w ∧ 40 * crossDeg G S v < 11 * D ∧
        D + 240 * crossDeg G S v ≤ 240 * crossDeg G S w := by
  have hWeq : W = highSet G S D := by
    ext w; simp [highSet, hW]
  have hD0 : 1321 ≤ D := by omega
  obtain ⟨hA, hB⟩ := two_mul_neighboursIn_le_of_crossDeg G hΔ
  have hW1 : 1 ≤ #W := by rw [hWeq]; exact hc.one_le_card_highSet
  have hW3 : #W ≤ 3 := by rw [hWeq]; exact hc.card_highSet_le (by omega)
  have h312 : 40 * #(pairs G (S \ W) (Sᶜ \ W)) + 11 * #W * D ≤ 41 * D + 200 := by
    rw [hWeq]; exact hc.forty_mul_card_pairs_sdiff_le (by omega)
  -- (ii)
  have h2D : 2 * D < Fintype.card V := by
    by_contra h
    have := le_card_pairs_sdiff_add G hreg (by omega) S hS hSc hA hB W hW3
    obtain h | h | h : #W = 1 ∨ #W = 2 ∨ #W = 3 := by omega
    all_goals rw [h] at h312; omega
  have hii : (Fintype.card V % 4 = 1 ∧ D = (Fintype.card V - 1) / 2 ∧ #W = 1) ∨
      (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1) := by
    rcases (show Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 by omega) with h4 | h4
    · right; omega
    · left
      refine ⟨h4, by omega, ?_⟩
      have := le_two_mul_card_pairs_sdiff_add G hreg (by omega) S hS hSc hA hB W hW3
      obtain h | h | h : #W = 1 ∨ #W = 2 ∨ #W = 3 := by omega
      · exact h
      all_goals rw [h] at h312; omega
  -- (iii)
  have hcov := card_pairs_le_sdiff G S W
  have hX := two_mul_card_pairs_le G (A := W ∩ S) (T := Sᶜ) (D := D)
    fun v hv => hA v (mem_inter.mp hv).2
  have hY := two_mul_card_pairs_le G (A := W \ S) (T := S) (D := D)
    fun v hv => hB v (mem_compl.mpr (mem_sdiff.mp hv).2)
  have hXY : #(W ∩ S) * D + #(W \ S) * D = #W * D := by
    rw [← add_mul, card_inter_add_card_sdiff]
  have hiii : 10 * #(pairs G S Sᶜ) ≤ 17 * D + 50 := by
    obtain h | h | h : #W = 1 ∨ #W = 2 ∨ #W = 3 := by omega
    all_goals rw [h] at h312 hXY; omega
  refine ⟨⟨hW1, hW3⟩, hii, ⟨hiii, by omega⟩, ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [h] at h312; omega
  · rw [h] at h312; omega
  · rw [h] at h312; omega
  -- (v)
  have hL3 := hc.card_le_three (by omega)
  obtain ⟨k, hk1, hk2, hk⟩ := hc.exists_gap (by omega)
  have hk64 : 64 * D ≤ (k + 1) * D := Nat.mul_le_mul_right D (by omega)
  have hk66 : (k + 1) * D ≤ 66 * D := Nat.mul_le_mul_right D (by omega)
  have hkk : (k + 1) * D = k * D + D := by ring
  refine ⟨univ.filter fun v => (k + 1) * D ≤ 240 * crossDeg G S v, ?_, ?_, ?_⟩
  · intro w hw
    have := (hW w).mp hw
    simp only [mem_filter, mem_univ, true_and]
    omega
  · refine (card_le_card fun v hv => ?_).trans hL3
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    omega
  · intro w hw v hv
    simp only [mem_filter, mem_univ, true_and] at hw hv
    have := hk v
    omega

/-! ### Corollary 2.7.2 -/

/-- Exactly one of three propositions holds. -/
def ExactlyOneOfThree (a b c : Prop) : Prop :=
  (a ∧ ¬b ∧ ¬c) ∨ (¬a ∧ b ∧ ¬c) ∨ (¬a ∧ ¬b ∧ c)

/-- **Corollary 2.7.2.** Under the hypotheses of Lemma 2.7.1 (without criticality), exactly
one of the following holds:
(a) `e(S, Sᶜ) ≥ D` and `G` is not critical;
(b) `e(S, Sᶜ) ≥ D` and `G` is critical; then `e(S, Sᶜ) < n` and `D = (n - 1)/2`,
  `n ≡ 1 (mod 4)`, or `D = n/2 - 1`, `n ≡ 0 (mod 4)`;
(c) `e(S, Sᶜ) < D`; then `D = n/2 - 1`, `n ≡ 0 (mod 4)` and `|S| = |Sᶜ| = n/2`. -/
theorem corollary_2_7_2 {S : Finset V} {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hS : D ≤ 2 * #S) (hSc : D ≤ 2 * #Sᶜ) (hΔ : ∀ v, 2 * crossDeg G S v ≤ D)
    (hn : 2642 ≤ Fintype.card V) :
    ExactlyOneOfThree
      (D ≤ #(pairs G S Sᶜ) ∧ ¬IsCritical G S D)
      (D ≤ #(pairs G S Sᶜ) ∧ IsCritical G S D ∧ #(pairs G S Sᶜ) < Fintype.card V ∧
        ((Fintype.card V % 4 = 1 ∧ D = (Fintype.card V - 1) / 2) ∨
          (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1)))
      (#(pairs G S Sᶜ) < D ∧ Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1 ∧
        #S = Fintype.card V / 2 ∧ #Sᶜ = Fintype.card V / 2) := by
  have hD0 : 1321 ≤ D := by omega
  by_cases he : D ≤ #(pairs G S Sᶜ)
  · have hC : ¬(#(pairs G S Sᶜ) < D ∧ Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1 ∧
        #S = Fintype.card V / 2 ∧ #Sᶜ = Fintype.card V / 2) := fun h => absurd h.1 (not_lt.mpr he)
    by_cases hcr : IsCritical G S D
    · obtain ⟨-, hii, ⟨-, hlt⟩, -⟩ :=
        hcr.lemma_3_1_1 hreg hD hS hSc hΔ hn (highSet G S D) (fun w => by simp [highSet])
      refine Or.inr (Or.inl ⟨fun h => h.2 hcr, ⟨he, hcr, hlt, ?_⟩, hC⟩)
      rcases hii with h | h
      · exact Or.inl ⟨h.1, h.2.1⟩
      · exact Or.inr h
    · exact Or.inl ⟨⟨he, hcr⟩, fun h => hcr h.2.1, hC⟩
  · have hSne : S.Nonempty := card_pos.mp (by omega)
    have hScne : Sᶜ.Nonempty := card_pos.mp (by omega)
    rcases le_card_pairs_compl G (fun v => (hreg v).ge) hD S hSne hScne with h | h
    · exact absurd h he
    · have hc := card_add_card_compl S
      exact Or.inr (Or.inr ⟨fun h' => he h'.1, fun h' => he h'.1, by omega, h.1, h.2.1, h.2.2,
        by omega⟩)

end CKLOT
