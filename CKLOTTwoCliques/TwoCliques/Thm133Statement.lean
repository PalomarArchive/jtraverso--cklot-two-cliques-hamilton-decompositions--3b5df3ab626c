/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.BridgeCycAdj
public import CKLOTTwoCliques.Trichotomy

@[expose] public section

/-!
# Theorem 1.3.3 of CKLOT: the statement, and the minimum cut count

* `HamMatchDecomp G h p`: the edge set of `G` is the disjoint union of `h` Hamilton cycles (cyclic
  lists without repetitions through every vertex, of length at least `3`, edges = consecutive
  pairs `CycAdj`) and `p` perfect matchings (fixed-point-free involutions).
* `IsMinCut G F`: `F` is the minimum number of edges between `S` and `V ∖ S` over nonempty proper
  `S`.
* `Theorem133`: the statement of Theorem 1.3.3 (`∃ ε_ex > 0, ∃ n₀`, as it is used in the proof
  of Theorems 1.1.1 / 1.1.3 together with Lemma 1.3.2): every `D`-regular `G` on `n ≥ n₀` vertices
  with `D ≥ n - 2⌊n/4⌋ - 1` which is `ε_ex`-close to two disjoint copies of `K_{n/2}` decomposes
  into `⌊min(D, F)/2⌋` Hamilton cycles and `D - 2⌊min(D, F)/2⌋` perfect matchings.

Counting (the last paragraph of the proof of Theorem 1.3.3):
* `card_filter_cycAdj`: in a Hamilton cycle every vertex has exactly two neighbours;
* `HamMatchDecomp.degree_eq`: a decomposition into `h` Hamilton cycles and `p` perfect matchings
  is `(2h + p)`-regular;
* `HamMatchDecomp.two_mul_le_cut`: each Hamilton cycle crosses every cut at least twice, so
  `2h ≤ e(S, V ∖ S)`;
* `HamMatchDecomp.minCut_count`: if `h = ⌊D/2⌋`, or if some cut has at most `2h` edges, then
  `h = ⌊min(D, F)/2⌋` and `p = D - 2h`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is the edge-disjoint union of `h` Hamilton cycles and `p` perfect matchings. -/
def HamMatchDecomp (G : SimpleGraph V) (h p : ℕ) : Prop :=
  ∃ (T : Fin h → List V) (M : Fin p → V → V),
    (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ 3 ≤ (T s).length) ∧
    (∀ t v, M t (M t v) = v ∧ M t v ≠ v) ∧
    (∀ u v, G.Adj u v ↔ (∃ s, CycAdj (T s) u v) ∨ ∃ t, M t u = v) ∧
    (∀ s s' u v, s ≠ s' → CycAdj (T s) u v → ¬ CycAdj (T s') u v) ∧
    (∀ t t' v, t ≠ t' → M t v ≠ M t' v) ∧
    (∀ s t v, ¬ CycAdj (T s) v (M t v))

/-- `F` is the size of a minimum cut of `G`. -/
def IsMinCut (G : SimpleGraph V) [DecidableRel G.Adj] (F : ℕ) : Prop :=
  (∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ #(pairs G S Sᶜ) = F) ∧
  ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → F ≤ #(pairs G S Sᶜ)

/-- **Theorem 1.3.3** of the CKLOT memoir (statement). -/
def Theorem133 : Prop :=
  ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D F : ℕ), n₀ ≤ Fintype.card V →
    (∀ v, G.degree v = D) → Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
    IsCloseTwoCliques G εex → IsMinCut G F →
    HamMatchDecomp G (min D F / 2) (D - 2 * (min D F / 2))

section CycAdj

variable {α : Type*}

/-- The neighbours of `L.get i` in the cyclic list `L` (without repetitions) are its successor
and its predecessor. -/
theorem cycAdj_get_iff {L : List α} (hL : L.Nodup) (i : Fin L.length) (u : α) :
    CycAdj L (L.get i) u ↔ u = L.get (finRotate _ i) ∨ u = L.get ((finRotate _).symm i) := by
  have hinj := List.nodup_iff_injective_get.mp hL
  constructor
  · rintro ⟨k, ⟨hk, rfl⟩ | ⟨rfl, hk⟩⟩
    · have := hinj hk
      subst this
      exact Or.inl rfl
    · have := hinj hk
      right
      rw [← this, Equiv.symm_apply_apply]
  · rintro (rfl | rfl)
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(finRotate _).symm i, Or.inr ⟨rfl, by rw [Equiv.apply_symm_apply]⟩⟩

/-- In a cyclic list without repetitions of length at least `3`, every vertex of the list has
exactly two neighbours. -/
theorem card_filter_cycAdj [Fintype α] {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length)
    {v : α} (hv : v ∈ L) : #(univ.filter (CycAdj L v)) = 2 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨a, b, hab, ha, hb⟩ := exists_two_cycAdj hL hlen hv
  have hsub : univ.filter (CycAdj L (L.get i)) ⊆
      {L.get (finRotate _ i), L.get ((finRotate _).symm i)} := by
    intro x hx
    rw [mem_filter] at hx
    rcases (cycAdj_get_iff hL i x).mp hx.2 with h | h <;> simp [h]
  have hsup : ({a, b} : Finset α) ⊆ univ.filter (CycAdj L (L.get i)) := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨mem_univ _, ha⟩
    · exact ⟨mem_univ _, hb⟩
  have h1 := card_le_card hsub
  have h2 := card_le_card hsup
  rw [card_pair hab] at h2
  have h3 : #({L.get (finRotate _ i), L.get ((finRotate _).symm i)} : Finset α) ≤ 2 :=
    card_le_two
  omega

/-- A cyclic list through a vertex of `S` and a vertex outside `S` leaves `S` somewhere. -/
theorem exists_exit {L : List α} (S : Set α) {a b : α} (ha : a ∈ L) (hb : b ∈ L) (haS : a ∈ S)
    (hbS : b ∉ S) : ∃ i : Fin L.length, L.get i ∈ S ∧ L.get (finRotate _ i) ∉ S := by
  by_contra hne
  push Not at hne
  obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
  have hn : 0 < L.length := i₀.pos
  -- from `i₀` up to the end
  have h1 : ∀ k, ∀ hk : (i₀ : ℕ) + k < L.length, L.get ⟨i₀ + k, hk⟩ ∈ S := by
    intro k
    induction k with
    | zero => intro hk; simpa using haS
    | succ k ih =>
      intro hk
      have h := hne _ (ih (by omega))
      have hr : finRotate L.length ⟨i₀ + k, by omega⟩ = ⟨i₀ + (k + 1), hk⟩ := by
        apply Fin.ext
        rw [val_finRotate]
        simp only
        rw [if_neg (by omega)]
        omega
      rwa [hr] at h
  have hlast : L.get ⟨L.length - 1, by omega⟩ ∈ S := by
    have := h1 (L.length - 1 - i₀) (by have := i₀.isLt; omega)
    have he : (⟨(i₀ : ℕ) + (L.length - 1 - i₀), by have := i₀.isLt; omega⟩ : Fin L.length) =
        ⟨L.length - 1, by omega⟩ := by
      apply Fin.ext; simp only; have := i₀.isLt; omega
    rwa [he] at this
  have h0 : L.get ⟨0, hn⟩ ∈ S := by
    have h := hne _ hlast
    have hr : finRotate L.length ⟨L.length - 1, by omega⟩ = ⟨0, hn⟩ := by
      apply Fin.ext
      rw [val_finRotate]
      simp only
      rw [if_pos (by omega)]
    rwa [hr] at h
  have h2 : ∀ k, ∀ hk : k < L.length, L.get ⟨k, hk⟩ ∈ S := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h := hne _ (ih (by omega))
      have hr : finRotate L.length ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        rw [val_finRotate]
        simp only
        rw [if_neg (by omega)]
      rwa [hr] at h
  exact hbS (h2 j j.isLt)

end CycAdj

namespace HamMatchDecomp

variable {G : SimpleGraph V} [DecidableRel G.Adj] {h p : ℕ}

/-- A decomposition into `h` Hamilton cycles and `p` perfect matchings is `(2h + p)`-regular. -/
theorem degree_eq (hd : HamMatchDecomp G h p) (v : V) : G.degree v = 2 * h + p := by
  obtain ⟨T, M, hT, hM, hadj, hdT, hdM, hTM⟩ := hd
  let N : Fin h → Finset V := fun s => univ.filter (CycAdj (T s) v)
  let Q : Finset V := univ.image fun t => M t v
  have hQ : #Q = p := by
    rw [card_image_of_injective _ (fun t t' htt => by
      by_contra hne
      exact hdM t t' v hne htt), card_univ, Fintype.card_fin]
  have hN : ∀ s, #(N s) = 2 := fun s =>
    card_filter_cycAdj (hT s).1 (hT s).2.2 ((hT s).2.1 v)
  have hpd : ((univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint N := by
    intro s _ s' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [N, mem_filter, mem_univ, true_and] at hx hx'
    exact hdT s s' v x hne hx hx'
  have hdisj : Disjoint (univ.biUnion N) Q := by
    rw [Finset.disjoint_left]
    intro x hx hxQ
    simp only [mem_biUnion, mem_univ, true_and, N, mem_filter] at hx
    obtain ⟨s, hs⟩ := hx
    simp only [Q, mem_image, mem_univ, true_and] at hxQ
    obtain ⟨t, rfl⟩ := hxQ
    exact hTM s t v hs
  have hnb : G.neighborFinset v = univ.biUnion N ∪ Q := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_biUnion, mem_univ, true_and, N,
      mem_filter, Q, mem_image]
    rw [hadj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, card_union_of_disjoint hdisj,
    card_biUnion hpd, hQ]
  simp [hN, mul_comm]

/-- Every Hamilton cycle of the decomposition crosses every cut at least twice. -/
theorem two_mul_le_cut (hd : HamMatchDecomp G h p) {S : Finset V} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) : 2 * h ≤ #(pairs G S Sᶜ) := by
  obtain ⟨T, M, hT, hM, hadj, hdT, hdM, hTM⟩ := hd
  let P : Fin h → Finset (V × V) := fun s =>
    (pairs G S Sᶜ).filter fun q => CycAdj (T s) q.1 q.2
  have hpd : ((univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint P := by
    intro s _ s' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [P, mem_filter] at hq hq'
    exact hdT s s' q.1 q.2 hne hq.2 hq'.2
  have hsub : univ.biUnion P ⊆ pairs G S Sᶜ := by
    intro q hq
    simp only [mem_biUnion, mem_univ, true_and, P, mem_filter] at hq
    obtain ⟨_, hq, _⟩ := hq
    exact hq
  have h2 : ∀ s, 2 ≤ #(P s) := by
    intro s
    obtain ⟨a, ha⟩ := hS
    obtain ⟨b, hb⟩ := hSc
    have hb' : b ∉ S := by simpa using hb
    obtain ⟨i, hi1, hi2⟩ := exists_exit (L := T s) (S : Set V) ((hT s).2.1 a) ((hT s).2.1 b)
      (by simpa using ha) (by simpa using hb')
    obtain ⟨j, hj1, hj2⟩ := exists_exit (L := T s) ((S : Set V)ᶜ) ((hT s).2.1 b) ((hT s).2.1 a)
      (by simpa using hb') (by simpa using ha)
    simp only [Set.mem_compl_iff, mem_coe, not_not] at hi1 hi2 hj1 hj2
    have hadj1 : CycAdj (T s) ((T s).get i) ((T s).get (finRotate _ i)) := ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hadj2 : CycAdj (T s) ((T s).get (finRotate _ j)) ((T s).get j) := ⟨j, Or.inr ⟨rfl, rfl⟩⟩
    have hG : ∀ x y, CycAdj (T s) x y → G.Adj x y := fun x y hxy =>
      (hadj x y).mpr (Or.inl ⟨s, hxy⟩)
    have hm1 : ((T s).get i, (T s).get (finRotate _ i)) ∈ P s := by
      simp only [P, mem_filter, pairs, mem_univ, true_and, mem_compl]
      exact ⟨⟨hi1, hi2, hG _ _ hadj1⟩, hadj1⟩
    have hm2 : ((T s).get (finRotate _ j), (T s).get j) ∈ P s := by
      simp only [P, mem_filter, pairs, mem_univ, true_and, mem_compl]
      exact ⟨⟨hj2, hj1, hG _ _ hadj2⟩, hadj2⟩
    have hne : ((T s).get i, (T s).get (finRotate _ i)) ≠
        ((T s).get (finRotate _ j), (T s).get j) := by
      intro heq
      have hinj := List.nodup_iff_injective_get.mp (hT s).1
      have e1 : i = finRotate _ j := hinj (Prod.ext_iff.mp heq).1
      have e2 : finRotate _ i = j := hinj (Prod.ext_iff.mp heq).2
      rw [e1] at e2
      exact finRotate_finRotate_ne (hT s).2.2 j e2
    calc 2 = #({((T s).get i, (T s).get (finRotate _ i)),
          ((T s).get (finRotate _ j), (T s).get j)} : Finset (V × V)) := (card_pair hne).symm
      _ ≤ #(P s) := card_le_card (by
          intro q hq
          rw [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl
          · exact hm1
          · exact hm2)
  calc 2 * h = ∑ _s : Fin h, 2 := by simp [mul_comm]
    _ ≤ ∑ s, #(P s) := sum_le_sum fun s _ => h2 s
    _ = #(univ.biUnion P) := (card_biUnion hpd).symm
    _ ≤ #(pairs G S Sᶜ) := card_le_card hsub

/-- **The count of Theorem 1.3.3.** Let `G` be `D`-regular with minimum cut `F`, decomposed into
`h` Hamilton cycles and `p` perfect matchings. If `h = ⌊D/2⌋`, or if some cut has at most `2h`
edges, then `h = ⌊min(D, F)/2⌋` and `p = D - 2⌊min(D, F)/2⌋`. -/
theorem minCut_count (hd : HamMatchDecomp G h p) {D F : ℕ} (hreg : ∀ v, G.degree v = D)
    (hF : IsMinCut G F) [Nonempty V]
    (hcase : h = D / 2 ∨ ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ #(pairs G S Sᶜ) ≤ 2 * h) :
    h = min D F / 2 ∧ p = D - 2 * (min D F / 2) := by
  obtain ⟨⟨S₀, hS₀, hS₀c, hS₀F⟩, hFmin⟩ := hF
  have hle : 2 * h ≤ F := hS₀F ▸ hd.two_mul_le_cut hS₀ hS₀c
  have hD : D = 2 * h + p := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← hreg v, hd.degree_eq v]
  have hh : h = min D F / 2 := by
    rcases hcase with hc | ⟨S, hS, hSc, hSh⟩
    · rcases le_total D F with hDF | hDF
      · rw [min_eq_left hDF, hc]
      · rw [min_eq_right hDF]; omega
    · have hFS := hFmin S hS hSc
      rw [min_eq_right (by omega)]; omega
  exact ⟨hh, by rw [← hh]; omega⟩

end HamMatchDecomp

end CKLOT
