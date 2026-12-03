/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.DirectedDemandHall
public import OverfullWork.KuhnOsthusPreprocessingAssembly

/-!
# Regular spanning subgraphs of almost complete bipartite graphs (CKLOT, Lemma 5.1.1)

`exists_regular_bipartite`: if every vertex of a bipartite graph with classes `U`, `W` of size
`m` has degree at least `δ`, the vertices of `W` have degree at most `Δ`, `r ≤ δ ≤ Δ` and
`(m - r)(Δ - r) ≤ r(δ - r)`, then there is a spanning `r`-regular subgraph (a set of pairs from
`U` to `W`). The proof is the max-flow min-cut argument of the memoir: the cut condition of
PALOMAR-2026-11-22-000032's `exists_subdigraph_of_capacity_cuts` (Gale–Ryser for prescribed in-
and outdegrees) is the inequality `e(S₁, W ∖ T₂) ≥ r (|S₁| - |T₂|)`, proved in three cases.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem sum_card_filter_comm (R : V → V → Prop) (X Y : Finset V) :
    ∑ w ∈ Y, #(X.filter fun u => R u w) = ∑ u ∈ X, #(Y.filter fun w => R u w) := by
  simp_rw [card_filter]
  exact sum_comm

omit [Fintype V] in
/-- The cut inequality `e(S₁, W ∖ T₂) ≥ r (|S₁| - |T₂|)` (the three cases of the proof of
Lemma 5.1.1). -/
theorem cut_inequality (R : V → V → Prop) {U W : Finset V} {m r δ Δ : ℕ}
    (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (hΔW : ∀ w ∈ W, #(U.filter (R · w)) ≤ Δ) (hrδ : r ≤ δ) (hδΔ : δ ≤ Δ) (hrm : r ≤ m)
    (hkey : (m - r) * (Δ - r) ≤ r * (δ - r)) {S₁ T₂ : Finset V} (hS : S₁ ⊆ U) (hT : T₂ ⊆ W) :
    r * #S₁ ≤ r * #T₂ + ∑ w ∈ W \ T₂, #(S₁.filter (R · w)) := by
  set s := #S₁ with hs
  set t := #T₂ with ht
  set e := ∑ w ∈ W \ T₂, #(S₁.filter (R · w)) with he
  have hsm : s ≤ m := hU ▸ card_le_card hS
  have htm : t ≤ m := hW ▸ card_le_card hT
  have hWT : #(W \ T₂) = m - t := by rw [card_sdiff_of_subset hT, hW]
  have hUS : #(U \ S₁) = m - s := by rw [card_sdiff_of_subset hS, hU]
  -- (F2) counting from `S₁`
  have hF2 : (s : ℤ) * (δ - t) ≤ e := by
    have h1 : e = ∑ u ∈ S₁, #((W \ T₂).filter (R u ·)) := sum_card_filter_comm R S₁ (W \ T₂)
    have h2 : ∀ u ∈ S₁, (δ : ℤ) - t ≤ #((W \ T₂).filter (R u ·)) := by
      intro u hu
      have h3 : W.filter (R u ·) ⊆ (W \ T₂).filter (R u ·) ∪ T₂ := by
        intro w hw
        simp only [mem_filter, mem_union, mem_sdiff] at hw ⊢
        by_cases hwT : w ∈ T₂
        · exact Or.inr hwT
        · exact Or.inl ⟨⟨hw.1, hwT⟩, hw.2⟩
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 := hδU u (hS hu)
      have : (δ : ℤ) ≤ #((W \ T₂).filter (R u ·)) + t := by exact_mod_cast h5.trans h4
      linarith
    rw [h1]
    push_cast
    calc (s : ℤ) * (δ - t) = ∑ _u ∈ S₁, ((δ : ℤ) - t) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum h2
  -- (F3) counting from `W ∖ T₂`
  have hF3 : ((m : ℤ) - t) * (δ - (m - s)) ≤ e := by
    have h2 : ∀ w ∈ W \ T₂, (δ : ℤ) - (m - s) ≤ #(S₁.filter (R · w)) := by
      intro w hw
      have h3 : U.filter (R · w) ⊆ S₁.filter (R · w) ∪ (U \ S₁) := by
        intro u hu
        simp only [mem_filter, mem_union, mem_sdiff] at hu ⊢
        by_cases huS : u ∈ S₁
        · exact Or.inl ⟨huS, hu.2⟩
        · exact Or.inr ⟨hu.1, huS⟩
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 := hδW w (mem_sdiff.mp hw).1
      rw [hUS] at h4
      have : (δ : ℤ) ≤ #(S₁.filter (R · w)) + ((m - s : ℕ) : ℤ) := by exact_mod_cast h5.trans h4
      push_cast [hsm] at this
      linarith
    rw [he]
    push_cast
    calc ((m : ℤ) - t) * (δ - (m - s)) = ∑ _w ∈ W \ T₂, ((δ : ℤ) - (m - s)) := by
          rw [sum_const, nsmul_eq_mul, hWT]; push_cast [htm]; ring
      _ ≤ _ := sum_le_sum h2
  -- (F4) total count
  have hF4 : (s : ℤ) * δ ≤ e + t * Δ := by
    have h1 : ∑ w ∈ W, #(S₁.filter (R · w)) = e + ∑ w ∈ T₂, #(S₁.filter (R · w)) := by
      rw [he, ← sum_sdiff hT]
    have h2 : ∑ w ∈ W, #(S₁.filter (R · w)) = ∑ u ∈ S₁, #(W.filter (R u ·)) :=
      sum_card_filter_comm R S₁ W
    have h3 : s * δ ≤ ∑ u ∈ S₁, #(W.filter (R u ·)) := by
      calc s * δ = ∑ _u ∈ S₁, δ := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun u hu => hδU u (hS hu)
    have h4 : ∑ w ∈ T₂, #(S₁.filter (R · w)) ≤ t * Δ := by
      calc ∑ w ∈ T₂, #(S₁.filter (R · w)) ≤ ∑ _w ∈ T₂, Δ := sum_le_sum fun w hw =>
            (card_le_card (filter_subset_filter _ hS)).trans (hΔW w (hT hw))
        _ = t * Δ := by rw [sum_const, smul_eq_mul]
    have : s * δ ≤ e + t * Δ := by omega
    exact_mod_cast this
  -- the three cases
  by_cases hst : s ≤ t
  · exact le_add_right (Nat.mul_le_mul_left r hst)
  push Not at hst
  suffices h : (r : ℤ) * s ≤ r * t + e by exact_mod_cast h
  have hkey' : ((m : ℤ) - r) * (Δ - r) ≤ r * (δ - r) := by
    have := hkey
    have h1 : ((m - r : ℕ) : ℤ) = m - r := by push_cast [hrm]; ring
    have h2 : ((Δ - r : ℕ) : ℤ) = Δ - r := by push_cast [hrδ.trans hδΔ]; ring
    have h3 : ((δ - r : ℕ) : ℤ) = δ - r := by push_cast [hrδ]; ring
    have : (((m - r) * (Δ - r) : ℕ) : ℤ) ≤ ((r * (δ - r) : ℕ) : ℤ) := by exact_mod_cast hkey
    push_cast [hrm, hrδ, hrδ.trans hδΔ] at this
    linarith
  have hrδ' : (r : ℤ) ≤ δ := by exact_mod_cast hrδ
  have hδΔ' : (δ : ℤ) ≤ Δ := by exact_mod_cast hδΔ
  have hsm' : (s : ℤ) ≤ m := by exact_mod_cast hsm
  have htm' : (t : ℤ) ≤ m := by exact_mod_cast htm
  have hst' : (t : ℤ) < s := by exact_mod_cast hst
  have ht0 : (0 : ℤ) ≤ t := by positivity
  by_cases hsr : s ≤ r
  · have hsr' : (s : ℤ) ≤ r := by exact_mod_cast hsr
    have h1 : 0 ≤ (s : ℤ) * (δ - r) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ (t : ℤ) * (r - s) := mul_nonneg ht0 (by linarith)
    linarith
  · push Not at hsr
    have hsr' : (r : ℤ) < s := by exact_mod_cast hsr
    by_cases hmt : m - t ≤ r
    · have hmt' : (m : ℤ) - t ≤ r := by
        have : ((m - t : ℕ) : ℤ) ≤ r := by exact_mod_cast hmt
        push_cast [htm] at this; linarith
      have h1 : 0 ≤ ((m : ℤ) - t) * (δ - r) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ ((m : ℤ) - s) * (r - (m - t)) := mul_nonneg (by linarith) (by linarith)
      linarith
    · push Not at hmt
      have hmt' : (r : ℤ) < m - t := by
        have : (r : ℤ) < ((m - t : ℕ) : ℤ) := by exact_mod_cast hmt
        push_cast [htm] at this; linarith
      have h1 : 0 ≤ ((s : ℤ) - r) * (δ - r) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ ((m : ℤ) - r - t) * (Δ - r) := mul_nonneg (by linarith) (by linarith)
      linarith

/-- A spanning `r`-regular set of pairs from `U` to `W` exists as soon as the cut inequality
`e(S₁, W ∖ T₂) ≥ r (|S₁| - |T₂|)` holds (Gale–Ryser, via `exists_subdigraph_of_capacity_cuts`). -/
theorem exists_regular_of_cut (R : V → V → Prop) {U W : Finset V} {m r : ℕ}
    (hU : #U = m) (hW : #W = m)
    (hcut0 : ∀ S₁ ⊆ U, ∀ T₂ ⊆ W, r * #S₁ ≤ r * #T₂ + ∑ w ∈ W \ T₂, #(S₁.filter (R · w))) :
    ∃ E : Finset (V × V), (∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W ∧ R p.1 p.2) ∧
      (∀ u ∈ U, #(E.filter (·.1 = u)) = r) ∧ (∀ w ∈ W, #(E.filter (·.2 = w)) = r) := by
  let D : Digraph V := ⟨fun u w => R u w ∧ u ∈ U ∧ w ∈ W⟩
  let p : V → ℕ := fun v => if v ∈ U then r else 0
  let q : V → ℕ := fun v => if v ∈ W then r else 0
  have hsp : ∀ S : Finset V, ∑ v ∈ S, p v = r * #(S ∩ U) := by
    intro S
    simp only [p]
    rw [sum_ite_mem, sum_const, smul_eq_mul, mul_comm]
  have hsq : ∀ S : Finset V, ∑ v ∈ S, q v = r * #(S ∩ W) := by
    intro S
    simp only [q]
    rw [sum_ite_mem, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨H, hHD, hout, hin⟩ := OverfullWork.DirectedDemandHall.exists_subdigraph_of_capacity_cuts
    D p q (by rw [hsp, hsq, univ_inter, univ_inter, hU, hW]) (by
      intro S T
      rw [hsp, hsq]
      have hcut := hcut0 (S ∩ U) inter_subset_right (T ∩ W) inter_subset_right
      refine hcut.trans (Nat.add_le_add_left ?_ _)
      unfold incidences
      refine le_trans (b := ∑ w ∈ W \ (T ∩ W), inNeighbours D S w) (le_of_eq ?_)
        (sum_le_sum_of_subset ?_)
      · refine sum_congr rfl fun w hw => ?_
        unfold inNeighbours
        congr 1
        ext u
        simp only [mem_filter, mem_inter, D]
        have hwW := (mem_sdiff.mp hw).1
        tauto
      · intro w hw
        simp only [mem_sdiff, mem_inter, not_and, mem_compl] at hw ⊢
        exact fun h => hw.2 h hw.1)
  refine ⟨univ.filter fun e => H.Adj e.1 e.2, fun e he => ?_, fun u hu => ?_, fun w hw => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at he
    obtain ⟨h1, h2, h3⟩ := hHD he
    exact ⟨h2, h3, h1⟩
  · have h := hout u
    simp only [p, hu, ↓reduceIte] at h
    rw [← h]
    unfold outDegree
    refine card_bij (fun e _ => e.2) (fun e he => ?_) (fun e he e' he' h => ?_) (fun w hw => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2 ▸ he.1
    · simp only [mem_filter, mem_univ, true_and] at he he'
      exact Prod.ext (he.2.trans he'.2.symm) h
    · simp only [mem_filter, mem_univ, true_and] at hw
      exact ⟨(u, w), by simp [hw], rfl⟩
  · have h := hin w
    simp only [q, hw, ↓reduceIte] at h
    rw [← h]
    unfold inDegree inNeighbours
    refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun e he e' he' h => ?_) (fun u hu => ?_)
    · simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.2 ▸ he.1
    · simp only [mem_filter, mem_univ, true_and] at he he'
      exact Prod.ext h (he.2.trans he'.2.symm)
    · simp only [mem_filter, mem_univ, true_and] at hu
      exact ⟨(u, w), by simp [hu], rfl⟩

/-- **Lemma 5.1.1** (regular spanning subgraphs of almost complete bipartite graphs). -/
theorem exists_regular_bipartite (R : V → V → Prop) {U W : Finset V}
    {m r δ Δ : ℕ} (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (hΔW : ∀ w ∈ W, #(U.filter (R · w)) ≤ Δ) (hrδ : r ≤ δ) (hδΔ : δ ≤ Δ) (hrm : r ≤ m)
    (hkey : (m - r) * (Δ - r) ≤ r * (δ - r)) :
    ∃ E : Finset (V × V), (∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W ∧ R p.1 p.2) ∧
      (∀ u ∈ U, #(E.filter (·.1 = u)) = r) ∧ (∀ w ∈ W, #(E.filter (·.2 = w)) = r) :=
  exists_regular_of_cut R hU hW fun _ hS _ hT =>
    cut_inequality R hU hW hδU hδW hΔW hrδ hδΔ hrm hkey hS hT

omit [Fintype V] in
/-- The cut inequality for small degrees: `2δ ≥ m + 2r` suffices. -/
theorem cut_inequality_small (R : V → V → Prop) {U W : Finset V} {m r δ : ℕ}
    (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (hsmall : m + 2 * r ≤ 2 * δ) {S₁ T₂ : Finset V} (hS : S₁ ⊆ U) (hT : T₂ ⊆ W) :
    r * #S₁ ≤ r * #T₂ + ∑ w ∈ W \ T₂, #(S₁.filter (R · w)) := by
  set s := #S₁ with hs
  set t := #T₂ with ht
  have hsm : s ≤ m := hU ▸ card_le_card hS
  have htm : t ≤ m := hW ▸ card_le_card hT
  have hWT : #(W \ T₂) = m - t := by rw [card_sdiff_of_subset hT, hW]
  have hUS : #(U \ S₁) = m - s := by rw [card_sdiff_of_subset hS, hU]
  by_cases hst : s ≤ t
  · exact le_add_right (Nat.mul_le_mul_left r hst)
  push Not at hst
  by_cases htd : t + r ≤ δ
  · -- every vertex of `S₁` has at least `r` neighbours in `W ∖ T₂`
    have h1 : ∑ w ∈ W \ T₂, #(S₁.filter (R · w)) =
        ∑ u ∈ S₁, #((W \ T₂).filter (R u ·)) := sum_card_filter_comm R S₁ (W \ T₂)
    have h2 : ∀ u ∈ S₁, r ≤ #((W \ T₂).filter (R u ·)) := by
      intro u hu
      have h3 : W.filter (R u ·) ⊆ (W \ T₂).filter (R u ·) ∪ T₂ := by
        intro w hw
        simp only [mem_filter, mem_union, mem_sdiff] at hw ⊢
        by_cases hwT : w ∈ T₂
        · exact Or.inr hwT
        · exact Or.inl ⟨⟨hw.1, hwT⟩, hw.2⟩
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 := hδU u (hS hu)
      omega
    have h6 : r * s ≤ ∑ u ∈ S₁, #((W \ T₂).filter (R u ·)) := by
      calc r * s = ∑ _u ∈ S₁, r := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum h2
    rw [h1]
    exact h6.trans (le_add_left le_rfl)
  · -- every vertex of `W ∖ T₂` has at least `r` neighbours in `S₁`
    push Not at htd
    have h2 : ∀ w ∈ W \ T₂, r ≤ #(S₁.filter (R · w)) := by
      intro w hw
      have h3 : U.filter (R · w) ⊆ S₁.filter (R · w) ∪ (U \ S₁) := by
        intro u hu
        simp only [mem_filter, mem_union, mem_sdiff] at hu ⊢
        by_cases huS : u ∈ S₁
        · exact Or.inl ⟨huS, hu.2⟩
        · exact Or.inr ⟨hu.1, huS⟩
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 := hδW w (mem_sdiff.mp hw).1
      rw [hUS] at h4
      omega
    have h6 : r * (m - t) ≤ ∑ w ∈ W \ T₂, #(S₁.filter (R · w)) := by
      calc r * (m - t) = ∑ _w ∈ W \ T₂, r := by rw [sum_const, smul_eq_mul, hWT, mul_comm]
        _ ≤ _ := sum_le_sum h2
    have h7 : r * s ≤ r * t + r * (m - t) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left r (by omega)
    omega

/-- Regular spanning subgraphs of small degree: `2δ ≥ m + 2r` suffices. -/
theorem exists_regular_bipartite_small (R : V → V → Prop) {U W : Finset V} {m r δ : ℕ}
    (hU : #U = m) (hW : #W = m)
    (hδU : ∀ u ∈ U, δ ≤ #(W.filter (R u ·))) (hδW : ∀ w ∈ W, δ ≤ #(U.filter (R · w)))
    (hsmall : m + 2 * r ≤ 2 * δ) :
    ∃ E : Finset (V × V), (∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W ∧ R p.1 p.2) ∧
      (∀ u ∈ U, #(E.filter (·.1 = u)) = r) ∧ (∀ w ∈ W, #(E.filter (·.2 = w)) = r) :=
  exists_regular_of_cut R hU hW fun _ hS _ hT =>
    cut_inequality_small R hU hW hδU hδW hsmall hS hT

omit [Fintype V] in
/-- **Regular bipartite graphs are unions of perfect matchings** (König; via Kühn–Osthus
Proposition 6.1 of PALOMAR-2026-11-22-000032, `exists_permutation_factorization_of_regular`): an
`r`-regular set of pairs from `U` to `W` (with `|U| = |W|`) is the disjoint union of `r` perfect
matchings `f i : U ≃ W`. -/
theorem exists_matching_decomposition {U W : Finset V} (hUW : #U = #W) (E : Finset (V × V))
    (hE : ∀ p ∈ E, p.1 ∈ U ∧ p.2 ∈ W) {r : ℕ} (hU : ∀ u ∈ U, #(E.filter (·.1 = u)) = r)
    (hW : ∀ w ∈ W, #(E.filter (·.2 = w)) = r) :
    ∃ f : Fin r → (U ≃ W), (∀ i (u : U), ((u : V), (f i u : V)) ∈ E) ∧
      (∀ i j, i ≠ j → ∀ u, f i u ≠ f j u) ∧
      ∀ p ∈ E, ∃ i, ∃ u : U, (u : V) = p.1 ∧ (f i u : V) = p.2 := by
  have hc : Fintype.card U = Fintype.card W := by simpa using hUW
  let φ : U ≃ W := Fintype.equivOfCardEq hc
  let D : Digraph U := ⟨fun u u' => ((u : V), (φ u' : V)) ∈ E⟩
  have hout : ∀ u : U, outDegree D u = r := by
    intro u
    rw [← hU u u.2]
    unfold outDegree
    refine card_bij (fun u' _ => ((u : V), (φ u' : V))) (fun u' hu' => ?_)
      (fun a _ b _ h => ?_) (fun p hp => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hu' ⊢
      exact ⟨hu', by simp⟩
    · simp only [Prod.mk.injEq] at h
      exact φ.injective (Subtype.ext h.2)
    · simp only [mem_filter] at hp
      refine ⟨φ.symm ⟨p.2, (hE p hp.1).2⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, D]
        rw [← hp.2]
        exact hp.1
      · simp only [Equiv.apply_symm_apply]
        exact Prod.ext hp.2.symm rfl
  have hin : ∀ u' : U, inDegree D u' = r := by
    intro u'
    rw [← hW (φ u') (φ u').2]
    unfold inDegree inNeighbours
    refine card_bij (fun u _ => ((u : V), (φ u' : V))) (fun u hu => ?_)
      (fun a _ b _ h => ?_) (fun p hp => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      exact ⟨hu, by simp⟩
    · simp only [Prod.mk.injEq] at h
      exact Subtype.ext h.1
    · simp only [mem_filter] at hp
      refine ⟨⟨p.1, (hE p hp.1).1⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and, D]
        rw [← hp.2]
        exact hp.1
      · exact Prod.ext rfl hp.2.symm
  obtain ⟨F, hFD, hFdis⟩ := exists_permutation_factorization_of_regular D r
    fun u => ⟨hin u, hout u⟩
  refine ⟨fun i => (F i).trans φ, fun i u => ?_, fun i j hij u h => ?_, fun p hp => ?_⟩
  · have : D.Adj u (F i u) := by rw [← hFD]; exact ⟨i, rfl⟩
    exact this
  · exact hFdis i j hij u (φ.injective h)
  · have hadj : D.Adj ⟨p.1, (hE p hp).1⟩ (φ.symm ⟨p.2, (hE p hp).2⟩) := by
      simp only [D, Equiv.apply_symm_apply]
      exact hp
    rw [← hFD] at hadj
    obtain ⟨i, hi⟩ := hadj
    refine ⟨i, ⟨p.1, (hE p hp).1⟩, rfl, ?_⟩
    simp only [Equiv.trans_apply]
    rw [hi, Equiv.apply_symm_apply]

end CKLOT
