/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Slices

/-!
# Many localized Hamilton exceptional systems (CKLOT, Lemma 2.5.3)

* `coreGraph G A A₀ B B₀` (`G° = G - G[A] - G[B] - G[A₀] - G[B₀]`) and
  `IsExcScheme.toCore`: removing the edges inside `A₀` and `B₀` keeps an exceptional scheme.
* `IsFramework.mono`: spanning subgraphs of frameworks are frameworks.
* `card_pairs_avoid_left/right`: `e_{G-v}(S, T) = e(S, T) - d(v, T)` for `v ∈ S`.
* `cross_lower`: if `δ(G) ≥ n/2` then `e(A', B') ≥ n/2` and `e_{G-v}(A', B') ≥ (1/2 - ε₀) n - 1`.
* `exists_localized_hes` (**Lemma 2.5.3**): `K² N₀` edge-disjoint Hamilton exceptional systems,
  `N₀` of them `(i, i')`-localized for every `i, i'`, whenever `N₀ ≤ (1/4 - φ) n / K²`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

section Core

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- `G° = G - G[A] - G[B] - G[A₀] - G[B₀]`. -/
def coreGraph (A A₀ B B₀ : Finset V) : SimpleGraph V where
  Adj u v := (crossGraph G A B).Adj u v ∧ ¬ (u ∈ A₀ ∧ v ∈ A₀) ∧ ¬ (u ∈ B₀ ∧ v ∈ B₀)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.1 ⟨h'.2, h'.1⟩, fun h' => h.2.2 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1.1⟩

instance [DecidableRel G.Adj] (A A₀ B B₀ : Finset V) :
    DecidableRel (coreGraph G A A₀ B B₀).Adj := fun u v =>
  decidable_of_iff ((crossGraph G A B).Adj u v ∧ ¬ (u ∈ A₀ ∧ v ∈ A₀) ∧ ¬ (u ∈ B₀ ∧ v ∈ B₀))
    Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem coreGraph_adj {A A₀ B B₀ : Finset V} {u v : V} :
    (coreGraph G A A₀ B B₀).Adj u v ↔ (G.Adj u v ∧ ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))) ∧
      ¬ (u ∈ A₀ ∧ v ∈ A₀) ∧ ¬ (u ∈ B₀ ∧ v ∈ B₀) := Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem coreGraph_le (A A₀ B B₀ : Finset V) : coreGraph G A A₀ B B₀ ≤ G := fun _ _ h => h.1.1

variable [DecidableRel G.Adj]

theorem neighboursIn_le_of_le {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (T : Finset V) (v : V) : neighboursIn H T v ≤ neighboursIn G T v := by
  unfold neighboursIn
  exact card_le_card fun w hw => by
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
    exact ⟨hle hw.1, hw.2⟩

theorem card_pairs_le_of_le {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G)
    (S T : Finset V) : #(pairs H S T) ≤ #(pairs G S T) :=
  card_le_card fun p hp => by
    simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1, hle hp.2.2⟩

variable {A A₀ B B₀ : Finset V}

theorem neighboursIn_core {T : Finset V} (hT : ∀ w ∈ T, w ∉ A₀ ∧ w ∉ B₀) (v : V) :
    neighboursIn (coreGraph G A A₀ B B₀) T v = neighboursIn (crossGraph G A B) T v := by
  unfold neighboursIn
  congr 1
  ext w
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, coreGraph_adj, crossGraph_adj]
  constructor
  · rintro ⟨h, hw⟩; exact ⟨h.1, hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨h, fun h' => (hT w hw).1 h'.2, fun h' => (hT w hw).2 h'.2⟩, hw⟩

theorem pairs_core {S T : Finset V} (hT : ∀ w ∈ T, w ∉ A₀ ∧ w ∉ B₀) :
    pairs (coreGraph G A A₀ B B₀) S T = pairs (crossGraph G A B) S T := by
  ext p
  simp only [pairs, mem_filter, mem_univ, true_and, coreGraph_adj, crossGraph_adj]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3, fun h' => (hT _ h2).1 h'.2, fun h' => (hT _ h2).2 h'.2⟩

/-- The exceptional scheme survives the removal of the edges inside `A₀` and `B₀`. -/
theorem IsExcScheme.toCore {K m : ℕ} {ε₀ ε : ℝ} {Acl Bcl : Fin K → Finset V}
    (hS : IsExcScheme (crossGraph G A B) K m ε₀ ε A₀ B₀ Acl Bcl) :
    IsExcScheme (coreGraph G A A₀ B B₀) K m ε₀ ε A₀ B₀ Acl Bcl := by
  have hP := hS.partition
  have hAi : ∀ i, ∀ w ∈ Acl i, w ∉ A₀ ∧ w ∉ B₀ := fun i w hw =>
    ⟨notMem_A₀_of_Acl hP hw, notMem_B₀_of_Acl hP hw⟩
  have hBi : ∀ i, ∀ w ∈ Bcl i, w ∉ A₀ ∧ w ∉ B₀ := fun i w hw =>
    ⟨notMem_A₀_of_Bcl hP hw, notMem_B₀_of_Bcl hP hw⟩
  have hA : ∀ w ∈ clusterUnion Acl, w ∉ A₀ ∧ w ∉ B₀ := fun w hw => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hw; exact hAi j w hj
  have hB : ∀ w ∈ clusterUnion Bcl, w ∉ A₀ ∧ w ∉ B₀ := fun w hw => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hw; exact hBi j w hj
  have hle : coreGraph G A A₀ B B₀ ≤ crossGraph G A B := fun _ _ h => h.1
  refine ⟨hP, fun u v h => hS.noA u v h.1, fun u v h => hS.noB u v h.1, fun v hv => ?_,
    fun v hv => ?_, fun v i => ?_, fun v i => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i i' => ?_⟩
  · exact lt_of_le_of_lt (by exact_mod_cast neighboursIn_le_of_le _ hle _ v) (hS.fewA v hv)
  · exact lt_of_le_of_lt (by exact_mod_cast neighboursIn_le_of_le _ hle _ v) (hS.fewB v hv)
  · rw [neighboursIn_core G (hAi i), neighboursIn_core G hA]; exact hS.degA v i
  · rw [neighboursIn_core G (hBi i), neighboursIn_core G hB]; exact hS.degB v i
  · rw [pairs_core G (hAi i), pairs_core G hA]; exact hS.e_A₀A i
  · rw [pairs_core G (hAi i), pairs_core G hA]; exact hS.e_B₀A i
  · rw [pairs_core G (hBi i), pairs_core G hB]; exact hS.e_A₀B i
  · rw [pairs_core G (hBi i), pairs_core G hB]; exact hS.e_B₀B i
  · rw [pairs_core G (hBi i'), pairs_core G hB]; exact hS.e_AB i i'

end Core

section Frameworks

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A spanning subgraph of an `(ε₀, K)`-framework is an `(ε₀, K)`-framework. -/
theorem IsFramework.mono {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) {H : SimpleGraph V} [DecidableRel H.Adj] (hle : H ≤ G) :
    IsFramework H ε₀ K A A₀ B B₀ where
  disjoint_A_A₀ := hF.disjoint_A_A₀
  disjoint_A_B := hF.disjoint_A_B
  disjoint_A_B₀ := hF.disjoint_A_B₀
  disjoint_A₀_B := hF.disjoint_A₀_B
  disjoint_A₀_B₀ := hF.disjoint_A₀_B₀
  disjoint_B_B₀ := hF.disjoint_B_B₀
  cover := hF.cover
  cross := le_trans (by exact_mod_cast card_pairs_le_of_le G hle _ _) hF.cross
  card_eq := hF.card_eq
  dvd := hF.dvd
  card_exceptional_le := hF.card_exceptional_le
  card_exceptional := hF.card_exceptional
  few_A := fun v hv => lt_of_le_of_lt (by exact_mod_cast neighboursIn_le_of_le G hle _ v)
    (hF.few_A v hv)
  few_B := fun v hv => lt_of_le_of_lt (by exact_mod_cast neighboursIn_le_of_le G hle _ v)
    (hF.few_B v hv)

variable (G)

/-- `e_{G - v}(S, T) + d(v, T) = e(S, T)` for `v ∈ S ∖ T`. -/
theorem card_pairs_avoid_left {S T : Finset V} {v : V} (hvS : v ∈ S) (hvT : v ∉ T) :
    #((pairs G S T).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) + neighboursIn G T v =
      #(pairs G S T) := by
  have h := card_filter_add_card_filter_not (s := pairs G S T)
    (fun p : V × V => p.1 ≠ v ∧ p.2 ≠ v)
  rw [← h]
  congr 1
  unfold neighboursIn
  refine card_bij (fun w _ => (v, w)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun p hp => ?_)
  · simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
    simp only [pairs, mem_filter, mem_univ, true_and, ne_eq, not_and, not_not]
    exact ⟨⟨hvS, hw.2, hw.1⟩, by simp⟩
  · exact (Prod.mk.inj h).2
  · simp only [pairs, mem_filter, mem_univ, true_and, ne_eq, not_and, not_not] at hp
    have h1 : p.1 = v := by
      by_contra h1
      exact hvT (hp.2 h1 ▸ hp.1.2.1)
    refine ⟨p.2, ?_, Prod.ext h1.symm rfl⟩
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨h1 ▸ hp.1.2.2, hp.1.2.1⟩

/-- `e_{G - v}(S, T) + d(v, S) = e(S, T)` for `v ∈ T ∖ S`. -/
theorem card_pairs_avoid_right {S T : Finset V} {v : V} (hvT : v ∈ T) (hvS : v ∉ S) :
    #((pairs G S T).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) + neighboursIn G S v =
      #(pairs G S T) := by
  have h := card_filter_add_card_filter_not (s := pairs G S T)
    (fun p : V × V => p.1 ≠ v ∧ p.2 ≠ v)
  rw [← h]
  congr 1
  unfold neighboursIn
  refine card_bij (fun w _ => (w, v)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun p hp => ?_)
  · simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
    simp only [pairs, mem_filter, mem_univ, true_and, ne_eq, not_and, not_not]
    exact ⟨⟨hw.2, hvT, hw.1.symm⟩, by simp⟩
  · exact (Prod.mk.inj h).1
  · simp only [pairs, mem_filter, mem_univ, true_and, ne_eq, not_and, not_not] at hp
    have h1 : p.1 ≠ v := fun h1 => hvS (h1 ▸ hp.1.1)
    have h2 : p.2 = v := hp.2 h1
    refine ⟨p.1, ?_, Prod.ext rfl h2.symm⟩
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨h2 ▸ hp.1.2.2.symm, hp.1.1⟩

end Frameworks

/-! ### Vertices of exceptional systems lie on edges -/

theorem exists_adj_of_mem_chain {α : Type*} {R : α → α → Prop} :
    ∀ {a b : α} {l : List α}, (a :: b :: l).IsChain R → ∀ x ∈ a :: b :: l,
      ∃ w, R x w ∨ R w x
  | a, b, [], hc, x, hx => by
    rw [List.isChain_pair] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨b, Or.inl hc⟩
    · exact ⟨a, Or.inr hc⟩
  | a, b, c :: l, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, Or.inl hc.1⟩
    · exact exists_adj_of_mem_chain hc.2 x hx

theorem ExcSys.exists_adj_of_mem_verts {α : Type*} {J : ExcSys α} {R : α → α → Prop}
    (hR : ∀ q ∈ J.paths, Link R q.src q.inner q.tgt) {v : α} (hv : v ∈ J.verts) :
    ∃ w, R v w ∨ R w v := by
  obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  have hc : q.toList.IsChain R := hR q hq
  obtain ⟨b, l', hbl⟩ := List.exists_cons_of_ne_nil
    (show q.inner ++ [q.tgt] ≠ [] by simp)
  have e : q.toList = q.src :: b :: l' := by simp only [JPath.toList, hbl]
  rw [e] at hc hvl
  exact exists_adj_of_mem_chain hc v hvl

/-! ### Edges between `A'` and `B'` -/

section CrossLower

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem compl_A'_eq {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) : (A₀ ∪ A)ᶜ = B₀ ∪ B := by
  ext v
  simp only [mem_compl, mem_union]
  constructor
  · intro h
    rcases hF.cover v with h' | h' | h' | h'
    · exact absurd (Or.inr h') h
    · exact absurd (Or.inl h') h
    · exact Or.inr h'
    · exact Or.inl h'
  · rintro (h | h) (h' | h')
    · exact disjoint_left.mp hF.disjoint_A₀_B₀ h' h
    · exact disjoint_left.mp hF.disjoint_A_B₀ h' h
    · exact disjoint_left.mp hF.disjoint_A₀_B h' h
    · exact disjoint_left.mp hF.disjoint_A_B h' h

/-- If `δ(G) ≥ n/2` then `e(A', B') ≥ n/2`, and `e_{G-v}(A', B') ≥ (1/2 - ε₀) n - 1` for every
`v ∈ V₀` (the inequalities (2.5.2), (2.5.3) of the memoir). -/
theorem cross_lower {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀) (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v)
    (hA' : ∀ v ∈ A₀ ∪ A, G.degree v ≤ 2 * neighboursIn G (A₀ ∪ A) v)
    (hB' : ∀ v ∈ B₀ ∪ B, G.degree v ≤ 2 * neighboursIn G (B₀ ∪ B) v) (hε₀ : ε₀ ≤ 1 / 2) :
    (Fintype.card V : ℝ) / 2 ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) ∧
    ∀ v ∈ A₀ ∪ B₀, (1 / 2 - ε₀) * Fintype.card V - 1 ≤
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) := by
  set n := Fintype.card V with hn
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hF.disjoint_A₀_B₀, hF.disjoint_A₀_B⟩,
      disjoint_union_right.mpr ⟨hF.disjoint_A_B₀, hF.disjoint_A_B⟩⟩
  have hcompl := compl_A'_eq G hF
  have hcompl' : (B₀ ∪ B)ᶜ = A₀ ∪ A := by rw [← hcompl, compl_compl]
  have hab : #(A₀ ∪ A) + #(B₀ ∪ B) = n := by
    rw [← card_union_of_disjoint hST, ← hcompl, union_compl, card_univ]
  have hA'c : #(A₀ ∪ A) = #A₀ + #A := card_union_of_disjoint hF.disjoint_A_A₀.symm
  have hB'c : #(B₀ ∪ B) = #B₀ + #B := card_union_of_disjoint hF.disjoint_B_B₀.symm
  have hAB := hF.card_eq
  have hAB₀ := hF.card_exceptional_le
  have hexc : (#A₀ : ℝ) + #B₀ ≤ ε₀ * n := by
    have := hF.card_exceptional; push_cast at this; exact this
  have hε₀n : 0 ≤ ε₀ * n := le_trans (by positivity) hexc
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hD : ∀ v, (n + 1) / 2 ≤ G.degree v := fun v => by have := hδ v; omega
  have h221 := card_pairs_compl_ge G hD (B₀ ∪ B)
  rw [hcompl', card_pairs_comm] at h221
  have hdeg : ∀ v, G.degree v = neighboursIn G (A₀ ∪ A) v + neighboursIn G (B₀ ∪ B) v :=
    fun v => by rw [degree_eq_add G (A₀ ∪ A) v, hcompl]
  have hlt : ∀ v, G.degree v < n := G.degree_lt_card_verts
  by_cases hcase : 2 * #(B₀ ∪ B) < n
  · have h2 : 2 * #(B₀ ∪ B) ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by
      have : 2 ≤ (n + 1) / 2 + 1 - #(B₀ ∪ B) := by omega
      exact (Nat.mul_le_mul_right _ this).trans h221
    have hB2 : (n : ℝ) - ε₀ * n ≤ 2 * #(B₀ ∪ B) := by
      have h : n ≤ 2 * #(B₀ ∪ B) + #A₀ + #B₀ := by omega
      have h' : (n : ℝ) ≤ 2 * #(B₀ ∪ B) + #A₀ + #B₀ := by exact_mod_cast h
      linarith
    have h2' : (2 * #(B₀ ∪ B) : ℝ) ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h2
    refine ⟨by nlinarith, fun v hv => ?_⟩
    rcases mem_union.mp hv with hvA | hvB
    · have hvS : v ∈ A₀ ∪ A := mem_union_left _ hvA
      have hvT : v ∉ B₀ ∪ B := disjoint_left.mp hST hvS
      have h1 := card_pairs_avoid_left G hvS hvT
      have h3 := hA' v hvS
      have h4 := hdeg v
      have h5 := hlt v
      have h6 : 2 * neighboursIn G (B₀ ∪ B) v + 1 ≤ n := by omega
      have h6' : (2 * neighboursIn G (B₀ ∪ B) v + 1 : ℝ) ≤ n := by exact_mod_cast h6
      have h1' : ((#((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ) +
          neighboursIn G (B₀ ∪ B) v = #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h1
      nlinarith
    · have hvT : v ∈ B₀ ∪ B := mem_union_left _ hvB
      have hvS : v ∉ A₀ ∪ A := disjoint_right.mp hST hvT
      have h1 := card_pairs_avoid_right G hvT hvS
      have h3 := hB' v hvT
      have h4 := hdeg v
      have h5 := hlt v
      have h6 : 2 * neighboursIn G (A₀ ∪ A) v + 1 ≤ n := by omega
      have h6' : (2 * neighboursIn G (A₀ ∪ A) v + 1 : ℝ) ≤ n := by exact_mod_cast h6
      have h1' : ((#((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ) +
          neighboursIn G (A₀ ∪ A) v = #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h1
      nlinarith
  · have hBn : 2 * #(B₀ ∪ B) = n := by omega
    have hAn : 2 * #(A₀ ∪ A) = n := by omega
    have h1 : #(B₀ ∪ B) ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by
      have : 1 ≤ (n + 1) / 2 + 1 - #(B₀ ∪ B) := by omega
      exact (Nat.le_mul_of_pos_left _ this).trans h221
    have h1' : (#(B₀ ∪ B) : ℝ) ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h1
    have hBn' : (2 * #(B₀ ∪ B) : ℝ) = n := by exact_mod_cast hBn
    refine ⟨by linarith, fun v hv => ?_⟩
    -- every vertex has a neighbour on the other side
    have hcrossA : ∀ w ∈ A₀ ∪ A, 1 ≤ neighboursIn G (B₀ ∪ B) w := fun w hw => by
      have e1 := neighboursIn_le_card_sub_one G hw
      have e2 := hdeg w
      have e3 := hδ w
      have e4 : 0 < #_ := card_pos.mpr ⟨w, hw⟩
      omega
    have hcrossB : ∀ w ∈ B₀ ∪ B, 1 ≤ neighboursIn G (A₀ ∪ A) w := fun w hw => by
      have e1 := neighboursIn_le_card_sub_one G hw
      have e2 := hdeg w
      have e3 := hδ w
      have e4 : 0 < #_ := card_pos.mpr ⟨w, hw⟩
      omega
    suffices h : #(A₀ ∪ A) - 1 ≤ #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter
        fun p => p.1 ≠ v ∧ p.2 ≠ v) by
      have hA1 : 1 ≤ #(A₀ ∪ A) := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exfalso; exact absurd (h0 ▸ hlt v) (Nat.not_lt_zero _)
        · omega
      have h' : ((#(A₀ ∪ A) - 1 : ℕ) : ℝ) ≤ #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter
          fun p => p.1 ≠ v ∧ p.2 ≠ v) := by exact_mod_cast h
      have hAn' : (2 * #(A₀ ∪ A) : ℝ) = n := by exact_mod_cast hAn
      rw [Nat.cast_sub hA1] at h'
      push_cast at h'
      nlinarith
    rcases mem_union.mp hv with hvA | hvB
    · have hvS : v ∈ A₀ ∪ A := mem_union_left _ hvA
      have hsub : pairs G ((A₀ ∪ A).erase v) (B₀ ∪ B) ⊆
          (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v := by
        intro p hp
        simp only [pairs, mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
        exact ⟨⟨hp.1.2, hp.2.1, hp.2.2⟩, hp.1.1,
          fun h => disjoint_left.mp hST hvS (h ▸ hp.2.1)⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_pairs, ← card_erase_of_mem hvS]
      calc #((A₀ ∪ A).erase v) = ∑ _w ∈ (A₀ ∪ A).erase v, 1 := by simp
        _ ≤ _ := sum_le_sum fun w hw => hcrossA w (mem_of_mem_erase hw)
    · have hvT : v ∈ B₀ ∪ B := mem_union_left _ hvB
      have hsub : pairs G (A₀ ∪ A) ((B₀ ∪ B).erase v) ⊆
          (pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v := by
        intro p hp
        simp only [pairs, mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
        exact ⟨⟨hp.1, hp.2.1.2, hp.2.2⟩, fun h => disjoint_right.mp hST hvT (h ▸ hp.1),
          hp.2.1.1⟩
      refine le_trans ?_ (card_le_card hsub)
      have hBA : #(A₀ ∪ A) = #(B₀ ∪ B) := by omega
      rw [card_pairs_comm, card_pairs, hBA, ← card_erase_of_mem hvT]
      calc #((B₀ ∪ B).erase v) = ∑ _w ∈ (B₀ ∪ B).erase v, 1 := by simp
        _ ≤ _ := sum_le_sum fun w hw => hcrossB w (mem_of_mem_erase hw)

end CrossLower

/-! ### Lemma 2.5.3 -/

section Lemma253

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem neighboursIn_mono' {H : SimpleGraph V} [DecidableRel H.Adj] {S T : Finset V}
    (h : S ⊆ T) (v : V) : neighboursIn H S v ≤ neighboursIn H T v := by
  unfold neighboursIn
  exact card_le_card fun w hw => by
    simp only [mem_filter] at hw ⊢
    exact ⟨hw.1, h hw.2⟩

/-- **Lemma 2.5.3.** Let `(G, A, A₀, B, B₀)` be an `(ε₀, K)`-framework with `δ(G) ≥ n/2` in which
every vertex of `A'` (of `B'`) has at least half of its neighbours in `A'` (in `B'`), and let
`A = A₁ ∪ ⋯ ∪ A_K`, `B = B₁ ∪ ⋯ ∪ B_K` be such that `(G - G[A] - G[B], P)` is a
`(K, m, ε₀, ε)`-exceptional scheme. Under the explicit parameter conditions below (the memoir's
`1/n ≪ ε₀ ≪ ε ≪ φ, 1/K`, with `ε₁` playing the role of `√ε`), for every `N₀ ≤ (1/4 - φ) n / K²`
there are `K² N₀` edge-disjoint Hamilton exceptional systems with parameter `ε₀` in `G`, exactly
`N₀` of which are `(i, i')`-localized for every `i, i' ≤ K`. -/
theorem exists_localized_hes {ε₀ ε ε₁ φ : ℝ} {K m N₀ : ℕ} (hK : 0 < K)
    {A A₀ B B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀)
    (hδ : ∀ v, Fintype.card V ≤ 2 * G.degree v)
    (hA' : ∀ v ∈ A₀ ∪ A, G.degree v ≤ 2 * neighboursIn G (A₀ ∪ A) v)
    (hB' : ∀ v ∈ B₀ ∪ B, G.degree v ≤ 2 * neighboursIn G (B₀ ∪ B) v)
    (hAcl : clusterUnion Acl = A) (hBcl : clusterUnion Bcl = B)
    (hS : IsExcScheme (crossGraph G A B) K m ε₀ ε A₀ B₀ Acl Bcl)
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε₁ : (4 * ε + ε₀) / K ^ 2 + ε₀ ≤ ε₁)
    (hε₁n : 6 * ε₀ * Fintype.card V + 12 ≤ ε₁ * Fintype.card V)
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V)
    (hφ : 4 * ε + ε₀ + 2 * K ^ 2 * ε₁ ≤ 2 * φ) (hsmall : ε₀ + 6 * ε + K ^ 2 * ε₀ ≤ 1 / 8)
    (hn8 : (8 : ℝ) ≤ Fintype.card V) (hφ0 : 0 ≤ φ)
    (hN₀ : (N₀ : ℝ) ≤ (1 / 4 - φ) * Fintype.card V / K ^ 2) :
    ∃ J : Fin K → Fin K → Fin N₀ → ExcSys V,
      (∀ i i' s, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J i i' s) ∧
        (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i') ∧ (J i i' s).ℓ = 1) ∧
      (∀ i i' s, ∀ q ∈ (J i i' s).paths, Link G.Adj q.src q.inner q.tgt) ∧
      (∀ i i' s j j' t, ∀ e ∈ (J i i' s).edges, e ∈ (J j j' t).edges →
        i = j ∧ i' = j' ∧ s = t) := by
  set n := Fintype.card V with hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hexc : (#A₀ : ℝ) + #B₀ ≤ ε₀ * n := by
    have := hF.card_exceptional; push_cast at this; exact this
  have hA₀n : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB₀n : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  have hε₀0 : 0 ≤ ε₀ := by
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h (by linarith : (0 : ℝ) < n)
    linarith
  have hε0 : 0 < ε := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hn0
    linarith
  have hK2ε₀ : 0 ≤ (K : ℝ) ^ 2 * ε₀ := by positivity
  have hε₀half : ε₀ ≤ 1 / 2 := by linarith
  have hε4 : 4 * ε ≤ 1 := by linarith
  obtain ⟨he_half, havoid⟩ := cross_lower G hF hδ hA' hB' hε₀half
  have hdeg : ∀ v, (G.degree v : ℝ) = neighboursIn G A₀ v + neighboursIn G A v +
      (neighboursIn G B₀ v + neighboursIn G B v) := by
    intro v
    have h := degree_eq_add G (A₀ ∪ A) v
    rw [compl_A'_eq G hF, neighboursIn_union_of_disjoint G hF.disjoint_A_A₀.symm,
      neighboursIn_union_of_disjoint G hF.disjoint_B_B₀.symm] at h
    exact_mod_cast h
  subst hAcl hBcl
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set Gc := coreGraph G A A₀ B B₀ with hGc
  have hSc : IsExcScheme Gc K m ε₀ ε A₀ B₀ Acl Bcl := hS.toCore G
  have hP := hS.partition
  obtain ⟨σ, hdisj, hloc, hpairs, hdegs⟩ := exists_slices Gc hK hSc
    (fun u v h => h.2.1) hεn hε₀
  -- the core graph agrees with `G` on the relevant edges
  have hAV₀ : ∀ w ∈ A, w ∉ A₀ ∧ w ∉ B₀ := fun w hw => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hw
    exact ⟨notMem_A₀_of_Acl hP hj, notMem_B₀_of_Acl hP hj⟩
  have hBV₀ : ∀ w ∈ B, w ∉ A₀ ∧ w ∉ B₀ := fun w hw => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hw
    exact ⟨notMem_A₀_of_Bcl hP hj, notMem_B₀_of_Bcl hP hj⟩
  have hV₀A : ∀ v ∈ A₀ ∪ B₀, v ∉ A ∧ v ∉ B := fun v hv =>
    ⟨fun h => (mem_union.mp hv).elim (hAV₀ v h).1 (hAV₀ v h).2,
     fun h => (mem_union.mp hv).elim (hBV₀ v h).1 (hBV₀ v h).2⟩
  have hcoreN : ∀ v ∈ A₀ ∪ B₀, ∀ T : Finset V, (∀ w ∈ T, w ∉ A₀ ∧ w ∉ B₀) →
      neighboursIn Gc T v = neighboursIn G T v := by
    intro v hv T hT
    unfold neighboursIn
    congr 1
    ext w
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, hGc, coreGraph_adj]
    constructor
    · rintro ⟨h, hw⟩; exact ⟨h.1.1, hw⟩
    · rintro ⟨h, hw⟩
      refine ⟨⟨⟨h, ?_⟩, fun h' => (hT w hw).1 h'.2, fun h' => (hT w hw).2 h'.2⟩, hw⟩
      rintro (h' | h')
      · exact (hV₀A v hv).1 h'.1
      · exact (hV₀A v hv).2 h'.1
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hF.disjoint_A₀_B₀, hF.disjoint_A₀_B⟩,
      disjoint_union_right.mpr ⟨hF.disjoint_A_B₀, hF.disjoint_A_B⟩⟩
  have hcoreP : pairs Gc (A₀ ∪ A) (B₀ ∪ B) = pairs G (A₀ ∪ A) (B₀ ∪ B) := by
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, hGc, coreGraph_adj]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.1.1⟩
    · rintro ⟨h1, h2, h3⟩
      have hne : ∀ X Y : Finset V, X ⊆ A₀ ∪ A → Y ⊆ B₀ ∪ B → ¬ (p.1 ∈ Y ∧ p.2 ∈ Y) := by
        intro X Y _ hY h
        exact disjoint_left.mp hST h1 (hY h.1)
      refine ⟨h1, h2, ⟨h3, ?_⟩, ?_, ?_⟩
      · rintro (⟨-, h'⟩ | ⟨h', -⟩)
        · exact disjoint_left.mp hST (mem_union_right _ h') h2
        · exact disjoint_left.mp hST h1 (mem_union_right _ h')
      · rintro ⟨-, h'⟩; exact disjoint_left.mp hST (mem_union_left _ h') h2
      · rintro ⟨h', -⟩; exact disjoint_left.mp hST h1 (mem_union_left _ h')
  set e := #(pairs G (A₀ ∪ A) (B₀ ∪ B)) with he_def
  -- the conditions of Lemma 2.5.1 in every slice
  set α : ℝ := (1 / 4 - φ) / K ^ 2 with hα
  have hαK : α * K ^ 2 = 1 / 4 - φ := by rw [hα]; field_simp
  have key : ∀ i i', ∃ J : Fin N₀ → ExcSys V,
      (∀ s, IsHES A A₀ B B₀ ε₀ n (J s) ∧ (J s).ℓ = 1) ∧
      (∀ s, ∀ q ∈ (J s).paths, Link (sliceGraph Gc σ i i').Adj q.src q.inner q.tgt) ∧
      (∀ s t, ∀ x ∈ (J s).edges, x ∈ (J t).edges → s = t) := by
    intro i i'
    set H := sliceGraph Gc σ i i' with hH
    have hHle : H ≤ G := (sliceGraph_le Gc σ i i').trans (coreGraph_le G A A₀ B B₀)
    have hFH : IsFramework H ε₀ K A A₀ B B₀ := hF.mono hHle
    have hpH := hpairs i i'
    rw [hcoreP] at hpH
    -- `e(H) ≥ ((1/2 - 4ε) n) / K²`
    have heM : (1 / 2 - 4 * ε) * n ≤ (e : ℝ) - 4 * ε * max (n : ℝ) e := by
      rcases le_total (e : ℝ) n with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * ε) (by linarith : (0 : ℝ) ≤ e - n)
        linarith
    have hHe : (1 / 2 - 4 * ε) * n / K ^ 2 ≤ #(pairs H (A₀ ∪ A) (B₀ ∪ B)) :=
      le_trans (div_le_div_of_nonneg_right heM hK2.le) hpH
    -- slice degrees of the exceptional vertices
    have hsA : ∀ v ∈ A₀ ∪ B₀, (neighboursIn G A v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2 ≤
        neighboursIn H A v ∧ (neighboursIn H A v : ℝ) ≤
          neighboursIn G A v / K ^ 2 + 2 * ε * n / K ^ 2 := by
      intro v hv
      have h := (hdegs i i' v hv).1
      rw [hcoreN v hv A hAV₀] at h
      exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hsB : ∀ v ∈ A₀ ∪ B₀, (neighboursIn G B v : ℝ) / K ^ 2 - 2 * ε * n / K ^ 2 ≤
        neighboursIn H B v ∧ (neighboursIn H B v : ℝ) ≤
          neighboursIn G B v / K ^ 2 + 2 * ε * n / K ^ 2 := by
      intro v hv
      have h := (hdegs i i' v hv).2
      rw [hcoreN v hv B hBV₀] at h
      exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    have hsplitA : ∀ X : SimpleGraph V, [DecidableRel X.Adj] → ∀ v,
        (neighboursIn X (A₀ ∪ A) v : ℝ) = neighboursIn X A₀ v + neighboursIn X A v :=
      fun X _ v => by exact_mod_cast neighboursIn_union_of_disjoint X hF.disjoint_A_A₀.symm v
    have hsplitB : ∀ X : SimpleGraph V, [DecidableRel X.Adj] → ∀ v,
        (neighboursIn X (B₀ ∪ B) v : ℝ) = neighboursIn X B₀ v + neighboursIn X B v :=
      fun X _ v => by exact_mod_cast neighboursIn_union_of_disjoint X hF.disjoint_B_B₀.symm v
    have hHA₀ : ∀ v, (neighboursIn H A₀ v : ℝ) ≤ #A₀ := fun v => by
      exact_mod_cast DenseHamDecomp.neighboursIn_le_card H A₀ v
    have hHB₀ : ∀ v, (neighboursIn H B₀ v : ℝ) ≤ #B₀ := fun v => by
      exact_mod_cast DenseHamDecomp.neighboursIn_le_card H B₀ v
    have hGA₀ : ∀ v, (neighboursIn G A₀ v : ℝ) ≤ #A₀ := fun v => by
      exact_mod_cast DenseHamDecomp.neighboursIn_le_card G A₀ v
    have hGB₀ : ∀ v, (neighboursIn G B₀ v : ℝ) ≤ #B₀ := fun v => by
      exact_mod_cast DenseHamDecomp.neighboursIn_le_card G B₀ v
    have hGBB' : ∀ v, (neighboursIn G B v : ℝ) ≤ neighboursIn G (B₀ ∪ B) v := fun v => by
      exact_mod_cast neighboursIn_mono' subset_union_right v
    have hGAA' : ∀ v, (neighboursIn G A v : ℝ) ≤ neighboursIn G (A₀ ∪ A) v := fun v => by
      exact_mod_cast neighboursIn_mono' subset_union_right v
    have hHAA' : ∀ v, (neighboursIn H A v : ℝ) ≤ neighboursIn H (A₀ ∪ A) v := fun v => by
      exact_mod_cast neighboursIn_mono' subset_union_right v
    have hHBB' : ∀ v, (neighboursIn H B v : ℝ) ≤ neighboursIn H (B₀ ∪ B) v := fun v => by
      exact_mod_cast neighboursIn_mono' subset_union_right v
    have hdegG' : ∀ v, (G.degree v : ℝ) = neighboursIn G (A₀ ∪ A) v +
        neighboursIn G (B₀ ∪ B) v := fun v => by
      have h := degree_eq_add G (A₀ ∪ A) v
      rw [compl_A'_eq G hF] at h
      exact_mod_cast h
    have hdegH : ∀ v, (neighboursIn H A v : ℝ) + neighboursIn H B v ≤ H.degree v := by
      intro v
      have h := degree_eq_add H (A ∪ B) v
      rw [neighboursIn_union_of_disjoint H hF.disjoint_A_B] at h
      have : (H.degree v : ℝ) = neighboursIn H A v + neighboursIn H B v +
          neighboursIn H (A ∪ B)ᶜ v := by exact_mod_cast h
      have h0 : (0 : ℝ) ≤ neighboursIn H (A ∪ B)ᶜ v := Nat.cast_nonneg _
      linarith
    refine exists_many_hes H hFH (α := α) hε₁n hsq ?_ ?_ ?_ ?_ ?_ N₀
      (by rw [hα]; rw [div_mul_eq_mul_div]; exact hN₀)
    -- (a)
    · have h1 : 0 ≤ (2 * φ - 4 * ε - 2 * K ^ 2 * ε₁) * n := mul_nonneg (by linarith) hn0
      have h2 : 2 * (α + ε₁) * n * K ^ 2 = 2 * (α * K ^ 2) * n + 2 * K ^ 2 * ε₁ * n := by ring
      have hgoal : 2 * (α + ε₁) * n ≤ (1 / 2 - 4 * ε) * n / K ^ 2 := by
        rw [le_div_iff₀ hK2, h2, hαK]; linarith
      exact hgoal.trans hHe
    -- (b)
    · intro v hv
      rcases mem_union.mp hv with hvA | hvB
      · have hvS : v ∈ A₀ ∪ A := mem_union_left _ hvA
        have hvT : v ∉ B₀ ∪ B := disjoint_left.mp hST hvS
        have h1 := card_pairs_avoid_left H hvS hvT
        have h1' : ((#((pairs H (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ)
            + neighboursIn H (B₀ ∪ B) v = #(pairs H (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h1
        have h2 := card_pairs_avoid_left G hvS hvT
        have h2' : ((#((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ)
            + neighboursIn G (B₀ ∪ B) v = e := by exact_mod_cast h2
        have h3 := havoid v hv
        have h4 := (hsB v hv).2
        have h5 := hsplitB H v
        have h6 := hHB₀ v
        have h7 := hGBB' v
        have h8 : (neighboursIn G (B₀ ∪ B) v : ℝ) ≤ n / 2 := by
          have := hA' v hvS
          have := hdegG' v
          have := G.degree_lt_card_verts v
          have h' : (G.degree v : ℝ) ≤ 2 * neighboursIn G (A₀ ∪ A) v := by exact_mod_cast hA' v hvS
          have h'' : (G.degree v : ℝ) < n := by exact_mod_cast G.degree_lt_card_verts v
          linarith
        -- the numerator
        have hnum : (1 / 2 - ε₀ - 6 * ε) * n - 1 ≤
            (e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (B₀ ∪ B) v - 2 * ε * n := by
          rcases le_total (e : ℝ) n with h | h
          · rw [max_eq_left h]; linarith
          · rw [max_eq_right h]
            have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * ε) (by linarith : (0 : ℝ) ≤ e - n)
            linarith
        have hpH' : ((e : ℝ) - 4 * ε * max (n : ℝ) e) / K ^ 2 ≤
            #(pairs H (A₀ ∪ A) (B₀ ∪ B)) := hpH
        have hfin : α * n ≤ ((1 / 2 - ε₀ - 6 * ε) * n - 1) / K ^ 2 - ε₀ * n := by
          have hαn : α * n * K ^ 2 = (1 / 4 - φ) * n := by rw [mul_right_comm, hαK]
          have hsm : (ε₀ + 6 * ε + K ^ 2 * ε₀) * n ≤ 1 / 8 * n :=
            mul_le_mul_of_nonneg_right hsmall hn0
          have hφn : 0 ≤ φ * n := mul_nonneg hφ0 hn0
          have hk : (α * n + ε₀ * n) * K ^ 2 ≤ (1 / 2 - ε₀ - 6 * ε) * n - 1 := by
            have e1 : (α * n + ε₀ * n) * K ^ 2 = α * n * K ^ 2 + K ^ 2 * ε₀ * n := by ring
            rw [e1, hαn]; linarith
          have := (le_div_iff₀ hK2).mpr hk
          linarith
        have hdiv : ((1 / 2 - ε₀ - 6 * ε) * n - 1) / K ^ 2 ≤
            ((e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (B₀ ∪ B) v - 2 * ε * n) / K ^ 2 :=
          div_le_div_of_nonneg_right hnum hK2.le
        have hsplit : ((e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (B₀ ∪ B) v -
            2 * ε * n) / K ^ 2 = ((e : ℝ) - 4 * ε * max (n : ℝ) e) / K ^ 2 -
            (neighboursIn G (B₀ ∪ B) v / K ^ 2 + 2 * ε * n / K ^ 2) := by ring
        have hGB'K : (neighboursIn G B v : ℝ) / K ^ 2 ≤ neighboursIn G (B₀ ∪ B) v / K ^ 2 :=
          div_le_div_of_nonneg_right h7 hK2.le
        linarith
      · have hvT : v ∈ B₀ ∪ B := mem_union_left _ hvB
        have hvS : v ∉ A₀ ∪ A := disjoint_right.mp hST hvT
        have h1 := card_pairs_avoid_right H hvT hvS
        have h1' : ((#((pairs H (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ)
            + neighboursIn H (A₀ ∪ A) v = #(pairs H (A₀ ∪ A) (B₀ ∪ B)) := by exact_mod_cast h1
        have h2 := card_pairs_avoid_right G hvT hvS
        have h2' : ((#((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v) : ℕ) : ℝ)
            + neighboursIn G (A₀ ∪ A) v = e := by exact_mod_cast h2
        have h3 := havoid v hv
        have h4 := (hsA v hv).2
        have h5 := hsplitA H v
        have h6 := hHA₀ v
        have h7 := hGAA' v
        have h8 : (neighboursIn G (A₀ ∪ A) v : ℝ) ≤ n / 2 := by
          have h' : (G.degree v : ℝ) ≤ 2 * neighboursIn G (B₀ ∪ B) v := by exact_mod_cast hB' v hvT
          have h'' : (G.degree v : ℝ) < n := by exact_mod_cast G.degree_lt_card_verts v
          have := hdegG' v
          linarith
        have hnum : (1 / 2 - ε₀ - 6 * ε) * n - 1 ≤
            (e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (A₀ ∪ A) v - 2 * ε * n := by
          rcases le_total (e : ℝ) n with h | h
          · rw [max_eq_left h]; linarith
          · rw [max_eq_right h]
            have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * ε) (by linarith : (0 : ℝ) ≤ e - n)
            linarith
        have hpH' : ((e : ℝ) - 4 * ε * max (n : ℝ) e) / K ^ 2 ≤
            #(pairs H (A₀ ∪ A) (B₀ ∪ B)) := hpH
        have hfin : α * n ≤ ((1 / 2 - ε₀ - 6 * ε) * n - 1) / K ^ 2 - ε₀ * n := by
          have hαn : α * n * K ^ 2 = (1 / 4 - φ) * n := by rw [mul_right_comm, hαK]
          have hsm : (ε₀ + 6 * ε + K ^ 2 * ε₀) * n ≤ 1 / 8 * n :=
            mul_le_mul_of_nonneg_right hsmall hn0
          have hφn : 0 ≤ φ * n := mul_nonneg hφ0 hn0
          have hk : (α * n + ε₀ * n) * K ^ 2 ≤ (1 / 2 - ε₀ - 6 * ε) * n - 1 := by
            have e1 : (α * n + ε₀ * n) * K ^ 2 = α * n * K ^ 2 + K ^ 2 * ε₀ * n := by ring
            rw [e1, hαn]; linarith
          have := (le_div_iff₀ hK2).mpr hk
          linarith
        have hdiv : ((1 / 2 - ε₀ - 6 * ε) * n - 1) / K ^ 2 ≤
            ((e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (A₀ ∪ A) v - 2 * ε * n) / K ^ 2 :=
          div_le_div_of_nonneg_right hnum hK2.le
        have hsplit : ((e : ℝ) - 4 * ε * max (n : ℝ) e - neighboursIn G (A₀ ∪ A) v -
            2 * ε * n) / K ^ 2 = ((e : ℝ) - 4 * ε * max (n : ℝ) e) / K ^ 2 -
            (neighboursIn G (A₀ ∪ A) v / K ^ 2 + 2 * ε * n / K ^ 2) := by ring
        have hGA'K : (neighboursIn G A v : ℝ) / K ^ 2 ≤ neighboursIn G (A₀ ∪ A) v / K ^ 2 :=
          div_le_div_of_nonneg_right h7 hK2.le
        linarith
    -- (c)
    · intro v hv
      have h1 := (hsA v hv).1
      have h2 := (hsB v hv).1
      have h3 := hdegH v
      have h4 := hdeg v
      have h5 := hGA₀ v
      have h6 := hGB₀ v
      have h7 : (n : ℝ) ≤ 2 * G.degree v := by exact_mod_cast hδ v
      have hsum : (1 / 2 - ε₀ - 4 * ε) * n / K ^ 2 ≤
          ((neighboursIn G A v : ℝ) + neighboursIn G B v - 4 * ε * n) / K ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hK2.le
      have hsplit : ((neighboursIn G A v : ℝ) + neighboursIn G B v - 4 * ε * n) / K ^ 2 =
          (neighboursIn G A v / K ^ 2 - 2 * ε * n / K ^ 2) +
          (neighboursIn G B v / K ^ 2 - 2 * ε * n / K ^ 2) := by ring
      have hgoal : 2 * (α + ε₁) * n ≤ (1 / 2 - ε₀ - 4 * ε) * n / K ^ 2 := by
        have h2' : 2 * (α + ε₁) * n * K ^ 2 = 2 * (α * K ^ 2) * n + 2 * K ^ 2 * ε₁ * n := by
          ring
        have h1c : 0 ≤ (2 * φ - ε₀ - 4 * ε - 2 * K ^ 2 * ε₁) * n := mul_nonneg (by linarith) hn0
        rw [le_div_iff₀ hK2, h2', hαK]
        linarith
      linarith
    -- (d)
    · intro v hvA
      have hv : v ∈ A₀ ∪ B₀ := mem_union_left _ hvA
      have hvS : v ∈ A₀ ∪ A := mem_union_left _ hvA
      have h1 := (hsA v hv).1
      have h2 := (hsB v hv).2
      have h3 := hsplitB H v
      have h4 := hHB₀ v
      have h5 := hHAA' v
      have hown : (neighboursIn G B v : ℝ) ≤ neighboursIn G A v + #A₀ := by
        have h' : (G.degree v : ℝ) ≤ 2 * neighboursIn G (A₀ ∪ A) v := by exact_mod_cast hA' v hvS
        have := hdegG' v
        have := hsplitA G v
        have := hGBB' v
        have := hGA₀ v
        linarith
      have hε₁' : ((4 * ε + ε₀) / K ^ 2 + ε₀) * n ≤ ε₁ * n := mul_le_mul_of_nonneg_right hε₁ hn0
      have hdiv : (neighboursIn G B v : ℝ) / K ^ 2 ≤ (neighboursIn G A v + ε₀ * n) / K ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hK2.le
      have hexp : ((4 * ε + ε₀) / K ^ 2 + ε₀) * n =
          (4 * ε * n + ε₀ * n) / K ^ 2 + ε₀ * n := by ring
      have hsplit : ((neighboursIn G A v : ℝ) + ε₀ * n) / K ^ 2 =
          neighboursIn G A v / K ^ 2 + ε₀ * n / K ^ 2 := by ring
      have hsplit2 : (4 * ε * n + ε₀ * n) / K ^ 2 =
          2 * ε * n / K ^ 2 + 2 * ε * n / K ^ 2 + ε₀ * n / K ^ 2 := by ring
      linarith
    · intro v hvB
      have hv : v ∈ A₀ ∪ B₀ := mem_union_right _ hvB
      have hvT : v ∈ B₀ ∪ B := mem_union_left _ hvB
      have h1 := (hsB v hv).1
      have h2 := (hsA v hv).2
      have h3 := hsplitA H v
      have h4 := hHA₀ v
      have h5 := hHBB' v
      have hown : (neighboursIn G A v : ℝ) ≤ neighboursIn G B v + #B₀ := by
        have h' : (G.degree v : ℝ) ≤ 2 * neighboursIn G (B₀ ∪ B) v := by exact_mod_cast hB' v hvT
        have := hdegG' v
        have := hsplitB G v
        have := hGAA' v
        have := hGB₀ v
        linarith
      have hε₁' : ((4 * ε + ε₀) / K ^ 2 + ε₀) * n ≤ ε₁ * n := mul_le_mul_of_nonneg_right hε₁ hn0
      have hdiv : (neighboursIn G A v : ℝ) / K ^ 2 ≤ (neighboursIn G B v + ε₀ * n) / K ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hK2.le
      have hexp : ((4 * ε + ε₀) / K ^ 2 + ε₀) * n =
          (4 * ε * n + ε₀ * n) / K ^ 2 + ε₀ * n := by ring
      have hsplit : ((neighboursIn G B v : ℝ) + ε₀ * n) / K ^ 2 =
          neighboursIn G B v / K ^ 2 + ε₀ * n / K ^ 2 := by ring
      have hsplit2 : (4 * ε * n + ε₀ * n) / K ^ 2 =
          2 * ε * n / K ^ 2 + 2 * ε * n / K ^ 2 + ε₀ * n / K ^ 2 := by ring
      linarith
  choose J hJ1 hJ2 hJ3 using key
  have hle : ∀ i i', sliceGraph Gc σ i i' ≤ G := fun i i' =>
    (sliceGraph_le Gc σ i i').trans (coreGraph_le G A A₀ B B₀)
  have hedge : ∀ i i' s, ∀ x ∈ (J i i' s).edges, ∃ a b, (sliceGraph Gc σ i i').Adj a b ∧
      x = s(a, b) := by
    intro i i' s x hx
    obtain ⟨q, hq, hx⟩ := ExcSys.mem_edges.mp hx
    obtain ⟨a, b, hab, rfl, -, -⟩ := exists_of_mem_pathEdges (hJ2 i i' s q hq) hx
    exact ⟨a, b, hab, rfl⟩
  refine ⟨J, fun i i' s => ⟨(hJ1 i i' s).1, fun v hv => ?_, (hJ1 i i' s).2⟩, fun i i' s q hq =>
    (hJ2 i i' s q hq).mono fun a b h => hle i i' h, ?_⟩
  · obtain ⟨w, hw | hw⟩ := ExcSys.exists_adj_of_mem_verts (hJ2 i i' s) hv
    · exact hloc i i' v w hw
    · exact hloc i i' v w hw.symm
  · intro i i' s j j' t x hx hx'
    obtain ⟨a, b, hab, rfl⟩ := hedge i i' s x hx
    obtain ⟨c, d, hcd, hcd'⟩ := hedge j j' t _ hx'
    have hab' : (sliceGraph Gc σ j j').Adj a b := by
      rcases Sym2.eq_iff.mp hcd' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcd
      · exact hcd.symm
    obtain ⟨rfl, rfl⟩ := hdisj i i' j j' a b hab hab'
    exact ⟨rfl, rfl, hJ3 i i' s t _ hx hx'⟩

end Lemma253

end CKLOT
