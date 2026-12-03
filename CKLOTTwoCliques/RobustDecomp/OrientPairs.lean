/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import OverfullWork.BalancedRobustOrientation
public import OverfullWork.KuhnOsthusPhysicalExceptionalInterval
public import OverfullWork.PurePairPreservation

@[expose] public section

/-!
# Balanced orientations of the bipartite graphs between two clusters

CKLOT (Prop. 2.10.1) orients the scheme randomly. We only need that every directed pair of
clusters is superregular, so we orient the bipartite graph `G[X, Y]` between two clusters with
the discrepancy orientation of PALOMAR-2026-11-22-000032 (`exists_balanced_orientation`), applied on
the vertex set `X ∪ Y` itself: per-vertex degrees into the other cluster are balanced up to
`ε·|X ∪ Y|`, and the arcs between any two subsets up to `ε·|X ∪ Y|²`.
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The bipartite graph of `G` between `X` and `Y`, on the subtype of `X ∪ Y`. -/
def pairGraphOrient (G : SimpleGraph V) (X Y : Finset V) : SimpleGraph ↥(X ∪ Y) where
  Adj a b := G.Adj a.val b.val ∧ ((a.val ∈ X ∧ b.val ∈ Y) ∨ (a.val ∈ Y ∧ b.val ∈ X))
  symm := ⟨fun _ _ h =>
    ⟨h.1.symm,h.2.elim (fun h' => Or.inr ⟨h'.2,h'.1⟩) (fun h' => Or.inl ⟨h'.2,h'.1⟩)⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a.val h.1⟩

/-- The embedding of `X ∪ Y` into the vertex type. -/
def pairEmb (X Y : Finset V) : ↥(X ∪ Y) ↪ V := Function.Embedding.subtype _

/-- The undirected incidences of the pair graph between a subset of `X` and a subset of `Y`
are those of `G`. -/
theorem pairGraph_incidences (G : SimpleGraph V) (X Y : Finset V)
    (S T : Finset ↥(X ∪ Y)) (hST : ∀ s ∈ S, ∀ t ∈ T,
      (s.val ∈ X ∧ t.val ∈ Y) ∨ (s.val ∈ Y ∧ t.val ∈ X)) :
    EdgeSigningWeights.incidences (pairGraphOrient G X Y) S T =
      EdgeSigningWeights.incidences G (S.map (pairEmb X Y)) (T.map (pairEmb X Y)) := by
  unfold EdgeSigningWeights.incidences
  rw [sum_map]
  apply sum_congr rfl
  intro t ht
  unfold neighboursIn
  rw [←card_map (pairEmb X Y)]
  congr 1
  ext v
  simp only [mem_map,mem_filter,SimpleGraph.mem_neighborFinset,pairEmb,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨s,⟨hadj,hs⟩,rfl⟩
    exact ⟨(G.mem_neighborFinset _ _).mpr hadj.1,s,hs,rfl⟩
  · rintro ⟨hadj,s,hs,rfl⟩
    refine ⟨s,⟨⟨(G.mem_neighborFinset _ _).mp hadj,?_⟩,hs⟩,rfl⟩
    rcases hST s hs t ht with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩

universe u

open OverfullWork.DirectedRobustExpansion in
/-- One balanced orientation of the pair graph between two disjoint sets. -/
theorem exists_pair_orientation (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V),
      N ≤ #(X ∪ Y) →
      ∃ D : Digraph ↥(X ∪ Y), IsOrientationOf D (pairGraphOrient G X Y) ∧
        (∀ v, |2*(inDegree D v:ℝ)-((pairGraphOrient G X Y).degree v:ℝ)| < ε*(#(X ∪ Y):ℝ)) ∧
        (∀ v, |2*(outDegree D v:ℝ)-((pairGraphOrient G X Y).degree v:ℝ)| < ε*(#(X ∪ Y):ℝ)) ∧
        ∀ S T : Finset ↥(X ∪ Y),
          |2*(incidences D S T:ℝ)-(EdgeSigningWeights.incidences (pairGraphOrient G X Y) S T:ℝ)| <
            ε*(#(X ∪ Y):ℝ)^2 := by
  obtain ⟨N,hN⟩ := BalancedRobustOrientation.exists_balanced_orientation.{u} ε hε
  refine ⟨N,?_⟩
  intro V _ _ G X Y hXY
  have hc : Fintype.card ↥(X ∪ Y) = #(X ∪ Y) := Fintype.card_coe _
  obtain ⟨D,hD,hIn,hOut,hCut⟩ := hN (pairGraphOrient G X Y) (by rw [hc]; exact hXY)
  rw [hc] at hIn hOut hCut
  exact ⟨D,hD,hIn,hOut,hCut⟩

open OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs

/-- A subset of `X ∪ Y`, seen in the subtype. -/
def pairPre (X Y S : Finset V) : Finset ↥(X ∪ Y) := S.subtype (· ∈ X ∪ Y)

theorem pairPre_map {X Y S : Finset V} (hS : S ⊆ X ∪ Y) :
    (pairPre X Y S).map (pairEmb X Y) = S := by
  unfold pairPre pairEmb
  rw [Finset.subtype_map]
  exact filter_true_of_mem (fun x hx => hS hx)

theorem mem_pairPre {X Y S : Finset V} (s : ↥(X ∪ Y)) : s ∈ pairPre X Y S ↔ s.val ∈ S := by
  unfold pairPre
  exact mem_subtype

/-- The lifted arcs of an orientation of the pair graph join `X` and `Y` and are edges of `G`. -/
theorem lift_pair_arc {G : SimpleGraph V} {X Y : Finset V} {D : Digraph ↥(X ∪ Y)}
    (hD : IsOrientationOf D (pairGraphOrient G X Y)) {u v : V}
    (h : (liftDirectedPair (pairEmb X Y) (pairEmb X Y) D).Adj u v) :
    G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)) := by
  obtain ⟨s,t,rfl,rfl,hst⟩ := h
  exact hD.1 s t hst

theorem pairPre_singleton {X Y : Finset V} (s : ↥(X ∪ Y)) :
    pairPre X Y {s.val} = {s} := by
  ext t
  rw [mem_pairPre,mem_singleton,mem_singleton]
  exact ⟨fun h => Subtype.ext h,fun h => h ▸ rfl⟩

/-- In the pair graph, the vertices of `X` only see vertices of `Y` and vice versa. -/
theorem pairGraph_adj_other {G : SimpleGraph V} {X Y : Finset V} (hXY : Disjoint X Y)
    {s t : ↥(X ∪ Y)} (h : (pairGraphOrient G X Y).Adj s t) :
    (s.val ∈ X → t.val ∈ Y) ∧ (s.val ∈ Y → t.val ∈ X) := by
  rcases h.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ⟨fun _ => h2,fun hs => (disjoint_left.mp hXY h1 hs).elim⟩
  · exact ⟨fun hs => (disjoint_left.mp hXY hs h1).elim,fun _ => h2⟩

/-- In-degrees of an orientation of the pair graph only count the other side. -/
theorem pair_inDegree_eq {G : SimpleGraph V} {X Y O : Finset V} (hXY : Disjoint X Y)
    {D : Digraph ↥(X ∪ Y)} (hD : IsOrientationOf D (pairGraphOrient G X Y)) (s : ↥(X ∪ Y))
    (hO : (s.val ∈ X ∧ O = Y) ∨ (s.val ∈ Y ∧ O = X)) :
    inDegree D s = incidences D (pairPre X Y O) {s} := by
  rw [←incidences_degree]
  simp only [incidences,sum_singleton,inNeighbours]
  congr 1
  ext t
  simp only [mem_filter,mem_univ,true_and,mem_pairPre]
  constructor
  · intro h
    refine ⟨?_,h⟩
    have h' := pairGraph_adj_other hXY (hD.1 t s h)
    rcases hO with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
    · rcases mem_union.mp t.prop with ht | ht
      · exact ((disjoint_left.mp hXY) hs (h'.1 ht)).elim
      · exact ht
    · rcases mem_union.mp t.prop with ht | ht
      · exact ht
      · exact ((disjoint_left.mp hXY) (h'.2 ht) hs).elim
  · exact fun h => h.2

/-- Out-degrees of an orientation of the pair graph only count the other side. -/
theorem pair_outDegree_eq {G : SimpleGraph V} {X Y O : Finset V} (hXY : Disjoint X Y)
    {D : Digraph ↥(X ∪ Y)} (hD : IsOrientationOf D (pairGraphOrient G X Y)) (s : ↥(X ∪ Y))
    (hO : (s.val ∈ X ∧ O = Y) ∨ (s.val ∈ Y ∧ O = X)) :
    outDegree D s = incidences D {s} (pairPre X Y O) := by
  simp only [outDegree,incidences,inNeighbours]
  rw [card_eq_sum_ones,sum_filter]
  have hsplit : ∑ a : ↥(X ∪ Y), (if D.Adj s a then 1 else 0) =
      ∑ a ∈ pairPre X Y O, (if D.Adj s a then 1 else 0) := by
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    rw [if_neg]
    intro h
    apply ht
    rw [mem_pairPre]
    have h' := pairGraph_adj_other hXY (hD.1 s t h)
    rcases hO with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
    · exact h'.1 hs
    · exact h'.2 hs
  rw [hsplit]
  apply sum_congr rfl
  intro t _
  rw [filter_singleton]
  split_ifs <;> simp

/-- Degrees in the pair graph only count the other side. -/
theorem pair_degree_eq {G : SimpleGraph V} {X Y O : Finset V} (hXY : Disjoint X Y)
    (s : ↥(X ∪ Y)) (hO : (s.val ∈ X ∧ O = Y) ∨ (s.val ∈ Y ∧ O = X)) :
    (pairGraphOrient G X Y).degree s = EdgeSigningWeights.incidences (pairGraphOrient G X Y) (pairPre X Y O) {s} := by
  rw [←EdgeSigningWeights.incidences_degree]
  unfold EdgeSigningWeights.incidences
  simp only [sum_singleton]
  unfold neighboursIn
  congr 1
  ext t
  simp only [mem_filter,SimpleGraph.mem_neighborFinset,mem_univ,and_true,mem_pairPre]
  constructor
  · intro h
    refine ⟨h,?_⟩
    have h' := pairGraph_adj_other hXY h
    rcases hO with ⟨hs,rfl⟩ | ⟨hs,rfl⟩
    · exact h'.1 hs
    · exact h'.2 hs
  · exact fun h => h.1


/-- Arc-disjoint union of balanced orientations of all the pair graphs `G[C i, C j]`, `i < j`:
every edge between two different clusters is oriented, and the orientation is balanced on every
pair of subsets of two different clusters (error `ε·|C i ∪ C j|²`) and at every vertex towards
every other cluster (error `ε·|C i ∪ C j|`). -/
theorem exists_cluster_pair_orientation (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {K : ℕ}
      (C : Fin K → Finset V),
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) → (∀ i j, i ≠ j → N ≤ #(C i ∪ C j)) →
      ∃ D : Digraph V,
        (∀ u v, D.Adj u v → G.Adj u v ∧ ∃ i j, i ≠ j ∧ u ∈ C i ∧ v ∈ C j) ∧
        (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧
        (∀ i j, i ≠ j → ∀ u ∈ C i, ∀ v ∈ C j, G.Adj u v → D.Adj u v ∨ D.Adj v u) ∧
        (∀ i j, i ≠ j → ∀ v ∈ C j,
          |2*(incidences D (C i) {v}:ℝ)-(EdgeSigningWeights.incidences G (C i) {v}:ℝ)| <
            ε*(#(C i ∪ C j):ℝ)) ∧
        (∀ i j, i ≠ j → ∀ v ∈ C i,
          |2*(incidences D {v} (C j):ℝ)-(EdgeSigningWeights.incidences G (C j) {v}:ℝ)| <
            ε*(#(C i ∪ C j):ℝ)) ∧
        ∀ i j, i ≠ j → ∀ S ⊆ C i, ∀ T ⊆ C j,
          |2*(incidences D S T:ℝ)-(EdgeSigningWeights.incidences G S T:ℝ)| <
            ε*(#(C i ∪ C j):ℝ)^2 := by
  obtain ⟨N,hN⟩ := exists_pair_orientation.{u} ε hε
  refine ⟨N,?_⟩
  intro V _ _ G K C hDis hSize
  have hPick (i j : Fin K) : ∃ D : Digraph ↥(C i ∪ C j), i < j →
      IsOrientationOf D (pairGraphOrient G (C i) (C j)) ∧
        (∀ v, |2*(inDegree D v:ℝ)-((pairGraphOrient G (C i) (C j)).degree v:ℝ)| < ε*(#(C i ∪ C j):ℝ)) ∧
        (∀ v, |2*(outDegree D v:ℝ)-((pairGraphOrient G (C i) (C j)).degree v:ℝ)| < ε*(#(C i ∪ C j):ℝ)) ∧
        ∀ S T : Finset ↥(C i ∪ C j),
          |2*(incidences D S T:ℝ)-(EdgeSigningWeights.incidences (pairGraphOrient G (C i) (C j)) S T:ℝ)| <
            ε*(#(C i ∪ C j):ℝ)^2 := by
    by_cases h : i < j
    · obtain ⟨D,hD,hIn,hOut,hCut⟩ := hN G (C i) (C j) (hSize i j h.ne)
      exact ⟨D,fun _ => ⟨hD,hIn,hOut,hCut⟩⟩
    · exact ⟨⊥,fun h' => (h h').elim⟩
  choose Dp hDp using hPick
  let L (i j : Fin K) := liftDirectedPair (pairEmb (C i) (C j)) (pairEmb (C i) (C j)) (Dp i j)
  let D : Digraph V := ⟨fun u v => ∃ i j, i < j ∧ (L i j).Adj u v⟩
  have hArc {u v : V} (h : D.Adj u v) : ∃ i j, i < j ∧ (L i j).Adj u v ∧ G.Adj u v ∧
      ((u ∈ C i ∧ v ∈ C j) ∨ (u ∈ C j ∧ v ∈ C i)) := by
    obtain ⟨i,j,hij,h⟩ := h
    exact ⟨i,j,hij,h,lift_pair_arc (hDp i j hij).1 h⟩
  have hClu {a b : Fin K} {x : V} (ha : x ∈ C a) (hb : x ∈ C b) : a = b := by
    by_contra hne
    exact disjoint_left.mp (hDis a b hne) ha hb
  -- the arcs of `D` between `C i` and `C j` (`i < j`) are those of the pair `(i, j)`
  have hAgree (i j : Fin K) (hij : i < j) (u v : V)
      (huv : (u ∈ C i ∧ v ∈ C j) ∨ (u ∈ C j ∧ v ∈ C i)) :
      D.Adj u v ↔ (L i j).Adj u v := by
    constructor
    · intro h
      obtain ⟨i',j',hij',hL,-,huv'⟩ := hArc h
      have he : i' = i ∧ j' = j := by
        rcases huv with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;> rcases huv' with ⟨hu',hv'⟩ | ⟨hu',hv'⟩
        · exact ⟨hClu hu' hu,hClu hv' hv⟩
        · obtain rfl := hClu hu' hu
          obtain rfl := hClu hv' hv
          exact (lt_asymm hij hij').elim
        · obtain rfl := hClu hu' hu
          obtain rfl := hClu hv' hv
          exact (lt_asymm hij hij').elim
        · exact ⟨hClu hv' hv,hClu hu' hu⟩
      obtain ⟨rfl,rfl⟩ := he
      exact hL
    · intro h
      exact ⟨i,j,hij,h⟩
  have hSwap {u v : V} {i j : Fin K} (h : (u ∈ C i ∧ v ∈ C j) ∨ (u ∈ C j ∧ v ∈ C i)) :
      (v ∈ C i ∧ u ∈ C j) ∨ (v ∈ C j ∧ u ∈ C i) :=
    h.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  have hTrans (i j : Fin K) (hij : i < j) (S T : Finset V)
      (hST : (S ⊆ C i ∧ T ⊆ C j) ∨ (S ⊆ C j ∧ T ⊆ C i)) :
      S ⊆ C i ∪ C j ∧ T ⊆ C i ∪ C j ∧
      incidences D S T = incidences (Dp i j) (pairPre (C i) (C j) S) (pairPre (C i) (C j) T) ∧
      EdgeSigningWeights.incidences (pairGraphOrient G (C i) (C j)) (pairPre (C i) (C j) S)
        (pairPre (C i) (C j) T) = EdgeSigningWeights.incidences G S T := by
    have hSW : S ⊆ C i ∪ C j := by
      rcases hST with ⟨h,-⟩ | ⟨h,-⟩
      · exact h.trans subset_union_left
      · exact h.trans subset_union_right
    have hTW : T ⊆ C i ∪ C j := by
      rcases hST with ⟨-,h⟩ | ⟨-,h⟩
      · exact h.trans subset_union_right
      · exact h.trans subset_union_left
    refine ⟨hSW,hTW,?_,?_⟩
    · rw [incidences_congr_on D (L i j) S T (fun u hu v hv => hAgree i j hij u v (by
        rcases hST with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl ⟨h1 hu,h2 hv⟩
        · exact Or.inr ⟨h1 hu,h2 hv⟩))]
      calc incidences (L i j) S T
          = incidences (L i j) ((pairPre (C i) (C j) S).map (pairEmb (C i) (C j)))
              ((pairPre (C i) (C j) T).map (pairEmb (C i) (C j))) := by
            rw [pairPre_map hSW,pairPre_map hTW]
        _ = incidences (pullDirectedPair (pairEmb (C i) (C j)) (pairEmb (C i) (C j)) (L i j))
              (pairPre (C i) (C j) S) (pairPre (C i) (C j) T) :=
            (incidences_pull_pair _ _ _ _ _).symm
        _ = incidences (Dp i j) (pairPre (C i) (C j) S) (pairPre (C i) (C j) T) := by
            congr 1
            ext s t
            exact liftDirectedPair_adj _ _ _ s t
    · rw [pairGraph_incidences G (C i) (C j) _ _ (fun s hs t ht => by
        rw [mem_pairPre] at hs ht
        rcases hST with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl ⟨h1 hs,h2 ht⟩
        · exact Or.inr ⟨h1 hs,h2 ht⟩),pairPre_map hSW,pairPre_map hTW]
  have hCutPair (i j : Fin K) (hij : i < j) (S T : Finset V)
      (hST : (S ⊆ C i ∧ T ⊆ C j) ∨ (S ⊆ C j ∧ T ⊆ C i)) :
      |2*(incidences D S T:ℝ)-(EdgeSigningWeights.incidences G S T:ℝ)| <
        ε*(#(C i ∪ C j):ℝ)^2 := by
    obtain ⟨-,-,hInc,hU⟩ := hTrans i j hij S T hST
    have h := (hDp i j hij).2.2.2 (pairPre (C i) (C j) S) (pairPre (C i) (C j) T)
    rw [hU] at h
    rw [hInc]
    exact h
  have hRows (i j : Fin K) (hij : i < j) (v : V) (O : Finset V)
      (hO : (v ∈ C i ∧ O = C j) ∨ (v ∈ C j ∧ O = C i)) :
      |2*(incidences D O {v}:ℝ)-(EdgeSigningWeights.incidences G O {v}:ℝ)| <
        ε*(#(C i ∪ C j):ℝ) ∧
      |2*(incidences D {v} O:ℝ)-(EdgeSigningWeights.incidences G O {v}:ℝ)| <
        ε*(#(C i ∪ C j):ℝ) := by
    have hv : v ∈ C i ∪ C j := by
      rcases hO with ⟨h,-⟩ | ⟨h,-⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    let s : ↥(C i ∪ C j) := ⟨v,hv⟩
    have hDij := hDis i j hij.ne
    have hO' : (s.val ∈ C i ∧ O = C j) ∨ (s.val ∈ C j ∧ O = C i) := hO
    have h1 : (O ⊆ C i ∧ {v} ⊆ C j) ∨ (O ⊆ C j ∧ {v} ⊆ C i) := by
      rcases hO with ⟨h,rfl⟩ | ⟨h,rfl⟩
      · exact Or.inr ⟨le_rfl,singleton_subset_iff.mpr h⟩
      · exact Or.inl ⟨le_rfl,singleton_subset_iff.mpr h⟩
    have h2 : ({v} ⊆ C i ∧ O ⊆ C j) ∨ ({v} ⊆ C j ∧ O ⊆ C i) := by
      rcases hO with ⟨h,rfl⟩ | ⟨h,rfl⟩
      · exact Or.inl ⟨singleton_subset_iff.mpr h,le_rfl⟩
      · exact Or.inr ⟨singleton_subset_iff.mpr h,le_rfl⟩
    obtain ⟨-,-,hInc1,hU1⟩ := hTrans i j hij O {v} h1
    obtain ⟨-,-,hInc2,-⟩ := hTrans i j hij {v} O h2
    have hsv : pairPre (C i) (C j) {v} = {s} := pairPre_singleton s
    rw [hsv] at hInc1 hU1 hInc2
    have hdeg := pair_degree_eq (G := G) hDij s hO'
    rw [hU1] at hdeg
    constructor
    · have h := (hDp i j hij).2.1 s
      rw [pair_inDegree_eq hDij (hDp i j hij).1 s hO',hdeg] at h
      rw [hInc1]
      exact h
    · have h := (hDp i j hij).2.2.1 s
      rw [pair_outDegree_eq hDij (hDp i j hij).1 s hO',hdeg] at h
      rw [hInc2]
      exact h
  refine ⟨D,?_,?_,?_,?_,?_,?_⟩
  · intro u v h
    obtain ⟨i,j,hij,-,hG,huv⟩ := hArc h
    rcases huv with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · exact ⟨hG,i,j,hij.ne,hu,hv⟩
    · exact ⟨hG,j,i,hij.ne',hu,hv⟩
  · rintro u v ⟨h1,h2⟩
    obtain ⟨i,j,hij,hL,-,huv⟩ := hArc h1
    have h2' := (hAgree i j hij v u (hSwap huv)).mp h2
    obtain ⟨s,t,rfl,rfl,hst⟩ := hL
    have hts := (liftDirectedPair_adj _ _ (Dp i j) t s).mp h2'
    exact (hDp i j hij).1.2.2 s t ⟨hst,hts⟩
  · intro a b hab u hu v hv hG
    rcases lt_or_gt_of_ne hab with h | h
    · let s : ↥(C a ∪ C b) := ⟨u,mem_union_left _ hu⟩
      let t : ↥(C a ∪ C b) := ⟨v,mem_union_right _ hv⟩
      have hP : (pairGraphOrient G (C a) (C b)).Adj s t := ⟨hG,Or.inl ⟨hu,hv⟩⟩
      rcases (hDp a b h).1.2.1 s t hP with h' | h'
      · exact Or.inl ⟨a,b,h,s,t,rfl,rfl,h'⟩
      · exact Or.inr ⟨a,b,h,t,s,rfl,rfl,h'⟩
    · let s : ↥(C b ∪ C a) := ⟨u,mem_union_right _ hu⟩
      let t : ↥(C b ∪ C a) := ⟨v,mem_union_left _ hv⟩
      have hP : (pairGraphOrient G (C b) (C a)).Adj s t := ⟨hG,Or.inr ⟨hu,hv⟩⟩
      rcases (hDp b a h).1.2.1 s t hP with h' | h'
      · exact Or.inl ⟨b,a,h,s,t,rfl,rfl,h'⟩
      · exact Or.inr ⟨b,a,h,t,s,rfl,rfl,h'⟩
  · intro a b hab v hv
    rcases lt_or_gt_of_ne hab with h | h
    · exact (hRows a b h v (C a) (Or.inr ⟨hv,rfl⟩)).1
    · have := (hRows b a h v (C a) (Or.inl ⟨hv,rfl⟩)).1
      rwa [union_comm] at this
  · intro a b hab v hv
    rcases lt_or_gt_of_ne hab with h | h
    · exact (hRows a b h v (C b) (Or.inl ⟨hv,rfl⟩)).2
    · have := (hRows b a h v (C b) (Or.inr ⟨hv,rfl⟩)).2
      rwa [union_comm] at this
  · intro a b hab S hS T hT
    rcases lt_or_gt_of_ne hab with h | h
    · exact hCutPair a b h S T (Or.inl ⟨hS,hT⟩)
    · have := hCutPair b a h S T (Or.inr ⟨hS,hT⟩)
      rwa [union_comm] at this

end CKLOT
