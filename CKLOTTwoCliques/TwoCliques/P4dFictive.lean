/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dJsys

@[expose] public section

/-!
# Theorem 1.3.3, Step 4: few labels per vertex in the fictive pairs

For the rows of Corollary 2.9.5 (`exists_two_phase_rows`) we need, for every vertex `a`, a bound
`R` on the number of piece labels whose fictive pairs `J*` contain `a` (memoir: (ESch3)).

* `exists_edge_of_endpoint`: an endpoint of a path of an exceptional system lies on an edge of
  the system which is an edge of the graph followed by the path;
* `card_labels_endpoint_le`: for edge-disjoint systems, the number of systems with a path ending
  at `a` is at most the degree of `a`;
* `starA_endpoint`, `starB_endpoint`: the ends of the fictive pairs are path endpoints;
* `degree_crossGraph_le`: in the exceptional scheme `G* = G - G[A] - G[B] - G₀`, a vertex of `A`
  has degree `< ε₀ n + |A₀|`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem p4d_mem_pathEdges_last (y a : V) : ∀ l : List V, s(y, a) ∈ pathEdges (l ++ [y, a])
  | [] => by simp [pathEdges]
  | [x] => by simp [pathEdges]
  | x :: z :: l => by
    have := p4d_mem_pathEdges_last y a (z :: l)
    simp only [List.cons_append, pathEdges] at this ⊢
    exact List.mem_cons_of_mem _ this

omit [Fintype V] [DecidableEq V] in
/-- An endpoint of a path lies on an edge of the path, which is an `R`-edge. -/
theorem exists_edge_of_endpoint {R : V → V → Prop} (hR : ∀ u v, R u v → R v u) {p : JPath V}
    (hl : Link R p.src p.inner p.tgt) {a : V} (ha : p.src = a ∨ p.tgt = a) :
    ∃ y, R a y ∧ s(a, y) ∈ pathEdges p.toList := by
  unfold Link at hl
  unfold JPath.toList
  rcases ha with rfl | rfl
  · obtain ⟨y, rest, hy⟩ : ∃ y rest, p.inner ++ [p.tgt] = y :: rest := by
      cases h : p.inner with
      | nil => exact ⟨p.tgt, [], rfl⟩
      | cons y rest => exact ⟨y, rest ++ [p.tgt], rfl⟩
    rw [hy] at hl ⊢
    exact ⟨y, (List.isChain_cons_cons.mp hl).1, by simp [pathEdges]⟩
  · obtain ⟨l', y, hy⟩ : ∃ l' y, p.src :: p.inner = l' ++ [y] :=
      ⟨(p.src :: p.inner).dropLast, (p.src :: p.inner).getLast (List.cons_ne_nil _ _),
        (List.dropLast_append_getLast _).symm⟩
    have e1 : p.src :: (p.inner ++ [p.tgt]) = l' ++ [y, p.tgt] := by
      rw [← List.cons_append, hy]; simp
    rw [e1] at hl ⊢
    have hc := (List.isChain_append.mp hl).2.1
    refine ⟨y, hR _ _ (List.isChain_cons_cons.mp hc).1, ?_⟩
    rw [Sym2.eq_swap]
    exact p4d_mem_pathEdges_last y p.tgt l'

/-- **Few systems end at a vertex.** -/
theorem card_labels_endpoint_le {ι : Type*} [Fintype ι] (Jsys : ι → ExcSys V)
    (R : SimpleGraph V) [DecidableRel R.Adj]
    (hlink : ∀ c, ∀ p ∈ (Jsys c).paths, Link R.Adj p.src p.inner p.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c') (a : V) :
    #(univ.filter fun c => ∃ p ∈ (Jsys c).paths, p.src = a ∨ p.tgt = a) ≤ R.degree a := by
  classical
  have hchoice : ∀ c ∈ univ.filter (fun c => ∃ p ∈ (Jsys c).paths, p.src = a ∨ p.tgt = a),
      ∃ y, R.Adj a y ∧ s(a, y) ∈ (Jsys c).edges := by
    intro c hc
    obtain ⟨p, hp, ha⟩ := (mem_filter.mp hc).2
    obtain ⟨y, hy, he⟩ := exists_edge_of_endpoint (fun u v h => h.symm) (hlink c p hp) ha
    exact ⟨y, hy, ExcSys.mem_edges.mpr ⟨p, hp, he⟩⟩
  have : Nonempty V := ⟨a⟩
  choose! g hg using hchoice
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn g (fun c hc => ?_) (fun c hc c' hc' h => ?_)
  · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hg c hc).1
  · have h1 := (hg c hc).2
    have h2 := (hg c' hc').2
    rw [h] at h1
    exact hdisj c c' _ h1 h2

omit [Fintype V] [DecidableEq V] in
/-- The ends of the fictive pairs `J*_A` are path endpoints. -/
theorem starA_endpoint (J : ExcSys V) (i : Fin (J.ℓ + J.na)) :
    (∃ p ∈ J.paths, p.src = (J.starA i).1 ∨ p.tgt = (J.starA i).1) ∧
      ∃ p ∈ J.paths, p.src = (J.starA i).2 ∨ p.tgt = (J.starA i).2 := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [ExcSys.starA, Fin.append_left]
    exact ⟨⟨_, J.mem_paths_pa j, Or.inl rfl⟩, ⟨_, J.mem_paths_pb j, Or.inl rfl⟩⟩
  · simp only [ExcSys.starA, Fin.append_right]
    exact ⟨⟨_, J.mem_paths_aa k, Or.inl rfl⟩, ⟨_, J.mem_paths_aa k, Or.inr rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- The ends of the fictive pairs `J*_B` are path endpoints. -/
theorem starB_endpoint (J : ExcSys V) (i : Fin (J.ℓ + J.nb)) :
    (∃ p ∈ J.paths, p.src = (J.starB i).1 ∨ p.tgt = (J.starB i).1) ∧
      ∃ p ∈ J.paths, p.src = (J.starB i).2 ∨ p.tgt = (J.starB i).2 := by
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [ExcSys.starB, Fin.append_left]
    exact ⟨⟨_, J.mem_paths_pb j, Or.inr rfl⟩, ⟨_, J.mem_paths_pa _, Or.inr rfl⟩⟩
  · simp only [ExcSys.starB, Fin.append_right]
    exact ⟨⟨_, J.mem_paths_bb k, Or.inl rfl⟩, ⟨_, J.mem_paths_bb k, Or.inr rfl⟩⟩

/-- In `G* = G - G[A] - G[B] - G₀` with (ESch3), a vertex of `A` has degree `< ε₀ n + |A₀|`. -/
theorem degree_crossGraph_le {G G₀ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    {K m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V}
    (hS : IsExcScheme (crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)) K m ε₀ ε A₀ B₀
      Acl Bcl) {a : V} (ha : a ∈ clusterUnion Acl) :
    ((crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)).degree a : ℝ) <
      ε₀ * Fintype.card V + #A₀ := by
  set Gs := crossGraph (G \ G₀) (clusterUnion Acl) (clusterUnion Bcl)
  have hP := hS.partition
  have h1 := hS.fewA a ha
  have hsub : Gs.neighborFinset a ⊆
      (Gs.neighborFinset a).filter (fun y => y ∈ B₀ ∪ clusterUnion Bcl) ∪ A₀ := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    rw [mem_union, mem_filter, SimpleGraph.mem_neighborFinset]
    rcases hP.cover y with h | h | ⟨i, h | h⟩
    · exact Or.inr h
    · exact Or.inl ⟨hy, mem_union_left _ h⟩
    · exact absurd ⟨ha, mem_clusterUnion.mpr ⟨i, h⟩⟩ (fun h' => (hy.2 (Or.inl h')))
    · exact Or.inl ⟨hy, mem_union_right _ (mem_clusterUnion.mpr ⟨i, h⟩)⟩
  have h2 : Gs.degree a ≤ neighboursIn Gs (B₀ ∪ clusterUnion Bcl) a + #A₀ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (card_le_card hsub).trans (card_union_le _ _)
  have h3 : (Gs.degree a : ℝ) ≤ neighboursIn Gs (B₀ ∪ clusterUnion Bcl) a + #A₀ := by
    exact_mod_cast h2
  linarith

end CKLOT
