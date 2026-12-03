/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Candidate
public import OverfullWork.PaletteAlignment
public import OverfullWork.SimpleColouringBridge

/-!
# Many edge-disjoint Hamilton exceptional systems (CKLOT, Lemma 2.5.1)

* `pathEdges`, `JPath.edges`, `ExcSys.edges`: the (real) edges of paths and exceptional systems,
  as lists of unordered pairs; `mem_pathEdges_extList`: the edges of an extended path are the old
  ones plus the edges to the new endpoints.
* `bipGraph G S T` (`G[S, T]`) and `IsTwoMatchings`: `N` edge-disjoint matchings of size two in
  `G[S, T]`, each edge oriented from `S` to `T`.
* `exists_twoMatchings_of_degree_le`: if `Δ(G[S, T]) ≤ d`, `N ≤ d + 1` and
  `e(S, T) ≥ 2(d + 1)`, then `G[S, T]` has `N` edge-disjoint matchings of size two (Vizing's
  theorem and equitable edge colourings, via Proposition 1.4.5 of the memoir, both from
  PALOMAR-2026-11-22-000032).
* `exists_twoMatchings_of_vertex`: the same if some vertex has at least `N + 2` neighbours across
  and there are `N` edges across avoiding it.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

section PathEdges

variable {α : Type*}

/-- The edges of a vertex list: its consecutive pairs. -/
def pathEdges : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: l => s(a, b) :: pathEdges (b :: l)

theorem mem_pathEdges_append : ∀ {l₁ l₂ : List α} {e : Sym2 α}, e ∈ pathEdges (l₁ ++ l₂) →
    e ∈ pathEdges l₁ ∨ e ∈ pathEdges l₂ ∨ ∃ a ∈ l₁.getLast?, ∃ b ∈ l₂.head?, e = s(a, b)
  | [], _, _, h => Or.inr (Or.inl h)
  | [_], [], _, h => by simp [pathEdges] at h
  | [a], b :: l, e, h => by
    simp only [List.singleton_append, pathEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inr (Or.inr ⟨a, rfl, b, rfl, rfl⟩)
    · exact Or.inr (Or.inl h)
  | a :: b :: l, l₂, e, h => by
    simp only [List.cons_append, pathEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl (by simp [pathEdges])
    · rcases mem_pathEdges_append (l₁ := b :: l) (l₂ := l₂) (by simpa using h) with
        h | h | ⟨x, hx, y, hy, rfl⟩
      · exact Or.inl (by simp [pathEdges, h])
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨x, ?_, y, hy, rfl⟩)
        simpa [List.getLast?_cons_cons] using hx

theorem exists_of_mem_pathEdges {R : α → α → Prop} : ∀ {l : List α}, l.IsChain R →
    ∀ {e : Sym2 α}, e ∈ pathEdges l → ∃ a b, R a b ∧ e = s(a, b) ∧ a ∈ l ∧ b ∈ l
  | [], _, _, h => by simp [pathEdges] at h
  | [_], _, _, h => by simp [pathEdges] at h
  | a :: b :: l, hc, e, h => by
    simp only [pathEdges, List.mem_cons] at h
    rw [List.isChain_cons_cons] at hc
    rcases h with rfl | h
    · exact ⟨a, b, hc.1, rfl, by simp, by simp⟩
    · obtain ⟨x, y, hxy, rfl, hx, hy⟩ := exists_of_mem_pathEdges hc.2 h
      exact ⟨x, y, hxy, rfl, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

theorem mem_of_mem_pathEdges : ∀ {l : List α} {e : Sym2 α}, e ∈ pathEdges l → ∀ x ∈ e, x ∈ l
  | [], _, h => by simp [pathEdges] at h
  | [_], _, h => by simp [pathEdges] at h
  | a :: b :: l, e, h => by
    simp only [pathEdges, List.mem_cons] at h
    intro x hx
    rcases h with rfl | h
    · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_mem_pathEdges h x hx)

/-- The edges of an extended path: the old edges and the edges to the new endpoints. -/
theorem mem_pathEdges_extList [DecidableEq α] {V₀ : Finset α} {g : α → Bool → α} {u : α}
    {m : List α} (hs : m = [] → u ∈ V₀) {e : Sym2 α}
    (he : e ∈ pathEdges (extList V₀ g (u :: m))) :
    e ∈ pathEdges (u :: m) ∨ (u ∈ V₀ ∧ e = s(g u false, u)) ∨
      ((u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ ∧
        e = s((u :: m).getLast (List.cons_ne_nil _ _),
          g ((u :: m).getLast (List.cons_ne_nil _ _)) true)) := by
  simp only [extList] at he
  rw [extPath_toList hs] at he
  rcases mem_pathEdges_append he with h | h | ⟨a, ha, b, hb, rfl⟩
  · rcases mem_pathEdges_append h with h | h | ⟨a, ha, b, hb, rfl⟩
    · unfold endPre at h; split_ifs at h <;> simp [pathEdges] at h
    · exact Or.inl h
    · unfold endPre at ha
      split_ifs at ha with hu
      · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst ha; subst hb
        exact Or.inr (Or.inl ⟨hu, rfl⟩)
      · simp at ha
  · unfold endPost at h; split_ifs at h <;> simp [pathEdges] at h
  · unfold endPost at hb
    split_ifs at hb with hz
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
      subst hb
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ha
      simp only [Option.mem_def, Option.some.injEq] at ha
      subst ha
      exact Or.inr (Or.inr ⟨hz, rfl⟩)
    · simp at hb

/-- The edges of a path of an exceptional system. -/
def JPath.edges (p : JPath α) : List (Sym2 α) := pathEdges p.toList

/-- The edges of an exceptional system. -/
def ExcSys.edges (J : ExcSys α) : List (Sym2 α) := (J.paths.map JPath.edges).flatten

theorem ExcSys.mem_edges {J : ExcSys α} {e : Sym2 α} :
    e ∈ J.edges ↔ ∃ q ∈ J.paths, e ∈ pathEdges q.toList := by
  simp [ExcSys.edges, JPath.edges]

end PathEdges

/-! ### Systems of distinct representatives for large sets -/

theorem exists_injective_of_le_card {ι β : Type*} [Fintype ι] [DecidableEq β]
    (t : ι → Finset β) (h : ∀ i, Fintype.card ι ≤ #(t i)) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exact (Finset.card_le_univ s).trans
        ((h x).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem t hx)))

/-! ### Matchings of size two -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G[S, T]`: the edges of `G` between `S` and `T`. -/
def bipGraph (G : SimpleGraph V) (S T : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))
  symm := ⟨fun _u _v h => ⟨h.1.symm, h.2.symm.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _u h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    DecidableRel (bipGraph G S T).Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S))) Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem bipGraph_adj {G : SimpleGraph V} {S T : Finset V} {u v : V} :
    (bipGraph G S T).Adj u v ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) := Iff.rfl

/-- `N` edge-disjoint matchings of size two in `G[S, T]`: `M s false` and `M s true` are the two
edges of the `s`-th matching, oriented from `S` to `T`. -/
structure IsTwoMatchings (G : SimpleGraph V) (S T : Finset V) {N : ℕ}
    (M : Fin N → Bool → V × V) : Prop where
  mem : ∀ s b, (M s b).1 ∈ S ∧ (M s b).2 ∈ T ∧ G.Adj (M s b).1 (M s b).2
  ne₁ : ∀ s, (M s false).1 ≠ (M s true).1
  ne₂ : ∀ s, (M s false).2 ≠ (M s true).2
  inj : ∀ s b t c, M s b = M t c → s = t ∧ b = c

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_edgeFinset_bipGraph {S T : Finset V} (hST : Disjoint S T) :
    #(bipGraph G S T).edgeFinset = #(pairs G S T) := by
  have himg : (bipGraph G S T).edgeFinset = (pairs G S T).image (fun p => s(p.1, p.2)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bipGraph_adj, mem_image,
        pairs, mem_filter, mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨hxy, (⟨hx, hy⟩ | ⟨hx, hy⟩)⟩
        · exact ⟨x, y, ⟨hx, hy, hxy⟩, rfl⟩
        · exact ⟨y, x, ⟨hy, hx, hxy.symm⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, ⟨ha, hb, hab⟩, he⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab, Or.inl ⟨ha, hb⟩⟩
        · exact ⟨hab.symm, Or.inr ⟨hb, ha⟩⟩
  rw [himg, card_image_of_injOn]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [pairs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hab hcd
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hcd.2.1 (disjoint_left.mp hST hab.1)

theorem degree_bipGraph_le {S T : Finset V} (hST : Disjoint S T) {d : ℕ}
    (hS : ∀ v ∈ S, neighboursIn G T v ≤ d) (hT : ∀ v ∈ T, neighboursIn G S v ≤ d) (v : V) :
    (bipGraph G S T).degree v ≤ d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hvS : v ∈ S
  · refine le_trans (card_le_card fun w hw => ?_) (hS v hvS)
    simp only [SimpleGraph.mem_neighborFinset, bipGraph_adj] at hw
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    rcases hw.2 with ⟨_, hw'⟩ | ⟨hvT, _⟩
    · exact ⟨hw.1, hw'⟩
    · exact absurd hvT (disjoint_left.mp hST hvS)
  · by_cases hvT : v ∈ T
    · refine le_trans (card_le_card fun w hw => ?_) (hT v hvT)
      simp only [SimpleGraph.mem_neighborFinset, bipGraph_adj] at hw
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      rcases hw.2 with ⟨hv, _⟩ | ⟨_, hw'⟩
      · exact absurd hv hvS
      · exact ⟨hw.1, hw'⟩
    · have : (bipGraph G S T).neighborFinset v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, bipGraph_adj, Finset.notMem_empty, iff_false]
        rintro ⟨_, (⟨h, _⟩ | ⟨h, _⟩)⟩
        · exact hvS h
        · exact hvT h
      rw [this]
      simp


/-- **Matchings of size two from an equitable edge colouring.** If `Δ(G[S, T]) ≤ d`, `N ≤ d + 1`
and `e(S, T) ≥ 2(d + 1)`, then `G[S, T]` contains `N` edge-disjoint matchings of size two: colour
the edges of `G[S, T]` equitably with `d + 1` colours (Vizing and McDiarmid–de Werra,
Proposition 1.4.5 of the memoir); every colour class then has at least two edges. -/
theorem exists_twoMatchings_of_degree_le {S T : Finset V} (hST : Disjoint S T) {d N : ℕ}
    (hS : ∀ v ∈ S, neighboursIn G T v ≤ d) (hT : ∀ v ∈ T, neighboursIn G S v ≤ d)
    (hN : N ≤ d + 1) (he : 2 * (d + 1) ≤ #(pairs G S T)) :
    ∃ M : Fin N → Bool → V × V, IsTwoMatchings G S T M := by
  obtain ⟨C⟩ := SimpleGraph.MultiGraph.ofSimpleGraph_vizing (bipGraph G S T) d
    (degree_bipGraph_le G hST hS hT)
  obtain ⟨C', hC'⟩ := C.exists_equitable
  have hsum := C'.sum_colourMass
  rw [SimpleGraph.MultiGraph.edgeCount_ofSimpleGraph, card_edgeFinset_bipGraph G hST] at hsum
  have hmass : ∀ i, 2 ≤ C'.colourMass i := by
    intro i
    by_contra hlt
    push Not at hlt
    have h1 : ∀ j, C'.colourMass j ≤ 2 := fun j => by have := hC' j i; omega
    have h2 := add_sum_erase (univ : Finset (Fin (d + 1))) C'.colourMass (mem_univ i)
    have h3 : ∑ j ∈ univ.erase i, C'.colourMass j ≤ ∑ _j ∈ univ.erase i, 2 :=
      sum_le_sum fun j _ => h1 j
    rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      smul_eq_mul] at h3
    omega
  have hmult : ∀ e, (SimpleGraph.MultiGraph.ofSimpleGraph (bipGraph G S T)).mult e =
      if e ∈ (bipGraph G S T).edgeSet then 1 else 0 := fun e => rfl
  have hcolle : ∀ e i, C'.col e i ≤ ∑ j, C'.col e j := fun e i =>
    single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
  have hcol1 : ∀ e i, C'.col e i ≤ 1 := by
    intro e i
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    split_ifs at h <;> omega
  have hedge : ∀ e i, C'.col e i = 1 → e ∈ (bipGraph G S T).edgeSet := by
    intro e i h1
    by_contra hn
    have h := C'.sum_col e
    have := hcolle e i
    rw [hmult] at h
    simp only [hn, ↓reduceIte] at h
    omega
  have huniq : ∀ e i j, C'.col e i = 1 → C'.col e j = 1 → i = j := by
    intro e i j hi hj
    by_contra hij
    have h := C'.sum_col e
    have h2 : C'.col e i + C'.col e j ≤ ∑ k, C'.col e k := by
      rw [← sum_pair hij]; exact sum_le_sum_of_subset (subset_univ _)
    rw [hmult] at h
    split_ifs at h <;> omega
  have hprop : ∀ e e' i x, C'.col e i = 1 → C'.col e' i = 1 → x ∈ e → x ∈ e' → e = e' := by
    intro e e' i x he he' hx hx'
    by_contra hne
    have h := C'.proper x i
    have h2 : C'.col e i + C'.col e' i ≤
        ∑ f ∈ univ.filter (fun f : Sym2 V => x ∈ f), C'.col f i := by
      rw [← sum_pair (f := fun f => C'.col f i) hne]
      exact sum_le_sum_of_subset fun f hf => by
        simp only [mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl <;> simp [hx, hx']
    omega
  have orient : ∀ e ∈ (bipGraph G S T).edgeSet,
      ∃ p : V × V, (p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2) ∧ e = s(p.1, p.2) := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, bipGraph_adj] at he
      rcases he.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨(x, y), ⟨hx, hy, he.1⟩, rfl⟩
      · exact ⟨(y, x), ⟨hy, hx, he.1.symm⟩, Sym2.eq_swap⟩
  have hsym : ∀ p q : V × V, p.1 ∈ S → q.2 ∈ T → s(p.1, p.2) = s(q.1, q.2) → p = q := by
    intro p q hp hq h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hq) (disjoint_left.mp hST hp)
  have hpick : ∀ i : Fin (d + 1), ∃ p q : V × V, (p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2) ∧
      (q.1 ∈ S ∧ q.2 ∈ T ∧ G.Adj q.1 q.2) ∧ C'.col s(p.1, p.2) i = 1 ∧
      C'.col s(q.1, q.2) i = 1 ∧ p ≠ q := by
    intro i
    have hcard : 2 ≤ #(univ.filter fun e : Sym2 V => C'.col e i = 1) := by
      have hm : C'.colourMass i = #(univ.filter fun e : Sym2 V => C'.col e i = 1) := by
        rw [card_filter]
        show ∑ e, C'.col e i = _
        refine sum_congr rfl fun e _ => ?_
        have := hcol1 e i
        split_ifs with h <;> omega
      exact hm ▸ hmass i
    obtain ⟨e, he, e', he', hne⟩ := one_lt_card.mp hcard
    simp only [mem_filter, mem_univ, true_and] at he he'
    obtain ⟨p, hp, rfl⟩ := orient e (hedge e i he)
    obtain ⟨q, hq, rfl⟩ := orient e' (hedge e' i he')
    exact ⟨p, q, hp, hq, he, he', fun h => hne (h ▸ rfl)⟩
  choose P Q hP hQ hPc hQc hPQ using hpick
  refine ⟨fun s b => if b then Q (Fin.castLE hN s) else P (Fin.castLE hN s), ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s b
    cases b
    · exact hP _
    · exact hQ _
  · intro s h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := hprop _ _ _ _ (hPc (Fin.castLE hN s)) (hQc (Fin.castLE hN s))
      (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    exact hPQ _ (hsym _ _ (hP _).1 (hQ _).2.1 this)
  · intro s h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have := hprop _ _ _ _ (hPc (Fin.castLE hN s)) (hQc (Fin.castLE hN s))
      (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
    exact hPQ _ (hsym _ _ (hP _).1 (hQ _).2.1 this)
  · intro s b t c h
    have hcol : ∀ (s : Fin N) (b : Bool), C'.col s((if b then Q (Fin.castLE hN s)
        else P (Fin.castLE hN s)).1, (if b then Q (Fin.castLE hN s)
        else P (Fin.castLE hN s)).2) (Fin.castLE hN s) = 1 := by
      intro s b; cases b
      · exact hPc _
      · exact hQc _
    have hst : s = t := by
      have h1 := hcol s b
      have h2 := hcol t c
      rw [← h] at h2
      exact Fin.castLE_injective hN (huniq _ _ _ h1 h2)
    subst hst
    refine ⟨rfl, ?_⟩
    cases b <;> cases c
    · rfl
    · exact absurd h (hPQ _)
    · exact absurd h.symm (hPQ _)
    · rfl

/-- **Matchings of size two through a vertex of large degree.** If `v₀` has at least `N + 2`
neighbours across and `G[S, T] - v₀` has at least `N` edges, then `G[S, T]` contains `N`
edge-disjoint matchings of size two: pair the `s`-th edge avoiding `v₀` with a distinct edge at
`v₀` disjoint from it. -/
theorem exists_twoMatchings_of_vertex {S T : Finset V} (hST : Disjoint S T) {N : ℕ} {v₀ : V}
    (hdeg : N + 2 ≤ #((G.neighborFinset v₀).filter
      fun w => (v₀ ∈ S ∧ w ∈ T) ∨ (v₀ ∈ T ∧ w ∈ S)))
    (hE : N ≤ #((pairs G S T).filter fun p => p.1 ≠ v₀ ∧ p.2 ≠ v₀)) :
    ∃ M : Fin N → Bool → V × V, IsTwoMatchings G S T M := by
  set E := (pairs G S T).filter fun p => p.1 ≠ v₀ ∧ p.2 ≠ v₀ with hEdef
  set Nb := (G.neighborFinset v₀).filter
    (fun w => (v₀ ∈ S ∧ w ∈ T) ∨ (v₀ ∈ T ∧ w ∈ S)) with hNb
  let e : Fin N → V × V := fun s => (E.equivFin.symm (Fin.castLE hE s)).1
  have he_inj : Function.Injective e := fun s t h =>
    Fin.castLE_injective hE (E.equivFin.symm.injective (Subtype.ext h))
  have he_mem : ∀ s, (e s).1 ∈ S ∧ (e s).2 ∈ T ∧ G.Adj (e s).1 (e s).2 ∧
      (e s).1 ≠ v₀ ∧ (e s).2 ≠ v₀ := by
    intro s
    have h := (E.equivFin.symm (Fin.castLE hE s)).2
    simp only [hEdef, pairs, mem_filter, mem_univ, true_and] at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩
  obtain ⟨f, hf, hft⟩ := exists_injective_of_le_card (fun s => Nb \ {(e s).1, (e s).2})
    (fun s => by
      rw [Fintype.card_fin]
      calc N ≤ #Nb - 2 := by omega
        _ ≤ #Nb - #({(e s).1, (e s).2} : Finset V) := Nat.sub_le_sub_left card_le_two _
        _ ≤ #(Nb \ {(e s).1, (e s).2}) := le_card_sdiff _ _)
  have hfm : ∀ s, G.Adj v₀ (f s) ∧ ((v₀ ∈ S ∧ f s ∈ T) ∨ (v₀ ∈ T ∧ f s ∈ S)) ∧
      f s ≠ (e s).1 ∧ f s ≠ (e s).2 := by
    intro s
    have h := hft s
    simp only [hNb, mem_sdiff, mem_filter, SimpleGraph.mem_neighborFinset, mem_insert,
      mem_singleton, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  by_cases hv : v₀ ∈ S
  · have hfT : ∀ s, f s ∈ T := fun s => by
      rcases (hfm s).2.1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (disjoint_left.mp hST hv)
    refine ⟨fun s b => if b then (v₀, f s) else e s, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro s b
      cases b
      · exact ⟨(he_mem s).1, (he_mem s).2.1, (he_mem s).2.2.1⟩
      · exact ⟨hv, hfT s, (hfm s).1⟩
    · intro s; exact (he_mem s).2.2.2.1
    · intro s; exact (hfm s).2.2.2.symm
    · intro s b t c h
      cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact ⟨he_inj h, rfl⟩
      · exact absurd (congrArg Prod.fst h) (he_mem s).2.2.2.1
      · exact absurd (congrArg Prod.fst h).symm (he_mem t).2.2.2.1
      · exact ⟨hf (congrArg Prod.snd h), rfl⟩
  · have hvT : v₀ ∈ T := by
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #Nb by omega)
      simp only [hNb, mem_filter] at hw
      rcases hw.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hv
      · exact h
    have hfS : ∀ s, f s ∈ S := fun s => by
      rcases (hfm s).2.1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hv
      · exact h
    refine ⟨fun s b => if b then (f s, v₀) else e s, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro s b
      cases b
      · exact ⟨(he_mem s).1, (he_mem s).2.1, (he_mem s).2.2.1⟩
      · exact ⟨hfS s, hvT, (hfm s).1.symm⟩
    · intro s; exact (hfm s).2.2.1.symm
    · intro s; exact (he_mem s).2.2.2.2
    · intro s b t c h
      cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact ⟨he_inj h, rfl⟩
      · exact absurd (congrArg Prod.snd h) (he_mem s).2.2.2.2
      · exact absurd (congrArg Prod.snd h).symm (he_mem t).2.2.2.2
      · exact ⟨hf (congrArg Prod.fst h), rfl⟩

/-! ### The new neighbours of one exceptional vertex -/

omit [Fintype V] in
/-- **The choices at one vertex `v ∈ V₀`** (proof of Lemma 2.5.1). `Nb` is the neighbourhood of
`v`, `O` its own side and `Q` the other side; `S1` are the indices `s` at which `v` already lies
on an edge of the `s`-th matching. For every `s` we pick two neighbours `pick s false`,
`pick s true` of `v` outside the forbidden set `X s`: for `s ∈ S1` both in `O`, only
`pick s ub` being used; for `s ∉ S1` both on the side `side s` (in `Q` only outside `Mb`). The
used picks are pairwise distinct. Two systems of distinct representatives (Hall's theorem):
`|S1| + 2kA` used picks in `O` and `2kB` in `Q`. -/
theorem exists_vertex_choice {N : ℕ} (Nb O Q : Finset V) (hOQ : Disjoint O Q)
    (S1 : Finset (Fin N)) (X : Fin N → Finset V) (Mb : Finset V) (ub : Bool) {a bq : ℕ}
    (ha : ∀ s, a ≤ #((Nb ∩ O) \ X s)) (hb : ∀ s, bq ≤ #(((Nb ∩ Q) \ X s) \ Mb))
    (h1 : #S1 + 2 ≤ a) (h2 : 2 * N + 1 ≤ a + bq + #S1) :
    ∃ (pick : Fin N → Bool → V) (side : Fin N → Bool),
      (∀ s c, pick s c ∈ Nb ∧ pick s c ∉ X s) ∧
      (∀ s ∈ S1, ∀ c, pick s c ∈ O) ∧
      (∀ s ∉ S1, ∀ c, (side s = true ∧ pick s c ∈ O) ∨
        (side s = false ∧ pick s c ∈ Q ∧ pick s c ∉ Mb)) ∧
      (∀ s, pick s false ≠ pick s true) ∧
      (∀ s c t c', (s ∉ S1 ∨ c = ub) → (t ∉ S1 ∨ c' = ub) → pick s c = pick t c' →
        s = t ∧ c = c') := by
  classical
  set S2 := (univ : Finset (Fin N)) \ S1 with hS2
  have hS2c : #S2 = N - #S1 := by rw [hS2, card_univ_sdiff, Fintype.card_fin]
  have hS1N : #S1 ≤ N := by simpa using card_le_univ S1
  set kA := min (#S2) ((a - #S1) / 2) with hkA
  obtain ⟨S2A, hS2A, hS2Ac⟩ := exists_subset_card_eq (show kA ≤ #S2 from min_le_left _ _)
  set S2B := S2 \ S2A with hS2B
  have hS2Bc : #S2B + kA = #S2 := by rw [← hS2Ac]; exact card_sdiff_add_card_eq_card hS2A
  set IO : Finset (Fin N × Bool) := S1 ×ˢ {ub} ∪ S2A ×ˢ univ with hIOdef
  set IQ : Finset (Fin N × Bool) := S2B ×ˢ univ with hIQdef
  have hIO : #IO ≤ a := by
    calc #IO ≤ #(S1 ×ˢ ({ub} : Finset Bool)) + #(S2A ×ˢ (univ : Finset Bool)) :=
          card_union_le _ _
      _ = #S1 + 2 * kA := by
          rw [card_product, card_product, card_singleton, card_univ, Fintype.card_bool, hS2Ac]
          omega
      _ ≤ a := by omega
  have hIQ : #IQ ≤ bq := by
    rw [hIQdef, card_product, card_univ, Fintype.card_bool]
    omega
  obtain ⟨fO, hfO, hfOt⟩ := exists_injective_of_le_card (ι := IO)
    (fun p => (Nb ∩ O) \ X p.1.1) (fun p => by rw [Fintype.card_coe]; exact hIO.trans (ha _))
  obtain ⟨fQ, hfQ, hfQt⟩ := exists_injective_of_le_card (ι := IQ)
    (fun p => ((Nb ∩ Q) \ X p.1.1) \ Mb)
    (fun p => by rw [Fintype.card_coe]; exact hIQ.trans (hb _))
  have hdm : ∀ s, ∃ w ∈ (Nb ∩ O) \ X s, ∀ h : (s, ub) ∈ IO, w ≠ fO ⟨(s, ub), h⟩ := by
    intro s
    have hc : 1 < #((Nb ∩ O) \ X s) := by have := ha s; omega
    by_cases h : (s, ub) ∈ IO
    · obtain ⟨w, hw, hne⟩ := exists_mem_ne hc (fO ⟨(s, ub), h⟩)
      exact ⟨w, hw, fun _ => hne⟩
    · obtain ⟨w, hw⟩ := card_pos.mp (show 0 < #((Nb ∩ O) \ X s) by omega)
      exact ⟨w, hw, fun h' => absurd h' h⟩
  choose dm hdm1 hdm2 using hdm
  let pick : Fin N → Bool → V := fun s c =>
    if h : (s, c) ∈ IO then fO ⟨(s, c), h⟩ else if h' : (s, c) ∈ IQ then fQ ⟨(s, c), h'⟩
    else dm s
  have hpO : ∀ s c (h : (s, c) ∈ IO), pick s c = fO ⟨(s, c), h⟩ := by
    intro s c h; simp only [pick, h, ↓reduceDIte]
  have hpQ : ∀ s c (h : (s, c) ∉ IO) (h' : (s, c) ∈ IQ), pick s c = fQ ⟨(s, c), h'⟩ := by
    intro s c h h'; simp only [pick, h, h', ↓reduceDIte]
  have hpD : ∀ s c, (s, c) ∉ IO → (s, c) ∉ IQ → pick s c = dm s := by
    intro s c h h'; simp only [pick, h, h', ↓reduceDIte]
  have memIO : ∀ s c, (s, c) ∈ IO ↔ (s ∈ S1 ∧ c = ub) ∨ s ∈ S2A := by
    intro s c; simp only [hIOdef, mem_union, mem_product, mem_singleton, mem_univ, and_true]
  have memIQ : ∀ s c, (s, c) ∈ IQ ↔ s ∉ S1 ∧ s ∉ S2A := by
    intro s c; simp [hIQdef, hS2B, hS2]
  have hS2A' : ∀ s ∈ S2A, s ∉ S1 := fun s hs => (mem_sdiff.mp (hS2A hs)).2
  have hO : ∀ s c, (s, c) ∈ IO → pick s c ∈ (Nb ∩ O) \ X s := fun s c h => by
    rw [hpO s c h]; exact hfOt _
  have hQ : ∀ s c, (s, c) ∉ IO → (s, c) ∈ IQ → pick s c ∈ ((Nb ∩ Q) \ X s) \ Mb :=
    fun s c h h' => by
    rw [hpQ s c h h']; exact hfQt _
  have hD : ∀ s c, (s, c) ∉ IO → (s, c) ∉ IQ → pick s c ∈ (Nb ∩ O) \ X s := fun s c h h' => by
    rw [hpD s c h h']; exact hdm1 s
  refine ⟨pick, fun s => decide (s ∈ S2A), ?_, ?_, ?_, ?_, ?_⟩
  · intro s c
    by_cases h : (s, c) ∈ IO
    · have := hO s c h; simp only [mem_sdiff, mem_inter] at this; exact ⟨this.1.1, this.2⟩
    · by_cases h' : (s, c) ∈ IQ
      · have := hQ s c h h'; simp only [mem_sdiff, mem_inter] at this; exact ⟨this.1.1.1, this.1.2⟩
      · have := hD s c h h'; simp only [mem_sdiff, mem_inter] at this; exact ⟨this.1.1, this.2⟩
  · intro s hs c
    have hIQn : (s, c) ∉ IQ := fun h' => ((memIQ s c).mp h').1 hs
    by_cases h : (s, c) ∈ IO
    · exact (mem_inter.mp (mem_sdiff.mp (hO s c h)).1).2
    · exact (mem_inter.mp (mem_sdiff.mp (hD s c h hIQn)).1).2
  · intro s hs c
    by_cases hA : s ∈ S2A
    · have h : (s, c) ∈ IO := (memIO s c).mpr (Or.inr hA)
      exact Or.inl ⟨by simp [hA], (mem_inter.mp (mem_sdiff.mp (hO s c h)).1).2⟩
    · have h : (s, c) ∉ IO := fun h => by
        rcases (memIO s c).mp h with ⟨h1, _⟩ | h1
        · exact hs h1
        · exact hA h1
      have h' : (s, c) ∈ IQ := (memIQ s c).mpr ⟨hs, hA⟩
      have := hQ s c h h'
      simp only [mem_sdiff, mem_inter] at this
      exact Or.inr ⟨by simp [hA], this.1.1.2, this.2⟩
  · intro s heq
    by_cases hs : s ∈ S1
    · have hA : s ∉ S2A := fun h => hS2A' s h hs
      have hIQn : ∀ c, (s, c) ∉ IQ := fun c h' => ((memIQ s c).mp h').1 hs
      cases ub
      · have h0 : (s, false) ∈ IO := (memIO s false).mpr (Or.inl ⟨hs, rfl⟩)
        have h1 : (s, true) ∉ IO := fun h => by
          rcases (memIO s true).mp h with ⟨_, h⟩ | h
          · exact Bool.noConfusion h
          · exact hA h
        rw [hpO s false h0, hpD s true h1 (hIQn true)] at heq
        exact hdm2 s h0 heq.symm
      · have h0 : (s, true) ∈ IO := (memIO s true).mpr (Or.inl ⟨hs, rfl⟩)
        have h1 : (s, false) ∉ IO := fun h => by
          rcases (memIO s false).mp h with ⟨_, h⟩ | h
          · exact Bool.noConfusion h
          · exact hA h
        rw [hpO s true h0, hpD s false h1 (hIQn false)] at heq
        exact hdm2 s h0 heq
    · by_cases hA : s ∈ S2A
      · have h0 : (s, false) ∈ IO := (memIO s false).mpr (Or.inr hA)
        have h1 : (s, true) ∈ IO := (memIO s true).mpr (Or.inr hA)
        rw [hpO s false h0, hpO s true h1] at heq
        have := congrArg Prod.snd (congrArg Subtype.val (hfO heq))
        exact Bool.noConfusion this
      · have hn : ∀ c, (s, c) ∉ IO := fun c h => by
          rcases (memIO s c).mp h with ⟨h1, _⟩ | h1
          · exact hs h1
          · exact hA h1
        rw [hpQ s false (hn false) ((memIQ s false).mpr ⟨hs, hA⟩),
          hpQ s true (hn true) ((memIQ s true).mpr ⟨hs, hA⟩)] at heq
        have := congrArg Prod.snd (congrArg Subtype.val (hfQ heq))
        exact Bool.noConfusion this
  · intro s c t c' hsc htc heq
    have used : ∀ s c, (s ∉ S1 ∨ c = ub) → (s, c) ∈ IO ∨ ((s, c) ∉ IO ∧ (s, c) ∈ IQ) := by
      intro s c h
      by_cases hIO' : (s, c) ∈ IO
      · exact Or.inl hIO'
      · refine Or.inr ⟨hIO', (memIQ s c).mpr ⟨fun hs => ?_, fun hA => hIO' ((memIO s c).mpr
          (Or.inr hA))⟩⟩
        rcases h with h | h
        · exact h hs
        · exact hIO' ((memIO s c).mpr (Or.inl ⟨hs, h⟩))
    rcases used s c hsc with h | ⟨h, h'⟩ <;> rcases used t c' htc with k | ⟨k, k'⟩
    · rw [hpO s c h, hpO t c' k] at heq
      have := congrArg Subtype.val (hfO heq)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · have hx := hO s c h
      have hy := hQ t c' k k'
      rw [heq] at hx
      simp only [mem_sdiff, mem_inter] at hx hy
      exact absurd hy.1.1.2 (disjoint_left.mp hOQ hx.1.2)
    · have hx := hQ s c h h'
      have hy := hO t c' k
      rw [heq] at hx
      simp only [mem_sdiff, mem_inter] at hx hy
      exact absurd hx.1.1.2 (disjoint_left.mp hOQ hy.1.2)
    · rw [hpQ s c h h', hpQ t c' k k'] at heq
      have := congrArg Subtype.val (hfQ heq)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-! ### The new neighbours of all exceptional vertices -/

theorem neighboursIn_union_of_disjoint {X Y : Finset V} (h : Disjoint X Y) (v : V) :
    neighboursIn G (X ∪ Y) v = neighboursIn G X v + neighboursIn G Y v := by
  unfold neighboursIn
  have he : (G.neighborFinset v).filter (· ∈ X ∪ Y) =
      (G.neighborFinset v).filter (· ∈ X) ∪ (G.neighborFinset v).filter (· ∈ Y) := by
    ext w
    simp only [mem_filter, mem_union]
    tauto
  rw [he, card_union_of_disjoint (disjoint_filter.mpr fun _ _ hx hy => disjoint_left.mp h hx hy)]

section Assignment

variable {N : ℕ} (M : Fin N → Bool → V × V)

/-- The vertices of the `s`-th matching. -/
def matchVerts (s : Fin N) : Finset V :=
  (univ : Finset (Bool × Bool)).image fun p => if p.1 then (M s p.2).2 else (M s p.2).1

omit [Fintype V] in
theorem mem_matchVerts {s : Fin N} {v : V} :
    v ∈ matchVerts M s ↔ ∃ c, (M s c).1 = v ∨ (M s c).2 = v := by
  simp only [matchVerts, mem_image, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨b, c, h⟩
    cases b
    · exact ⟨c, Or.inl h⟩
    · exact ⟨c, Or.inr h⟩
  · rintro ⟨c, h | h⟩
    · exact ⟨false, c, h⟩
    · exact ⟨true, c, h⟩

omit [Fintype V] in
theorem card_matchVerts_le (s : Fin N) : #(matchVerts M s) ≤ 4 :=
  card_image_le.trans (by simp)

/-- The indices of the matchings containing `v`. -/
def matchIdx (v : V) : Finset (Fin N) := univ.filter fun s => v ∈ matchVerts M s

/-- The other endpoint of `p` (if `v` is one of them). -/
def otherEnd (p : V × V) (v : V) : V := if p.1 = v then p.2 else p.1

/-- The neighbours of `v` in the matchings. -/
def matchNbrs (v : V) : Finset V :=
  ((univ : Finset (Fin N × Bool)).filter fun tc => (M tc.1 tc.2).1 = v ∨ (M tc.1 tc.2).2 = v).image
    fun tc => otherEnd (M tc.1 tc.2) v

variable {M} {G}

omit [Fintype V] [DecidableRel G.Adj] in
theorem card_matchNbrs_le {S T : Finset V} (hST : Disjoint S T) (hM : IsTwoMatchings G S T M)
    (v : V) : #(matchNbrs M v) ≤ #(matchIdx M v) := by
  refine card_image_le.trans (card_le_card_of_injOn Prod.fst ?_ ?_)
  · intro tc htc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at htc
    simp only [matchIdx, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, mem_matchVerts]
    exact ⟨tc.2, htc⟩
  · rintro ⟨t, c⟩ h1 ⟨t', c'⟩ h2 (rfl : t = t')
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    refine Prod.ext rfl ?_
    by_contra hcc
    have key : ∀ c c' : Bool, c ≠ c' → ((M t c).1 = v ∨ (M t c).2 = v) →
        ((M t c').1 = v ∨ (M t c').2 = v) → False := by
      intro c c' hne h h'
      have hS := fun b => (hM.mem t b).1
      have hT := fun b => (hM.mem t b).2.1
      cases c <;> cases c' <;> simp at hne
      · rcases h with h | h <;> rcases h' with h' | h'
        · exact hM.ne₁ t (h.trans h'.symm)
        · exact disjoint_left.mp hST (h ▸ hS false) (h' ▸ hT true)
        · exact disjoint_left.mp hST (h' ▸ hS true) (h ▸ hT false)
        · exact hM.ne₂ t (h.trans h'.symm)
      · rcases h with h | h <;> rcases h' with h' | h'
        · exact hM.ne₁ t (h'.trans h.symm)
        · exact disjoint_left.mp hST (h ▸ hS true) (h' ▸ hT false)
        · exact disjoint_left.mp hST (h' ▸ hS false) (h ▸ hT true)
        · exact hM.ne₂ t (h'.trans h.symm)
    exact key c c' hcc h1 h2

omit [Fintype V] [DecidableRel G.Adj] in
theorem notMem_matchNbrs_own {A A₀ B B₀ : Finset V} (hM : IsTwoMatchings G (A₀ ∪ A) (B₀ ∪ B) M)
    (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B) (hA₀B₀ : Disjoint A₀ B₀)
    {v : V} (hv : v ∈ A₀ ∪ B₀) {w : V} (hw : w ∈ matchNbrs M v) :
    w ∉ (if v ∈ A₀ then A else B) := by
  simp only [matchNbrs, mem_image, mem_filter, mem_univ, true_and] at hw
  obtain ⟨⟨t, c⟩, hvt, rfl⟩ := hw
  have h1 := (hM.mem t c).1
  have h2 := (hM.mem t c).2.1
  simp only [otherEnd]
  by_cases hvA : v ∈ A₀
  · simp only [hvA, ↓reduceIte]
    rcases hvt with h | h
    · simp only [h, ↓reduceIte]
      intro hA
      rcases mem_union.mp h2 with h2 | h2
      · exact disjoint_left.mp hAB₀ hA h2
      · exact disjoint_left.mp hAB hA h2
    · rw [← h] at hvA
      rcases mem_union.mp h2 with h2' | h2'
      · exact absurd h2' (disjoint_left.mp hA₀B₀ hvA)
      · exact absurd h2' (disjoint_left.mp hA₀B hvA)
  · have hvB : v ∈ B₀ := by
      rcases mem_union.mp hv with h | h
      · exact absurd h hvA
      · exact h
    simp only [hvA, ↓reduceIte]
    rcases hvt with h | h
    · rw [← h] at hvB
      rcases mem_union.mp h1 with h1' | h1'
      · exact absurd hvB (disjoint_left.mp hA₀B₀ h1')
      · exact absurd hvB (disjoint_left.mp hAB₀ h1')
    · have hne : (M t c).1 ≠ v := fun h' => by
        rw [← h'] at hvB
        rcases mem_union.mp h1 with h1' | h1'
        · exact disjoint_left.mp hA₀B₀ h1' hvB
        · exact disjoint_left.mp hAB₀ h1' hvB
      simp only [hne, ↓reduceIte]
      intro hB
      rcases mem_union.mp h1 with h1' | h1'
      · exact disjoint_left.mp hA₀B h1' hB
      · exact disjoint_left.mp hAB h1' hB

variable (G) (M)

/-- The new neighbours `g v s false`, `g v s true` of the vertices `v ∈ W` in the `s`-th system
(proof of Lemma 2.5.1): neighbours of `v` outside the matching, distinct within each system, on
the side of `v` if `v` lies on the matching (then only `g v s (decide (v ∈ B₀))` is used) and both
on one side otherwise, never a neighbour of `v` in a matching, and the used ones distinct over
all systems. -/
structure IsAssignment (A A₀ B B₀ W : Finset V) (g : V → Fin N → Bool → V) : Prop where
  adj : ∀ v ∈ W, ∀ s c, G.Adj v (g v s c)
  notM : ∀ v ∈ W, ∀ s c, g v s c ∉ matchVerts M s
  notMb : ∀ v ∈ W, ∀ s c, g v s c ∉ matchNbrs M v
  side_in : ∀ v ∈ W, ∀ s, v ∈ matchVerts M s → ∀ c, g v s c ∈ (if v ∈ A₀ then A else B)
  side_out : ∀ v ∈ W, ∀ s, v ∉ matchVerts M s →
    (g v s false ∈ A ∧ g v s true ∈ A) ∨ (g v s false ∈ B ∧ g v s true ∈ B)
  inj_s : ∀ s, ∀ v ∈ W, ∀ v' ∈ W, ∀ c c', g v s c = g v' s c' → v = v' ∧ c = c'
  inj_used : ∀ v ∈ W, ∀ s c t c', (v ∉ matchVerts M s ∨ c = decide (v ∈ B₀)) →
    (v ∉ matchVerts M t ∨ c' = decide (v ∈ B₀)) → g v s c = g v t c' → s = t ∧ c = c'

variable {G} {M}

theorem exists_assignment {A A₀ B B₀ : Finset V} (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀)
    (hA₀B : Disjoint A₀ B) (hA₀B₀ : Disjoint A₀ B₀)
    (hM : IsTwoMatchings G (A₀ ∪ A) (B₀ ∪ B) M)
    (hnum1 : ∀ v ∈ A₀ ∪ B₀,
      N + 6 + 2 * #(A₀ ∪ B₀) ≤ neighboursIn G (if v ∈ A₀ then A else B) v)
    (hnum2 : ∀ v ∈ A₀ ∪ B₀,
      2 * N + 9 + 4 * #(A₀ ∪ B₀) ≤ neighboursIn G A v + neighboursIn G B v) :
    ∃ g, IsAssignment G M A A₀ B B₀ (A₀ ∪ B₀) g := by
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hA₀B₀, hA₀B⟩,
      disjoint_union_right.mpr ⟨hAB₀, hAB⟩⟩
  suffices h : ∀ W ⊆ A₀ ∪ B₀, ∃ g, IsAssignment G M A A₀ B B₀ W g from h _ subset_rfl
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun v _ _ => v, ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | insert v W hvW ih =>
    intro hsub
    obtain ⟨g, hg⟩ := ih ((subset_insert _ _).trans hsub)
    have hv : v ∈ A₀ ∪ B₀ := hsub (mem_insert_self _ _)
    have hW : #W ≤ #(A₀ ∪ B₀) := card_le_card ((subset_insert _ _).trans hsub)
    set V₀ := A₀ ∪ B₀ with hV₀
    set X : Fin N → Finset V := fun s =>
      matchVerts M s ∪ (W ×ˢ (univ : Finset Bool)).image (fun p => g p.1 s p.2) with hXdef
    have hX : ∀ s, #(X s) ≤ 4 + 2 * #V₀ := by
      intro s
      calc #(X s) ≤ #(matchVerts M s) + #((W ×ˢ (univ : Finset Bool)).image
            (fun p => g p.1 s p.2)) := card_union_le _ _
        _ ≤ 4 + #(W ×ˢ (univ : Finset Bool)) :=
            Nat.add_le_add (card_matchVerts_le M s) card_image_le
        _ ≤ 4 + 2 * #V₀ := by
            rw [card_product, card_univ, Fintype.card_bool]; omega
    set O := if v ∈ A₀ then A else B with hOdef
    set Q := if v ∈ A₀ then B else A with hQdef
    have hOQ : Disjoint O Q := by
      simp only [hOdef, hQdef]; split_ifs
      · exact hAB
      · exact hAB.symm
    have hOQsum : neighboursIn G O v + neighboursIn G Q v =
        neighboursIn G A v + neighboursIn G B v := by
      simp only [hOdef, hQdef]; split_ifs <;> omega
    have hNbO : ∀ s, neighboursIn G O v - (4 + 2 * #V₀) ≤
        #((G.neighborFinset v ∩ O) \ X s) := by
      intro s
      have h1 := le_card_sdiff (X s) (G.neighborFinset v ∩ O)
      have h2 : #(G.neighborFinset v ∩ O) = neighboursIn G O v := by
        unfold neighboursIn; rw [filter_mem_eq_inter]
      have := hX s
      omega
    have hNbQ : ∀ s, neighboursIn G Q v - (4 + 2 * #V₀) - #(matchIdx M v) ≤
        #(((G.neighborFinset v ∩ Q) \ X s) \ matchNbrs M v) := by
      intro s
      have h1 := le_card_sdiff (X s) (G.neighborFinset v ∩ Q)
      have h1' := le_card_sdiff (matchNbrs M v) ((G.neighborFinset v ∩ Q) \ X s)
      have h2 : #(G.neighborFinset v ∩ Q) = neighboursIn G Q v := by
        unfold neighboursIn; rw [filter_mem_eq_inter]
      have := hX s
      have := card_matchNbrs_le hST hM v
      omega
    have hS1 : #(matchIdx M v) ≤ N := by simpa using card_le_univ (matchIdx M v)
    obtain ⟨pick, side, hp1, hp2, hp3, hp4, hp5⟩ := exists_vertex_choice (G.neighborFinset v) O Q
      hOQ (matchIdx M v) X (matchNbrs M v) (decide (v ∈ B₀)) hNbO hNbQ
      (by have h := hnum1 v hv; rw [← hOdef] at h; omega)
      (by have h := hnum1 v hv; rw [← hOdef] at h; have := hnum2 v hv; omega)
    have hmI : ∀ s, s ∈ matchIdx M v ↔ v ∈ matchVerts M s := fun s => by simp [matchIdx]
    have hXg : ∀ s c, ∀ w ∈ W, ∀ c', pick s c ≠ g w s c' := by
      intro s c w hw c' h
      have := (hp1 s c).2
      exact this (mem_union_right _ (mem_image.mpr ⟨(w, c'), mem_product.mpr ⟨hw, mem_univ _⟩,
        h.symm⟩))
    have hvW' : ∀ w ∈ W, w ≠ v := fun w hw h => hvW (h ▸ hw)
    refine ⟨fun w => if w = v then pick else g w, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro w hw s c
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hp1 s c).1
      · simp only [hvW' w hw, ↓reduceIte]
        exact hg.adj w hw s c
    · intro w hw s c
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        exact fun h => (hp1 s c).2 (mem_union_left _ h)
      · simp only [hvW' w hw, ↓reduceIte]
        exact hg.notM w hw s c
    · intro w hw s c
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        by_cases hs : s ∈ matchIdx M w
        · exact fun h => notMem_matchNbrs_own hM hAB hAB₀ hA₀B hA₀B₀ hv h (hp2 s hs c)
        · rcases hp3 s hs c with ⟨_, h⟩ | ⟨_, _, h⟩
          · exact fun h' => notMem_matchNbrs_own hM hAB hAB₀ hA₀B hA₀B₀ hv h' h
          · exact h
      · simp only [hvW' w hw, ↓reduceIte]
        exact hg.notMb w hw s c
    · intro w hw s hs c
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        exact hp2 s ((hmI s).mpr hs) c
      · simp only [hvW' w hw, ↓reduceIte]
        exact hg.side_in w hw s hs c
    · intro w hw s hs
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte]
        have hs' : s ∉ matchIdx M w := fun h => hs ((hmI s).mp h)
        have hf := hp3 s hs' false
        have ht := hp3 s hs' true
        by_cases hA₀ : w ∈ A₀
        · simp only [hOdef, hQdef, hA₀, ↓reduceIte] at hf ht
          rcases hf with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4, _⟩
          · exact Or.inl ⟨h2, h4⟩
          · exact absurd (h1.symm.trans h3) (by decide)
          · exact absurd (h1.symm.trans h3) (by decide)
          · exact Or.inr ⟨h2, h4⟩
        · simp only [hOdef, hQdef, hA₀, ↓reduceIte] at hf ht
          rcases hf with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> rcases ht with ⟨h3, h4⟩ | ⟨h3, h4, _⟩
          · exact Or.inr ⟨h2, h4⟩
          · exact absurd (h1.symm.trans h3) (by decide)
          · exact absurd (h1.symm.trans h3) (by decide)
          · exact Or.inl ⟨h2, h4⟩
      · simp only [hvW' w hw, ↓reduceIte]
        exact hg.side_out w hw s hs
    · intro s w hw w' hw' c c' h
      rcases mem_insert.mp hw with rfl | hw1 <;> rcases mem_insert.mp hw' with rfl | hw1'
      · simp only [↓reduceIte] at h
        refine ⟨rfl, ?_⟩
        by_contra hcc
        cases c <;> cases c' <;> simp at hcc
        · exact hp4 s h
        · exact hp4 s h.symm
      · simp only [hvW' w' hw1', ↓reduceIte] at h
        exact absurd h (hXg s c w' hw1' c')
      · simp only [hvW' w hw1, ↓reduceIte] at h
        exact absurd h.symm (hXg s c' w hw1 c)
      · simp only [hvW' w hw1, hvW' w' hw1', ↓reduceIte] at h
        exact hg.inj_s s w hw1 w' hw1' c c' h
    · intro w hw s c t c' hsc htc h
      rcases mem_insert.mp hw with rfl | hw
      · simp only [↓reduceIte] at h
        refine hp5 s c t c' ?_ ?_ h
        · rcases hsc with h' | h'
          · exact Or.inl fun h'' => h' ((hmI s).mp h'')
          · exact Or.inr h'
        · rcases htc with h' | h'
          · exact Or.inl fun h'' => h' ((hmI t).mp h'')
          · exact Or.inr h'
      · simp only [hvW' w hw, ↓reduceIte] at h
        exact hg.inj_used w hw s c t c' hsc htc h

end Assignment

/-! ### Assembling the exceptional systems -/

section Assembly

theorem flatten_ofFn_singleton {α : Type*} (L : List α) :
    (List.ofFn fun k : Fin L.length => [L[k]]).flatten = L := by
  have h : (List.ofFn fun k : Fin L.length => [L[k]]) =
      (List.ofFn fun k : Fin L.length => L[k.val]).map (fun x => [x]) := by
    rw [List.map_ofFn]; rfl
  rw [h, List.ofFn_getElem]
  clear h
  induction L with
  | nil => rfl
  | cons a l ih => simp [ih]

variable {N : ℕ} (M : Fin N → Bool → V × V) (A A₀ B₀ : Finset V) (g : V → Fin N → Bool → V)
  (s : Fin N)

/-- The vertices of `V₀` off the `s`-th matching whose new neighbours lie in `A`. -/
noncomputable def hesLA : List V :=
  (((A₀ ∪ B₀) \ matchVerts M s).filter fun v => g v s false ∈ A).toList

/-- The vertices of `V₀` off the `s`-th matching whose new neighbours lie in `B`. -/
noncomputable def hesLB : List V :=
  (((A₀ ∪ B₀) \ matchVerts M s).filter fun v => g v s false ∉ A).toList

/-- The candidate of the `s`-th system: the two edges of the matching, and the vertices of `V₀`
off the matching as single-vertex paths. -/
noncomputable def hesCand : ExcCand V where
  ℓ := 1
  pa := fun _ => [(M s false).1, (M s false).2]
  pb := fun _ => [(M s true).1, (M s true).2]
  na := (hesLA M A A₀ B₀ g s).length
  aa := fun k => [(hesLA M A A₀ B₀ g s)[k]]
  nb := (hesLB M A A₀ B₀ g s).length
  bb := fun k => [(hesLB M A A₀ B₀ g s)[k]]

omit [Fintype V] in
theorem mem_hesCand_paths {p : List V} (hp : p ∈ (hesCand M A A₀ B₀ g s).paths) :
    (∃ c, p = [(M s c).1, (M s c).2]) ∨
      (∃ v ∈ A₀ ∪ B₀, v ∉ matchVerts M s ∧ p = [v]) := by
  simp only [ExcCand.paths, hesCand, List.mem_append, List.mem_ofFn] at hp
  rcases hp with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inl ⟨true, rfl⟩
  · have h := Finset.mem_toList.mp (List.getElem_mem (l := hesLA M A A₀ B₀ g s) k.2)
    simp only [mem_filter, mem_sdiff] at h
    exact Or.inr ⟨_, h.1.1, h.1.2, rfl⟩
  · have h := Finset.mem_toList.mp (List.getElem_mem (l := hesLB M A A₀ B₀ g s) k.2)
    simp only [mem_filter, mem_sdiff] at h
    exact Or.inr ⟨_, h.1.1, h.1.2, rfl⟩

omit [Fintype V] in
theorem hesCand_ne_nil : ∀ p ∈ (hesCand M A A₀ B₀ g s).paths, p ≠ [] := by
  intro p hp
  rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, rfl⟩ | ⟨v, -, -, rfl⟩ <;> simp

/-- The `s`-th exceptional system of the proof of Lemma 2.5.1. -/
noncomputable def hesSys : ExcSys V :=
  (hesCand M A A₀ B₀ g s).extend (A₀ ∪ B₀) (fun v c => g v s c) (hesCand_ne_nil M A A₀ B₀ g s)

omit [Fintype V] in
theorem hesSys_pa (j : Fin (hesSys M A A₀ B₀ g s).ℓ) : (hesSys M A A₀ B₀ g s).pa j =
    extPath (A₀ ∪ B₀) (fun v c => g v s c) (M s false).1 [(M s false).2] := rfl

omit [Fintype V] in
theorem hesSys_pb (j : Fin (hesSys M A A₀ B₀ g s).ℓ) : (hesSys M A A₀ B₀ g s).pb j =
    extPath (A₀ ∪ B₀) (fun v c => g v s c) (M s true).1 [(M s true).2] := rfl

omit [Fintype V] in
theorem hesSys_aa (k : Fin (hesSys M A A₀ B₀ g s).na) : (hesSys M A A₀ B₀ g s).aa k =
    extPath (A₀ ∪ B₀) (fun v c => g v s c) ((hesLA M A A₀ B₀ g s)[(k : ℕ)]'k.2) [] := rfl

omit [Fintype V] in
theorem hesSys_bb (k : Fin (hesSys M A A₀ B₀ g s).nb) : (hesSys M A A₀ B₀ g s).bb k =
    extPath (A₀ ∪ B₀) (fun v c => g v s c) ((hesLB M A A₀ B₀ g s)[(k : ℕ)]'k.2) [] := rfl

omit [Fintype V] in
theorem hesCand_verts : (hesCand M A A₀ B₀ g s).verts =
    [(M s false).1, (M s false).2, (M s true).1, (M s true).2] ++
      (hesLA M A A₀ B₀ g s ++ hesLB M A A₀ B₀ g s) := by
  simp only [ExcCand.verts, ExcCand.paths, hesCand, List.flatten_append,
    flatten_ofFn_singleton, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil]
  simp

end Assembly

variable {G}

omit [DecidableRel G.Adj] in
/-- The systems of the proof of Lemma 2.5.1, assembled from the matchings `M` and the new
neighbours `g`. -/
theorem exists_hes_family {N : ℕ} {M : Fin N → Bool → V × V} {A A₀ B B₀ : Finset V}
    {g : V → Fin N → Bool → V} {ε₀ : ℝ} (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B)
    (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B) (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀)
    (hM : IsTwoMatchings G (A₀ ∪ A) (B₀ ∪ B) M)
    (hg : IsAssignment G M A A₀ B B₀ (A₀ ∪ B₀) g)
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V) :
    ∃ J : Fin N → ExcSys V, (∀ s, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J s) ∧ (J s).ℓ = 1) ∧
      (∀ s, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) ∧
      (∀ s t, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) := by
  set V₀ := A₀ ∪ B₀ with hV₀
  set F := fun s => hesCand M A A₀ B₀ g s with hFdef
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hA₀B₀, hA₀B⟩,
      disjoint_union_right.mpr ⟨hAB₀, hAB⟩⟩
  have hxA : ∀ s c, (M s c).1 ∈ A₀ ∪ A := fun s c => (hM.mem s c).1
  have hyB : ∀ s c, (M s c).2 ∈ B₀ ∪ B := fun s c => (hM.mem s c).2.1
  have hxy : ∀ s c t c', (M s c).1 ≠ (M t c').2 := fun s c t c' h =>
    disjoint_left.mp hST (hxA s c) (h ▸ hyB t c')
  have hMv : ∀ s c, (M s c).1 ∈ matchVerts M s ∧ (M s c).2 ∈ matchVerts M s := fun s c =>
    ⟨(mem_matchVerts M).mpr ⟨c, Or.inl rfl⟩, (mem_matchVerts M).mpr ⟨c, Or.inr rfl⟩⟩
  have hgAB : ∀ w ∈ V₀, ∀ s c, g w s c ∈ A ∨ g w s c ∈ B := by
    intro w hw s c
    by_cases hm : w ∈ matchVerts M s
    · have h := hg.side_in w hw s hm c
      split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
    · rcases hg.side_out w hw s hm with h | h
      · cases c
        · exact Or.inl h.1
        · exact Or.inl h.2
      · cases c
        · exact Or.inr h.1
        · exact Or.inr h.2
  have hgV₀ : ∀ w ∈ V₀, ∀ s c, g w s c ∉ V₀ := by
    intro w hw s c h
    rcases hgAB w hw s c with h' | h' <;> rcases mem_union.mp h with h'' | h''
    · exact disjoint_left.mp hAA₀ h' h''
    · exact disjoint_left.mp hAB₀ h' h''
    · exact disjoint_left.mp hA₀B h'' h'
    · exact disjoint_left.mp hBB₀ h' h''
  have hne : ∀ s, ∀ p ∈ (F s).paths, p ≠ [] := fun s => hesCand_ne_nil M A A₀ B₀ g s
  have hs : ∀ s, ∀ p ∈ (F s).paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀ := by
    intro s p hp u m hpum hm
    subst hm
    rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, rfl⟩ | ⟨v, hv, -, rfl⟩
    · simp at hpum
    · simp only [List.cons.injEq, and_true] at hpum
      exact hpum ▸ hv
  have hint : ∀ s, ∀ p ∈ (F s).paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀ := by
    intro s p hp u m hpum v hv
    rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, rfl⟩ | ⟨w, -, -, rfl⟩
    · simp only [List.cons.injEq] at hpum
      rw [← hpum.2] at hv
      simp at hv
    · simp only [List.cons.injEq] at hpum
      rw [← hpum.2] at hv
      simp at hv
  -- the vertices of the candidates
  have hLA : ∀ s, ∀ v ∈ hesLA M A A₀ B₀ g s, v ∈ V₀ ∧ v ∉ matchVerts M s ∧ g v s false ∈ A := by
    intro s v hv
    have h := Finset.mem_toList.mp hv
    simp only [mem_filter, mem_sdiff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hLB : ∀ s, ∀ v ∈ hesLB M A A₀ B₀ g s, v ∈ V₀ ∧ v ∉ matchVerts M s ∧ g v s false ∉ A := by
    intro s v hv
    have h := Finset.mem_toList.mp hv
    simp only [mem_filter, mem_sdiff] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hnd : ∀ s, (F s).verts.Nodup := by
    intro s
    simp only [hFdef, hesCand_verts]
    refine List.Nodup.append ?_ (List.Nodup.append (nodup_toList _) (nodup_toList _) ?_) ?_
    · have h1 := hM.ne₁ s
      have h2 := hM.ne₂ s
      have h3 := hxy s false s false
      have h4 := hxy s false s true
      have h5 := hxy s true s false
      have h6 := hxy s true s true
      exact List.nodup_cons.mpr ⟨by simp [h3, h1, h4], List.nodup_cons.mpr
        ⟨by simp [Ne.symm h5, h2], List.nodup_cons.mpr ⟨by simp [h6], List.nodup_singleton _⟩⟩⟩
    · intro x hx1 hx2
      exact (hLB s x hx2).2.2 (hLA s x hx1).2.2
    · intro x hx1 hx2
      have hx : x ∉ matchVerts M s := by
        rcases List.mem_append.mp hx2 with h | h
        · exact (hLA s x h).2.1
        · exact (hLB s x h).2.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl
      · exact hx (hMv s false).1
      · exact hx (hMv s false).2
      · exact hx (hMv s true).1
      · exact hx (hMv s true).2
  have hcov : ∀ s, ∀ v ∈ V₀, v ∈ (F s).verts := by
    intro s v hv
    simp only [hFdef, hesCand_verts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hm : v ∈ matchVerts M s
    · obtain ⟨c, hc | hc⟩ := (mem_matchVerts M).mp hm <;> cases c <;> simp [hc]
    · right
      by_cases hA : g v s false ∈ A
      · left
        exact Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hm⟩, hA⟩)
      · right
        exact Finset.mem_toList.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, hm⟩, hA⟩)
  have hgout : ∀ s, ∀ w ∈ V₀, ∀ b, ∀ p ∈ (F s).paths, g w s b ∉ p := by
    intro s w hw b p hp hgp
    rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, rfl⟩ | ⟨v, hv, -, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgp
      rcases hgp with h | h
      · exact hg.notM w hw s b (h ▸ (hMv s c).1)
      · exact hg.notM w hw s b (h ▸ (hMv s c).2)
    · simp only [List.mem_singleton] at hgp
      exact hgV₀ w hw s b (hgp ▸ hv)
  have hginj : ∀ s, ∀ w ∈ V₀, ∀ w' ∈ V₀, ∀ b b', g w s b = g w' s b' → w = w' ∧ b = b' :=
    fun s => hg.inj_s s
  -- sides of the endpoints of the matching edges
  have hxside : ∀ s c, (if (M s c).1 ∈ V₀ then g (M s c).1 s false else (M s c).1) ∈ A := by
    intro s c
    split_ifs with h
    · have hA₀ : (M s c).1 ∈ A₀ := by
        rcases mem_union.mp h with h' | h'
        · exact h'
        · exact absurd h' (disjoint_left.mp hST (hxA s c) ∘ mem_union_left _)
      have := hg.side_in _ h s (hMv s c).1 false
      simpa [hA₀] using this
    · rcases mem_union.mp (hxA s c) with h' | h'
      · exact absurd (mem_union_left _ h') h
      · exact h'
  have hyside : ∀ s c, (if (M s c).2 ∈ V₀ then g (M s c).2 s true else (M s c).2) ∈ B := by
    intro s c
    split_ifs with h
    · have hB₀ : (M s c).2 ∈ B₀ := by
        rcases mem_union.mp h with h' | h'
        · exact absurd (mem_union_left _ h') (disjoint_left.mp hST.symm (hyB s c))
        · exact h'
      have hA₀ : (M s c).2 ∉ A₀ := fun h' => disjoint_left.mp hA₀B₀ h' hB₀
      have := hg.side_in _ h s (hMv s c).2 true
      simpa [hA₀] using this
    · rcases mem_union.mp (hyB s c) with h' | h'
      · exact absurd (mem_union_right _ h') h
      · exact h'
  -- the systems
  have hsrc : ∀ s c, (extPath V₀ (fun v c => g v s c) (M s c).1 [(M s c).2]).src ∈ A := by
    intro s c
    rw [extPath_src (fun h => absurd h (List.cons_ne_nil _ _))]
    exact hxside s c
  have htgt : ∀ s c, (extPath V₀ (fun v c => g v s c) (M s c).1 [(M s c).2]).tgt ∈ B := by
    intro s c
    rw [extPath_tgt (fun h => absurd h (List.cons_ne_nil _ _))]
    exact hyside s c
  have hsingle : ∀ s v, v ∈ V₀ →
      (extPath V₀ (fun v c => g v s c) v []).src = g v s false ∧
      (extPath V₀ (fun v c => g v s c) v []).tgt = g v s true ∧
      (extPath V₀ (fun v c => g v s c) v []).inner ≠ [] := by
    intro s v hv
    refine ⟨?_, ?_, by simp [extPath]⟩
    · rw [extPath_src (fun _ => hv)]; simp [hv]
    · rw [extPath_tgt (fun _ => hv)]; simp [hv]
  refine ⟨hesSys M A A₀ B₀ g, fun s => ⟨⟨⟨ExcCand.extend_verts_nodup (hs s) (hnd s) (hgout s)
    (hginj s), ExcCand.extend_inner_mem (hs s) (hint s), ExcCand.extend_cover (hs s) (hcov s),
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩,
    Nat.one_pos, ?_⟩, rfl⟩, ?_, ?_⟩
  · rw [hesSys_pa]; exact hsrc s false
  · rw [hesSys_pa]; exact htgt s false
  · rw [hesSys_pb]; exact hsrc s true
  · rw [hesSys_pb]; exact htgt s true
  · obtain ⟨hv0, -, hA⟩ := hLA s _ (List.getElem_mem k.2)
    rw [hesSys_aa, (hsingle s _ hv0).1]; exact hA
  · obtain ⟨hv0, hm, hA⟩ := hLA s _ (List.getElem_mem k.2)
    rw [hesSys_aa, (hsingle s _ hv0).2.1]
    rcases hg.side_out _ hv0 s hm with h | h
    · exact h.2
    · exact absurd h.1 (disjoint_left.mp hAB hA)
  · obtain ⟨hv0, -, -⟩ := hLA s _ (List.getElem_mem k.2)
    rw [hesSys_aa]; exact (hsingle s _ hv0).2.2
  · obtain ⟨hv0, hm, hA⟩ := hLB s _ (List.getElem_mem k.2)
    rw [hesSys_bb, (hsingle s _ hv0).1]
    rcases hg.side_out _ hv0 s hm with h | h
    · exact absurd h.1 hA
    · exact h.1
  · obtain ⟨hv0, hm, hA⟩ := hLB s _ (List.getElem_mem k.2)
    rw [hesSys_bb, (hsingle s _ hv0).2.1]
    rcases hg.side_out _ hv0 s hm with h | h
    · exact absurd h.1 hA
    · exact h.2
  · obtain ⟨hv0, -, -⟩ := hLB s _ (List.getElem_mem k.2)
    rw [hesSys_bb]; exact (hsingle s _ hv0).2.2
  · show ((2 * 1 : ℕ) : ℝ) ≤ √ε₀ * Fintype.card V
    simpa using hsq
  -- the edges are edges of `G`
  · intro s q hq
    obtain ⟨p, hp, rfl⟩ := (F s).mem_extend_paths V₀ (fun v c => g v s c) (hne s) hq
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne s p hp)
    show (extList V₀ (fun v c => g v s c) (u :: m)).IsChain G.Adj
    refine isChain_extList (hs s _ hp u m rfl) ?_ fun w hw b =>
      ⟨(hg.adj w hw s b).symm, hg.adj w hw s b⟩
    rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, h⟩ | ⟨v, -, -, h⟩
    · rw [h, List.isChain_pair]; exact (hM.mem s c).2.2
    · rw [h]; exact List.isChain_singleton _
  -- edge-disjointness
  · have hedge : ∀ s, ∀ e ∈ (hesSys M A A₀ B₀ g s).edges, (∃ c, e = s((M s c).1, (M s c).2)) ∨
        ∃ w ∈ V₀, ∃ c, (w ∉ matchVerts M s ∨ c = decide (w ∈ B₀)) ∧ e = s(w, g w s c) := by
      intro s e he
      obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
      obtain ⟨p, hp, rfl⟩ := (F s).mem_extend_paths V₀ (fun v c => g v s c) (hne s) hq
      rcases mem_hesCand_paths M A A₀ B₀ g s hp with ⟨c, rfl⟩ | ⟨v, hv, hvm, rfl⟩
      · have he' : e ∈ pathEdges (extList V₀ (fun v c => g v s c) [(M s c).1, (M s c).2]) := he
        rcases mem_pathEdges_extList (fun h => absurd h (List.cons_ne_nil _ _)) he' with
          h | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
        · simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at h
          exact Or.inl ⟨c, h⟩
        · refine Or.inr ⟨_, h0, false, Or.inr ?_, Sym2.eq_swap⟩
          have hA₀ : (M s c).1 ∉ B₀ := fun h' =>
            disjoint_left.mp hST (hxA s c) (mem_union_left _ h')
          simp [hA₀]
        · refine Or.inr ⟨_, h0, true, Or.inr ?_, rfl⟩
          have hB₀ : (M s c).2 ∈ B₀ := by
            rcases mem_union.mp h0 with h' | h'
            · exact absurd (mem_union_left _ h') (disjoint_left.mp hST.symm (hyB s c))
            · exact h'
          simp [hB₀]
      · have he' : e ∈ pathEdges (extList V₀ (fun v c => g v s c) [v]) := he
        rcases mem_pathEdges_extList (fun _ => hv) he' with h | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · simp [pathEdges] at h
        · exact Or.inr ⟨v, hv, false, Or.inl hvm, Sym2.eq_swap⟩
        · exact Or.inr ⟨v, hv, true, Or.inl hvm, rfl⟩
    have hnb : ∀ t c w x, ((M t c).1 = w ∧ (M t c).2 = x) ∨ ((M t c).1 = x ∧ (M t c).2 = w) →
        x ∈ matchNbrs M w := by
      intro t c w x h
      simp only [matchNbrs, mem_image, mem_filter, mem_univ, true_and]
      refine ⟨(t, c), ?_, ?_⟩
      · rcases h with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [otherEnd, h1, h2]
        · have : (M t c).1 ≠ w := fun h' => hxy t c t c (h'.trans h2.symm)
          simp only [otherEnd, this, ↓reduceIte]
          exact h1
    intro s t e hes het
    rcases hedge s e hes with ⟨c, rfl⟩ | ⟨w, hw, c, hu, rfl⟩ <;>
      rcases hedge t _ het with ⟨c', h⟩ | ⟨w', hw', c', hu', h⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact (hM.inj s c t c' (Prod.ext h1 h2)).1
      · exact absurd h1 (hxy s c t c')
    · exact absurd (hnb s c w' (g w' t c') (Sym2.eq_iff.mp h)) (hg.notMb w' hw' t c')
    · exact absurd (hnb t c' w (g w s c) ((Sym2.eq_iff.mp h).imp
        (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩))) (hg.notMb w hw s c)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, -⟩
      · exact (hg.inj_used w hw s c t c' hu hu' h2).1
      · exact absurd (h1 ▸ hw) (hgV₀ w' hw' t c')

/-! ### Lemma 2.5.1 -/

theorem card_cross_eq_left {S T : Finset V} (hST : Disjoint S T) {v : V} (hv : v ∈ S) :
    #((G.neighborFinset v).filter fun w => (v ∈ S ∧ w ∈ T) ∨ (v ∈ T ∧ w ∈ S)) =
      neighboursIn G T v := by
  unfold neighboursIn
  congr 1
  refine filter_congr fun w _ => ?_
  have hvT : v ∉ T := disjoint_left.mp hST hv
  simp [hv, hvT]

theorem card_cross_eq_right {S T : Finset V} (hST : Disjoint S T) {v : V} (hv : v ∈ T) :
    #((G.neighborFinset v).filter fun w => (v ∈ S ∧ w ∈ T) ∨ (v ∈ T ∧ w ∈ S)) =
      neighboursIn G S v := by
  unfold neighboursIn
  congr 1
  refine filter_congr fun w _ => ?_
  have hvS : v ∉ S := disjoint_right.mp hST hv
  simp [hv, hvS]

variable (G) in
/-- **Lemma 2.5.1.** Let `(G, A, A₀, B, B₀)` be an `(ε₀, K)`-framework on `n` vertices with
`6ε₀ n + 12 ≤ ε n` and `2 ≤ √ε₀ n`, and suppose that
(a) `e(A', B') ≥ 2(α + ε) n`, (b) `e_{G - v}(A', B') ≥ α n` for all `v ∈ V₀`,
(c) `d(v) ≥ 2(α + ε) n` for all `v ∈ V₀`, and
(d) `d(v, A') ≥ d(v, B') - ε n` for `v ∈ A₀` and `d(v, B') ≥ d(v, A') - ε n` for `v ∈ B₀`.
Then for every `N ≤ α n` there are `N` edge-disjoint Hamilton exceptional systems with parameter
`ε₀` in `G` (each with exactly two `AB`-paths). -/
theorem exists_many_hes {ε₀ ε α : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V}
    (hF : IsFramework G ε₀ K A A₀ B B₀)
    (hεn : 6 * ε₀ * Fintype.card V + 12 ≤ ε * Fintype.card V)
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V)
    (ha : 2 * (α + ε) * Fintype.card V ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)))
    (hb : ∀ v ∈ A₀ ∪ B₀, α * Fintype.card V ≤
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => p.1 ≠ v ∧ p.2 ≠ v))
    (hc : ∀ v ∈ A₀ ∪ B₀, 2 * (α + ε) * Fintype.card V ≤ G.degree v)
    (hdA : ∀ v ∈ A₀, (neighboursIn G (B₀ ∪ B) v : ℝ) ≤
      neighboursIn G (A₀ ∪ A) v + ε * Fintype.card V)
    (hdB : ∀ v ∈ B₀, (neighboursIn G (A₀ ∪ A) v : ℝ) ≤
      neighboursIn G (B₀ ∪ B) v + ε * Fintype.card V)
    (N : ℕ) (hN : (N : ℝ) ≤ α * Fintype.card V) :
    ∃ J : Fin N → ExcSys V, (∀ s, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (J s) ∧ (J s).ℓ = 1) ∧
      (∀ s, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) ∧
      (∀ s t, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) := by
  set n := Fintype.card V with hn
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hF.disjoint_A₀_B₀, hF.disjoint_A₀_B⟩,
      disjoint_union_right.mpr ⟨hF.disjoint_A_B₀, hF.disjoint_A_B⟩⟩
  have hexc : (#A₀ : ℝ) + #B₀ ≤ ε₀ * n := by
    have := hF.card_exceptional; push_cast at this; exact this
  have hV₀ : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * n := by
    have h1 : ((#(A₀ ∪ B₀) : ℕ) : ℝ) ≤ ((#A₀ + #B₀ : ℕ) : ℝ) := by
      exact_mod_cast card_union_le _ _
    push_cast at h1
    linarith
  have hε₀n : 0 ≤ ε₀ * n := le_trans (Nat.cast_nonneg _) hV₀
  have hNn : (0 : ℝ) ≤ α * n := le_trans (Nat.cast_nonneg _) hN
  have hcompl : (A₀ ∪ A)ᶜ = B₀ ∪ B := by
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
  have hdeg : ∀ v, (G.degree v : ℝ) = neighboursIn G A₀ v + neighboursIn G A v +
      (neighboursIn G B₀ v + neighboursIn G B v) := by
    intro v
    have h := degree_eq_add G (A₀ ∪ A) v
    rw [hcompl, neighboursIn_union_of_disjoint G hF.disjoint_A_A₀.symm,
      neighboursIn_union_of_disjoint G hF.disjoint_B_B₀.symm] at h
    exact_mod_cast h
  have hsplitA : ∀ v, (neighboursIn G (A₀ ∪ A) v : ℝ) = neighboursIn G A₀ v + neighboursIn G A v :=
    fun v => by exact_mod_cast neighboursIn_union_of_disjoint G hF.disjoint_A_A₀.symm v
  have hsplitB : ∀ v, (neighboursIn G (B₀ ∪ B) v : ℝ) = neighboursIn G B₀ v + neighboursIn G B v :=
    fun v => by exact_mod_cast neighboursIn_union_of_disjoint G hF.disjoint_B_B₀.symm v
  have hA₀le : ∀ v, (neighboursIn G A₀ v : ℝ) ≤ #A₀ := fun v => by
    exact_mod_cast DenseHamDecomp.neighboursIn_le_card G A₀ v
  have hB₀le : ∀ v, (neighboursIn G B₀ v : ℝ) ≤ #B₀ := fun v => by
    exact_mod_cast DenseHamDecomp.neighboursIn_le_card G B₀ v
  have hA₀n : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
  have hB₀n : (0 : ℝ) ≤ #B₀ := Nat.cast_nonneg _
  -- the numbers for the choice of the new neighbours
  have hnum1 : ∀ v ∈ A₀ ∪ B₀,
      N + 6 + 2 * #(A₀ ∪ B₀) ≤ neighboursIn G (if v ∈ A₀ then A else B) v := by
    intro v hv
    have h1 := hc v hv
    have h3 := hdeg v
    by_cases hvA : v ∈ A₀
    · simp only [hvA, ↓reduceIte]
      have h2 := hdA v hvA
      rw [hsplitA, hsplitB] at h2
      have h5 := hA₀le v
      have : ((N + 6 + 2 * #(A₀ ∪ B₀) : ℕ) : ℝ) ≤ (neighboursIn G A v : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have hvB : v ∈ B₀ := by
        rcases mem_union.mp hv with h | h
        · exact absurd h hvA
        · exact h
      simp only [hvA, ↓reduceIte]
      have h2 := hdB v hvB
      rw [hsplitA, hsplitB] at h2
      have h5 := hB₀le v
      have : ((N + 6 + 2 * #(A₀ ∪ B₀) : ℕ) : ℝ) ≤ (neighboursIn G B v : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  have hnum2 : ∀ v ∈ A₀ ∪ B₀,
      2 * N + 9 + 4 * #(A₀ ∪ B₀) ≤ neighboursIn G A v + neighboursIn G B v := by
    intro v hv
    have h1 := hc v hv
    have h3 := hdeg v
    have h5 := hA₀le v
    have h6 := hB₀le v
    have : ((2 * N + 9 + 4 * #(A₀ ∪ B₀) : ℕ) : ℝ) ≤
        ((neighboursIn G A v + neighboursIn G B v : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  -- the matchings of size two
  set d := ⌊(α + ε / 2) * n⌋₊ with hddef
  have hd1 : (α + ε / 2) * n < d + 1 := Nat.lt_floor_add_one _
  have hd2 : (d : ℝ) ≤ (α + ε / 2) * n := Nat.floor_le (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : Fin N → Bool → V × V, IsTwoMatchings G (A₀ ∪ A) (B₀ ∪ B) M := by
    by_cases hbig : ∃ v ∈ (A₀ ∪ A) ∪ (B₀ ∪ B), d + 1 ≤ #((G.neighborFinset v).filter
        fun w => (v ∈ A₀ ∪ A ∧ w ∈ B₀ ∪ B) ∨ (v ∈ B₀ ∪ B ∧ w ∈ A₀ ∪ A))
    · obtain ⟨v, hv, hvd⟩ := hbig
      have hlow : (ε₀ * n : ℝ) < d + 1 := by linarith
      have hv0 : v ∈ A₀ ∪ B₀ := by
        rcases hF.cover v with h | h | h | h
        · rw [card_cross_eq_left hST (mem_union_right _ h)] at hvd
          have h1 := hF.few_A v h
          have h2 : ((d + 1 : ℕ) : ℝ) ≤ (neighboursIn G (B₀ ∪ B) v : ℝ) := by exact_mod_cast hvd
          push_cast at h2
          linarith
        · exact mem_union_left _ h
        · rw [card_cross_eq_right hST (mem_union_right _ h)] at hvd
          have h1 := hF.few_B v h
          have h2 : ((d + 1 : ℕ) : ℝ) ≤ (neighboursIn G (A₀ ∪ A) v : ℝ) := by exact_mod_cast hvd
          push_cast at h2
          linarith
        · exact mem_union_right _ h
      refine exists_twoMatchings_of_vertex G hST (v₀ := v) ?_ ?_
      · have h : (N : ℝ) + 1 < d + 1 := by linarith
        have h' : N + 1 < d + 1 := by exact_mod_cast h
        omega
      · exact_mod_cast hN.trans (hb v hv0)
    · push Not at hbig
      refine exists_twoMatchings_of_degree_le G hST (d := d) (fun v hv => ?_) (fun v hv => ?_)
        ?_ ?_
      · rw [← card_cross_eq_left hST hv]
        have := hbig v (mem_union_left _ hv)
        omega
      · rw [← card_cross_eq_right hST hv]
        have := hbig v (mem_union_right _ hv)
        omega
      · have h : (N : ℝ) < d + 1 := by linarith
        have h' : N < d + 1 := by exact_mod_cast h
        omega
      · have h : ((2 * (d + 1) : ℕ) : ℝ) ≤ (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast h
  obtain ⟨g, hg⟩ := exists_assignment hF.disjoint_A_B hF.disjoint_A_B₀ hF.disjoint_A₀_B
    hF.disjoint_A₀_B₀ hM hnum1 hnum2
  exact exists_hes_family hF.disjoint_A_A₀ hF.disjoint_A_B hF.disjoint_A_B₀ hF.disjoint_A₀_B
    hF.disjoint_A₀_B₀ hF.disjoint_B_B₀ hM hg hsq

end CKLOT
