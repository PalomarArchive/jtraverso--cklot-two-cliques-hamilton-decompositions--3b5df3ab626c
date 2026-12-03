/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ManyHES

/-!
# The candidates of Lemma 2.6.1: paths (CKLOT, §2.6)

Let `m : V → V` be an involution encoding a matching `M` of `G[A₀] + G[B₀]` (`v` is matched iff
`m v ≠ v`, and then `v m(v)` is an edge of `M`, inside `A₀` or inside `B₀`; `IsMate`). Let `o` be
either `none` or two `A'B'`-edges `ab`, `a'b'` (`a, a' ∈ A' = A ∪ A₀`, `b, b' ∈ B' = B ∪ B₀`) such
that `a', b' ∉ U = {a, b, m(a), m(b)}` (`OkPair`). The candidate `cand261 m A₀ B₀ o` is the path
system `M + ab + a'b'` of the memoir (resp. `M` if `o = none`):

* the paths `crossPath m a b = m(a) a b m(b)` and `crossPath m a' b'` (the partners are omitted
  when unmatched);
* the edges of `M` not meeting these paths, each as a two-vertex path (represented by the end with
  smaller `Fintype.equivFin` index, `IsRep`), and the unmatched vertices of `A₀ ∪ B₀` outside these
  paths as single-vertex paths, split into paths inside `A₀` (`aa`) and inside `B₀` (`bb`).

This file defines the candidate and proves the facts about its single paths (`crossPath`,
`repPath`), together with the auxiliary lemmas `crossings_append_le`,
`crossings_eq_zero_of_forall` and `mem_pathEdges_of_infix`. The candidate itself is studied in
`DenseHamDecomp.TwoCliques.Cand261`.
-/

@[expose] public section

namespace CKLOT

open Finset

section Crossings261

variable {V : Type*} [DecidableEq V]

theorem crossings_cons_cons (S T : Finset V) (x y : V) (r : List V) :
    crossings S T (x :: y :: r) =
      (if (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S) then 1 else 0) + crossings S T (y :: r) := by
  rw [crossings]

theorem crossings_singleton (S T : Finset V) (x : V) : crossings S T [x] = 0 := rfl

theorem crossings_nil (S T : Finset V) : crossings S T [] = 0 := rfl

/-- A path inside one side has no crossings. -/
theorem crossings_eq_zero_of_forall {S T X : Finset V} (hST : Disjoint S T)
    (hX : X ⊆ S ∨ X ⊆ T) : ∀ p : List V, (∀ v ∈ p, v ∈ X) → crossings S T p = 0
  | [], _ => crossings_nil S T
  | [x], _ => crossings_singleton S T x
  | x :: y :: r, h => by
    rw [crossings_cons_cons, crossings_eq_zero_of_forall hST hX (y :: r)
      (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    have hx := h x (by simp)
    have hy := h y (by simp)
    rcases hX with hX | hX
    · have h1 : x ∉ T := Finset.disjoint_left.mp hST (hX hx)
      have h2 : y ∉ T := Finset.disjoint_left.mp hST (hX hy)
      simp [h1, h2]
    · have h1 : x ∉ S := Finset.disjoint_right.mp hST (hX hx)
      have h2 : y ∉ S := Finset.disjoint_right.mp hST (hX hy)
      simp [h1, h2]

theorem crossings_append_le (S T : Finset V) :
    ∀ l₁ l₂ : List V, crossings S T (l₁ ++ l₂) ≤ crossings S T l₁ + 1 + crossings S T l₂
  | [], l₂ => by rw [crossings_nil]; simp
  | [x], [] => by simp [crossings_singleton]
  | [x], y :: r => by
    show crossings S T (x :: y :: r) ≤ crossings S T [x] + 1 + crossings S T (y :: r)
    rw [crossings_cons_cons, crossings_singleton]
    split <;> omega
  | x :: y :: r, l₂ => by
    have ih := crossings_append_le S T (y :: r) l₂
    show crossings S T (x :: y :: (r ++ l₂)) ≤ _
    rw [crossings_cons_cons, crossings_cons_cons]
    simp only [List.cons_append] at ih
    omega

end Crossings261

section PathEdges261

variable {V : Type*}

theorem mem_pathEdges_cons_of_mem {a : V} : ∀ {l : List V} {e : Sym2 V}, e ∈ pathEdges l →
    e ∈ pathEdges (a :: l)
  | [], _, h => by simp [pathEdges] at h
  | b :: l, e, h => by
    show e ∈ s(a, b) :: pathEdges (b :: l)
    exact List.mem_cons_of_mem _ h

theorem mem_pathEdges_append_left : ∀ {l₁ : List V} (l₂ : List V) {e : Sym2 V},
    e ∈ pathEdges l₁ → e ∈ pathEdges (l₁ ++ l₂)
  | [], _, _, h => by simp [pathEdges] at h
  | [_], _, _, h => by simp [pathEdges] at h
  | a :: b :: l, l₂, e, h => by
    show e ∈ s(a, b) :: pathEdges (b :: (l ++ l₂))
    simp only [pathEdges, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_pathEdges_append_left (l₁ := b :: l) l₂ h)

theorem mem_pathEdges_append_right : ∀ (l₁ : List V) {l₂ : List V} {e : Sym2 V},
    e ∈ pathEdges l₂ → e ∈ pathEdges (l₁ ++ l₂)
  | [], _, _, h => h
  | _ :: l, _, _, h => mem_pathEdges_cons_of_mem (mem_pathEdges_append_right l h)

theorem mem_pathEdges_of_infix {p q : List V} (h : p <:+: q) {e : Sym2 V}
    (he : e ∈ pathEdges p) : e ∈ pathEdges q := by
  obtain ⟨s, t, rfl⟩ := h
  rw [List.append_assoc]
  exact mem_pathEdges_append_right s (mem_pathEdges_append_left t he)

end PathEdges261

section Defs

variable {V : Type*} [DecidableEq V]

/-- The partner of `x` in the matching `m` (`[]` if `x` is unmatched). -/
def endsOf (m : V → V) (x : V) : List V := if m x = x then [] else [m x]

/-- The path `m(a) a b m(b)` through the `A'B'`-edge `ab`. -/
def crossPath (m : V → V) (a b : V) : List V := endsOf m a ++ a :: b :: endsOf m b

/-- The path of a representative `v`: the matching edge `v m(v)`, or `v` alone. -/
def repPath (m : V → V) (v : V) : List V := if m v = v then [v] else [v, m v]

/-- `v` is unmatched, or it is the end of its matching edge with smaller index. -/
abbrev IsRep [Fintype V] (m : V → V) (v : V) : Prop :=
  m v = v ∨ Fintype.equivFin V v < Fintype.equivFin V (m v)

/-- The set `{a, b, m(a), m(b)}`. -/
def quad (m : V → V) (a b : V) : Finset V := {a, b, m a, m b}

/-- The vertices of the paths through the `A'B'`-edges. -/
def specials (m : V → V) : Option ((V × V) × (V × V)) → Finset V
  | none => ∅
  | some ((a, b), (a', b')) => quad m a b ∪ quad m a' b'

/-- The `A'B'`-edges `f_s`, `f'_s` (none in the matching case). -/
def crossPair : Option ((V × V) × (V × V)) → List (Sym2 V)
  | none => []
  | some ((a, b), (a', b')) => [s(a, b), s(a', b')]

/-- The pairs of paths through the `A'B'`-edges. -/
def crossPaths (m : V → V) : Option ((V × V) × (V × V)) → List (List V × List V)
  | none => []
  | some ((a, b), (a', b')) => [(crossPath m a b, crossPath m a' b')]

/-- The vertices of the paths through the `A'B'`-edges, as a list. -/
def crossVerts (m : V → V) : Option ((V × V) × (V × V)) → List V
  | none => []
  | some ((a, b), (a', b')) => crossPath m a b ++ crossPath m a' b'

/-- The representatives in `X \ U`. -/
noncomputable def repList [Fintype V] (m : V → V) (X U : Finset V) : List V :=
  ((X \ U).filter (IsRep m)).toList

/-- The candidate `M + f + f'` (resp. `M`) of the proof of Lemma 2.6.1. -/
noncomputable def cand261 [Fintype V] (m : V → V) (A₀ B₀ : Finset V) (o : Option ((V × V) × (V × V))) :
    ExcCand V where
  ℓ := (crossPaths m o).length
  pa j := ((crossPaths m o)[j.1]).1
  pb j := ((crossPaths m o)[j.1]).2
  na := (repList m A₀ (specials m o)).length
  aa k := repPath m (repList m A₀ (specials m o))[k.1]
  nb := (repList m B₀ (specials m o)).length
  bb k := repPath m (repList m B₀ (specials m o))[k.1]

/-- The relation followed by the paths of the candidate: edges of `M` and the edges of `o`. -/
def Rf261 (m : V → V) (o : Option ((V × V) × (V × V))) (u v : V) : Prop :=
  (u ≠ v ∧ m u = v) ∨ s(u, v) ∈ crossPair o

/-- The partition hypotheses. -/
structure IsParts (A A₀ B B₀ : Finset V) : Prop where
  hAA₀ : Disjoint A A₀
  hAB : Disjoint A B
  hAB₀ : Disjoint A B₀
  hA₀B : Disjoint A₀ B
  hA₀B₀ : Disjoint A₀ B₀
  hBB₀ : Disjoint B B₀

/-- `m` is an involution whose non-fixed points are matched inside `A₀` or inside `B₀`. -/
structure IsMate (A₀ B₀ : Finset V) (m : V → V) : Prop where
  inv : ∀ v, m (m v) = v
  side : ∀ v, m v ≠ v → (v ∈ A₀ ∧ m v ∈ A₀) ∨ (v ∈ B₀ ∧ m v ∈ B₀)

/-- The conditions on the two `A'B'`-edges. -/
def OkPair (A A₀ B B₀ : Finset V) (m : V → V) (o : Option ((V × V) × (V × V))) : Prop :=
  ∀ a b a' b', o = some ((a, b), (a', b')) → a ∈ A ∪ A₀ ∧ b ∈ B ∪ B₀ ∧ a' ∈ A ∪ A₀ ∧
    b' ∈ B ∪ B₀ ∧ a' ∉ quad m a b ∧ b' ∉ quad m a b

end Defs

section Basic

variable {V : Type*} [DecidableEq V] {A A₀ B B₀ : Finset V} {m : V → V}

theorem IsParts.ST (hP : IsParts A A₀ B B₀) : Disjoint (A ∪ A₀) (B ∪ B₀) := by
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
  exact ⟨⟨hP.hAB, hP.hA₀B⟩, hP.hAB₀, hP.hA₀B₀⟩

theorem IsMate.left (hm : IsMate A₀ B₀ m) (hP : IsParts A A₀ B B₀) {x : V} (hx : x ∈ A ∪ A₀)
    (h : m x ≠ x) : x ∈ A₀ ∧ m x ∈ A₀ := by
  rcases hm.side x h with h' | h'
  · exact h'
  · exact absurd (Finset.mem_union_right _ h'.1)
      (Finset.disjoint_left.mp hP.ST hx)

theorem IsMate.right (hm : IsMate A₀ B₀ m) (hP : IsParts A A₀ B B₀) {x : V} (hx : x ∈ B ∪ B₀)
    (h : m x ≠ x) : x ∈ B₀ ∧ m x ∈ B₀ := by
  rcases hm.side x h with h' | h'
  · exact absurd (Finset.mem_union_right _ h'.1)
      (Finset.disjoint_right.mp hP.ST hx)
  · exact h'

theorem IsMate.mem_A₀ (hm : IsMate A₀ B₀ m) (hP : IsParts A A₀ B B₀) {x : V} (hx : x ∈ A₀)
    (h : m x ≠ x) : m x ∈ A₀ :=
  (hm.left hP (Finset.mem_union_right _ hx) h).2

theorem IsMate.mem_B₀ (hm : IsMate A₀ B₀ m) (hP : IsParts A A₀ B B₀) {x : V} (hx : x ∈ B₀)
    (h : m x ≠ x) : m x ∈ B₀ :=
  (hm.right hP (Finset.mem_union_right _ hx) h).2

theorem mem_quad {a b x : V} : x ∈ quad m a b ↔ x = a ∨ x = b ∨ x = m a ∨ x = m b := by
  simp [quad]

theorem quad_closed (hinv : ∀ v, m (m v) = v) {a b x : V} (hx : x ∈ quad m a b) :
    m x ∈ quad m a b := by
  rw [mem_quad] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl <;> simp [hinv]

theorem specials_closed (hinv : ∀ v, m (m v) = v) {o : Option ((V × V) × (V × V))} {x : V}
    (hx : x ∈ specials m o) : m x ∈ specials m o := by
  rcases o with _ | ⟨⟨a, b⟩, a', b'⟩
  · simp [specials] at hx
  · simp only [specials, Finset.mem_union] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (quad_closed hinv hx)
    · exact Or.inr (quad_closed hinv hx)

theorem mem_endsOf {a x : V} : x ∈ endsOf m a ↔ m a ≠ a ∧ x = m a := by
  unfold endsOf
  split_ifs with h
  · simp [h]
  · simp [h]

theorem mem_crossPath {a b x : V} : x ∈ crossPath m a b ↔ x ∈ quad m a b := by
  rw [mem_quad]
  unfold crossPath endsOf
  split_ifs with h1 h2 h2 <;> simp [h1, h2] <;> tauto

theorem mem_repPath {v x : V} : x ∈ repPath m v ↔ x = v ∨ x = m v := by
  unfold repPath
  split_ifs with h
  · simp [h]
  · simp

theorem crossPath_split (a b : V) :
    crossPath m a b = (endsOf m a ++ [a]) ++ (b :: endsOf m b) := by
  simp [crossPath]

theorem crossPath_isChain {R : V → V → Prop} {a b : V} (h1 : m a ≠ a → R (m a) a) (h2 : R a b)
    (h3 : m b ≠ b → R b (m b)) : (crossPath m a b).IsChain R := by
  unfold crossPath endsOf
  split_ifs with ha hb hb
  · simpa using h2
  · simpa [List.isChain_cons_cons, h2] using h3 hb
  · simpa [List.isChain_cons_cons, h2] using h1 ha
  · simp [List.isChain_cons_cons, h2, h1 ha, h3 hb]

theorem repPath_isChain {R : V → V → Prop} {v : V} (h : m v ≠ v → R v (m v)) :
    (repPath m v).IsChain R := by
  unfold repPath
  split_ifs with hv
  · exact List.isChain_singleton _
  · simpa using h hv

theorem crossPath_edge_ab {a b : V} : s(a, b) ∈ pathEdges (crossPath m a b) :=
  mem_pathEdges_append_right _ (List.mem_cons_self)

theorem crossPath_edge_a {a b : V} (h : m a ≠ a) : s(a, m a) ∈ pathEdges (crossPath m a b) := by
  unfold crossPath
  rw [show endsOf m a = [m a] by simp [endsOf, h]]
  exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)

theorem crossPath_edge_b {a b : V} (h : m b ≠ b) : s(b, m b) ∈ pathEdges (crossPath m a b) := by
  unfold crossPath
  rw [show endsOf m b = [m b] by simp [endsOf, h]]
  exact mem_pathEdges_append_right _ (by simp [pathEdges])

/-- The matching edges at the vertices of `{a, b, m(a), m(b)}` lie on the path through `ab`. -/
theorem quad_edge (hinv : ∀ v, m (m v) = v) {a b x : V} (hx : x ∈ quad m a b) (h : m x ≠ x) :
    s(x, m x) ∈ pathEdges (crossPath m a b) := by
  rcases mem_quad.mp hx with rfl | rfl | rfl | rfl
  · exact crossPath_edge_a h
  · exact crossPath_edge_b h
  · rw [hinv, Sym2.eq_swap]
    exact crossPath_edge_a (fun h' => h (by rw [hinv, h']))
  · rw [hinv, Sym2.eq_swap]
    exact crossPath_edge_b (fun h' => h (by rw [hinv, h']))

end Basic

section CrossPath

variable {V : Type*} [DecidableEq V] {A A₀ B B₀ : Finset V} {m : V → V}
  (hP : IsParts A A₀ B B₀) (hm : IsMate A₀ B₀ m)
include hP hm

theorem endsOf_left_sub {a : V} (ha : a ∈ A ∪ A₀) : ∀ x ∈ endsOf m a ++ [a], x ∈ A ∪ A₀ := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨h, rfl⟩ := mem_endsOf.mp hx
    exact Finset.mem_union_right _ (hm.left hP ha h).2
  · rw [List.mem_singleton.mp hx]; exact ha

theorem endsOf_right_sub {b : V} (hb : b ∈ B ∪ B₀) : ∀ x ∈ b :: endsOf m b, x ∈ B ∪ B₀ := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hb
  · obtain ⟨h, rfl⟩ := mem_endsOf.mp hx
    exact Finset.mem_union_right _ (hm.right hP hb h).2

theorem crossPath_sub {a b : V} (ha : a ∈ A ∪ A₀) (hb : b ∈ B ∪ B₀) :
    ∀ x ∈ crossPath m a b, x ∈ A ∪ A₀ ∨ x ∈ B ∪ B₀ := by
  intro x hx
  rw [crossPath_split] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact Or.inl (endsOf_left_sub hP hm ha x hx)
  · exact Or.inr (endsOf_right_sub hP hm hb x hx)

theorem crossPath_nodup {a b : V} (ha : a ∈ A ∪ A₀) (hb : b ∈ B ∪ B₀) :
    (crossPath m a b).Nodup := by
  rw [crossPath_split]
  refine List.Nodup.append ?_ ?_ ?_
  · unfold endsOf
    split_ifs with h
    · simp
    · simpa using h
  · unfold endsOf
    split_ifs with h
    · simp
    · simpa using Ne.symm h
  · intro x hx1 hx2
    exact Finset.disjoint_left.mp hP.ST (endsOf_left_sub hP hm ha x hx1)
      (endsOf_right_sub hP hm hb x hx2)

theorem crossPath_crossings {a b : V} (ha : a ∈ A ∪ A₀) (hb : b ∈ B ∪ B₀) :
    crossings (A ∪ A₀) (B ∪ B₀) (crossPath m a b) ≤ 1 := by
  rw [crossPath_split]
  have h := crossings_append_le (A ∪ A₀) (B ∪ B₀) (endsOf m a ++ [a]) (b :: endsOf m b)
  rw [crossings_eq_zero_of_forall hP.ST (Or.inl subset_rfl) _ (endsOf_left_sub hP hm ha),
    crossings_eq_zero_of_forall hP.ST (Or.inr subset_rfl) _ (endsOf_right_sub hP hm hb)] at h
  omega

theorem crossPath_head {a b : V} (ha : a ∈ A ∪ A₀) :
    ∀ v ∈ (crossPath m a b).head?, v ∈ A ∪ A₀ := by
  intro v hv
  unfold crossPath endsOf at hv
  split_ifs at hv with h1 h2 h2 <;> simp at hv <;> subst hv
  · exact ha
  · exact ha
  · exact Finset.mem_union_right _ (hm.left hP ha h1).2
  · exact Finset.mem_union_right _ (hm.left hP ha h1).2

theorem crossPath_last {a b : V} (hb : b ∈ B ∪ B₀) :
    ∀ v ∈ (crossPath m a b).getLast?, v ∈ B ∪ B₀ := by
  intro v hv
  unfold crossPath endsOf at hv
  split_ifs at hv with h1 h2 h2 <;> simp at hv <;> subst hv
  · exact hb
  · exact Finset.mem_union_right _ (hm.right hP hb h2).2
  · exact hb
  · exact Finset.mem_union_right _ (hm.right hP hb h2).2

theorem crossPath_inner {a b : V} (ha : a ∈ A ∪ A₀) (hb : b ∈ B ∪ B₀) :
    ∀ v ∈ (crossPath m a b).tail.dropLast, v ∈ A₀ ∪ B₀ := by
  intro v hv
  have hA : m a ≠ a → a ∈ A₀ ∪ B₀ := fun h => Finset.mem_union_left _ (hm.left hP ha h).1
  have hB : m b ≠ b → b ∈ A₀ ∪ B₀ := fun h => Finset.mem_union_right _ (hm.right hP hb h).1
  unfold crossPath endsOf at hv
  split_ifs at hv with h1 h2 h2 <;> simp at hv
  · subst hv; exact hB h2
  · subst hv; exact hA h1
  · rcases hv with rfl | rfl
    · exact hA h1
    · exact hB h2

omit hP hm in
theorem crossPath_ne_singleton (a b v : V) : crossPath m a b ≠ [v] := by
  intro h
  have := congrArg List.length h
  simp [crossPath] at this
  omega

theorem crossPath_noInside {a b : V} (ha : a ∈ A ∪ A₀) (hb : b ∈ B ∪ B₀) :
    (crossPath m a b).IsChain fun u v => ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := by
  have hA₀ : ∀ x ∈ A₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hP.hAA₀ h hx, fun h => Finset.disjoint_left.mp hP.hA₀B hx h⟩
  have hB₀ : ∀ x ∈ B₀, x ∉ A ∧ x ∉ B := fun x hx =>
    ⟨fun h => Finset.disjoint_left.mp hP.hAB₀ h hx, fun h => Finset.disjoint_left.mp hP.hBB₀ h hx⟩
  refine crossPath_isChain (fun h => ?_) ?_ (fun h => ?_)
  · have := hm.left hP ha h
    exact ⟨fun h' => (hA₀ _ this.2).1 h'.1, fun h' => (hA₀ _ this.2).2 h'.1⟩
  · have haB : a ∉ B := fun h => Finset.disjoint_left.mp hP.ST ha (Finset.mem_union_left _ h)
    have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hP.ST (Finset.mem_union_left _ h) hb
    exact ⟨fun h => hbA h.2, fun h => haB h.1⟩
  · have := hm.right hP hb h
    exact ⟨fun h' => (hB₀ _ this.1).1 h'.1, fun h' => (hB₀ _ this.1).2 h'.1⟩

end CrossPath

section RepPath

variable {V : Type*} [DecidableEq V] {m : V → V}

theorem repPath_sub {X : Finset V} (hX : ∀ v ∈ X, m v ≠ v → m v ∈ X) {w : V} (hw : w ∈ X) :
    ∀ x ∈ repPath m w, x ∈ X := by
  intro x hx
  rcases mem_repPath.mp hx with rfl | rfl
  · exact hw
  · by_cases h : m w = w
    · rw [h]; exact hw
    · exact hX w hw h

theorem repPath_nodup (w : V) : (repPath m w).Nodup := by
  unfold repPath
  split_ifs with h
  · simp
  · simpa using Ne.symm h

theorem mem_repList [Fintype V] {X U : Finset V} {v : V} :
    v ∈ repList m X U ↔ v ∈ X ∧ v ∉ U ∧ IsRep m v := by
  simp [repList, and_assoc]

theorem repPath_disjoint [Fintype V] (hinv : ∀ v, m (m v) = v) {v w : V} (hv : IsRep m v) (hw : IsRep m w)
    (hvw : v ≠ w) : List.Disjoint (repPath m v) (repPath m w) := by
  intro x hx1 hx2
  have hlt : ∀ y z : V, IsRep m y → IsRep m z → y ≠ z → m z = y → False := by
    intro y z hy hz hyz h
    have hzy : m y = z := by rw [← h, hinv]
    rcases hy with hy | hy
    · exact hyz (hy.symm.trans hzy)
    rcases hz with hz | hz
    · exact hyz (h.symm.trans hz)
    rw [hzy] at hy
    rw [h] at hz
    exact absurd (hy.trans hz) (lt_irrefl _)
  rcases mem_repPath.mp hx1 with rfl | rfl <;> rcases mem_repPath.mp hx2 with h | h
  · exact hvw h
  · exact hlt _ _ hv hw hvw h.symm
  · exact hlt _ _ hw hv (Ne.symm hvw) h
  · exact hvw (by rw [← hinv v, h, hinv])

/-- Every vertex of `X \ U` lies on the path of a representative, which also contains its matching
edge. -/
theorem exists_rep [Fintype V] (hinv : ∀ v, m (m v) = v) {X U : Finset V}
    (hX : ∀ v ∈ X, m v ≠ v → m v ∈ X) (hU : ∀ v ∈ U, m v ∈ U) {v : V} (hv : v ∈ X)
    (hvU : v ∉ U) : ∃ w ∈ repList m X U, v ∈ repPath m w ∧
      (m v ≠ v → s(v, m v) ∈ pathEdges (repPath m w)) := by
  by_cases hr : IsRep m v
  · refine ⟨v, mem_repList.mpr ⟨hv, hvU, hr⟩, mem_repPath.mpr (Or.inl rfl), fun h => ?_⟩
    unfold repPath
    simp only [h, ↓reduceIte]
    simp [pathEdges]
  · have hmv : m v ≠ v := fun h => hr (Or.inl h)
    have hlt : Fintype.equivFin V (m v) < Fintype.equivFin V v := by
      have hne : Fintype.equivFin V (m v) ≠ Fintype.equivFin V v := fun h =>
        hmv ((Fintype.equivFin V).injective h)
      have : ¬ Fintype.equivFin V v < Fintype.equivFin V (m v) := fun h => hr (Or.inr h)
      exact lt_of_le_of_ne (not_lt.mp this) hne
    have hmU : m v ∉ U := fun h => hvU (by simpa [hinv] using hU _ h)
    have hrep : IsRep m (m v) := Or.inr (by rw [hinv]; exact hlt)
    have hpath : repPath m (m v) = [m v, v] := by
      unfold repPath
      simp only [hinv, Ne.symm hmv, ↓reduceIte]
    refine ⟨m v, mem_repList.mpr ⟨hX v hv hmv, hmU, hrep⟩, by rw [hpath]; simp, fun _ => ?_⟩
    rw [hpath]
    simp [pathEdges, Sym2.eq_swap]

end RepPath

end CKLOT
