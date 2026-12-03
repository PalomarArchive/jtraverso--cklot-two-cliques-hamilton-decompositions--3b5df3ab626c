/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.NonCrit1
public import CKLOTTwoCliques.TwoCliques.Cand261Paths

/-!
# Candidates from matchings and cherries (CKLOT, §3.2.2)

* `ExcCand.ofLists ml la lb`: the candidate whose `AB`-paths are the paths of `ml` (an even number
  of them), whose `AA`-paths are `la` and whose `BB`-paths are `lb`; `isESC_ofLists` checks the
  conditions (ESC1)–(ESC4) path by path.
* `classCand M C`: the candidate of a matching `M` of `A'B'`-pairs together with a set `C` of
  vertex-disjoint *cherries* `x w y` (`w ∈ V₀` the centre, `x, y` cluster vertices on the other
  side), completed by the uncovered vertices of `V₀` as single-vertex paths (`isESC_classCand`).
  Its edges are the pairs of `M` and the two edges of every cherry (`mem_classCand_edges`).
-/

@[expose] public section

namespace CKLOT

open Finset

section OfLists

variable {α : Type*}

theorem ofFn_getD_eq_take (l : List α) (d : α) {k : ℕ} (hk : k ≤ l.length) :
    List.ofFn (fun j : Fin k => l.getD j d) = l.take k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_take, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at h1; omega)]
    rfl

theorem ofFn_getD_add_eq_drop (l : List α) (d : α) {k : ℕ} (hk : k + k = l.length) :
    List.ofFn (fun j : Fin k => l.getD (k + j) d) = l.drop k := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_drop, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp at h1; omega)]
    rfl

theorem getD_mem_or_nil (l : List (List α)) (j : ℕ) : l.getD j [] ∈ l ∨ l.getD j [] = [] := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[j]? with _ | x
  · exact Or.inr rfl
  · exact Or.inl (List.mem_of_getElem? h)

theorem forall_getD_head {l : List (List α)} {P : α → Prop}
    (h : ∀ p ∈ l, ∀ v ∈ p.head?, P v) (j : ℕ) : ∀ v ∈ (l.getD j []).head?, P v := by
  rcases getD_mem_or_nil l j with h' | h'
  · exact h _ h'
  · rw [h']; simp

theorem forall_getD_getLast {l : List (List α)} {P : α → Prop}
    (h : ∀ p ∈ l, ∀ v ∈ p.getLast?, P v) (j : ℕ) : ∀ v ∈ (l.getD j []).getLast?, P v := by
  rcases getD_mem_or_nil l j with h' | h'
  · exact h _ h'
  · rw [h']; simp

/-- The candidate with `AB`-paths `ml` (paired as `pa`, `pb`), `AA`-paths `la`, `BB`-paths `lb`. -/
def ExcCand.ofLists (ml la lb : List (List α)) : ExcCand α :=
  ⟨ml.length / 2, fun j => ml.getD j [], fun j => ml.getD (ml.length / 2 + j) [],
    la.length, fun k => la.getD k [], lb.length, fun k => lb.getD k []⟩

theorem ExcCand.ofLists_paths (ml la lb : List (List α)) (hev : Even ml.length) :
    (ExcCand.ofLists ml la lb).paths = ml ++ la ++ lb := by
  obtain ⟨k, hk⟩ := hev
  have hk2 : ml.length / 2 = k := by omega
  simp only [ExcCand.paths, ExcCand.ofLists]
  rw [ofFn_getD_eq_take la [] le_rfl, ofFn_getD_eq_take lb [] le_rfl, List.take_length,
    List.take_length]
  have e1 := ofFn_getD_eq_take ml [] (k := ml.length / 2) (by omega)
  have e2 := ofFn_getD_add_eq_drop ml [] (k := ml.length / 2) (by omega)
  rw [e1, e2, List.take_append_drop]

theorem ExcCand.ofLists_ℓ (ml la lb : List (List α)) :
    (ExcCand.ofLists ml la lb).ℓ = ml.length / 2 := rfl

variable [DecidableEq α]

/-- The conditions (ESC1)–(ESC4) for `ExcCand.ofLists`. -/
theorem isESC_ofLists {A A₀ B B₀ : Finset α} {ε₀ : ℝ} {n : ℕ} (ml la lb : List (List α))
    (hev : Even ml.length) (hnd : (ml ++ la ++ lb).flatten.Nodup)
    (hne : ∀ p ∈ ml ++ la ++ lb, p ≠ [])
    (hsub : ∀ p ∈ ml ++ la ++ lb, ∀ v ∈ p, v ∈ A ∪ A₀ ∪ (B ∪ B₀))
    (hcov : ∀ v ∈ A₀ ∪ B₀, ∃ p ∈ ml ++ la ++ lb, v ∈ p)
    (hinner : ∀ p ∈ ml ++ la ++ lb, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀)
    (hsingle : ∀ p ∈ ml ++ la ++ lb, ∀ v, p = [v] → v ∈ A₀ ∪ B₀)
    (hni : ∀ p ∈ ml ++ la ++ lb,
      p.IsChain fun u v => ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B))
    (hml : ∀ p ∈ ml, (∀ v ∈ p.head?, v ∈ A ∪ A₀) ∧ ∀ v ∈ p.getLast?, v ∈ B ∪ B₀)
    (hla : ∀ p ∈ la, (∀ v ∈ p.head?, v ∈ A ∪ A₀) ∧ ∀ v ∈ p.getLast?, v ∈ A ∪ A₀)
    (hlb : ∀ p ∈ lb, (∀ v ∈ p.head?, v ∈ B ∪ B₀) ∧ ∀ v ∈ p.getLast?, v ∈ B ∪ B₀)
    (hcross : (((ml ++ la ++ lb).map (crossings (A ∪ A₀) (B ∪ B₀))).sum : ℝ) ≤ √ε₀ * n / 2) :
    IsESC A A₀ B B₀ ε₀ n (ExcCand.ofLists ml la lb) := by
  have hp := ExcCand.ofLists_paths ml la lb hev
  have hverts : (ExcCand.ofLists ml la lb).verts = (ml ++ la ++ lb).flatten := by
    rw [ExcCand.verts, hp]
  refine ⟨hverts ▸ hnd, hp ▸ hne, hp ▸ hsub, ?_, hp ▸ hinner, hp ▸ hsingle, hp ▸ hni,
    fun j => forall_getD_head (fun p hp => (hml p hp).1) j,
    fun j => forall_getD_getLast (fun p hp => (hml p hp).2) j,
    fun j => forall_getD_head (fun p hp => (hml p hp).1) _,
    fun j => forall_getD_getLast (fun p hp => (hml p hp).2) _,
    fun k => forall_getD_head (fun p hp => (hla p hp).1) k,
    fun k => forall_getD_getLast (fun p hp => (hla p hp).2) k,
    fun k => forall_getD_head (fun p hp => (hlb p hp).1) k,
    fun k => forall_getD_getLast (fun p hp => (hlb p hp).2) k, ?_⟩
  · intro v hv
    obtain ⟨p, hp', hvp⟩ := hcov v hv
    rw [hverts]
    exact List.mem_flatten.mpr ⟨p, hp', hvp⟩
  · rw [ExcCand.eCross, hp]
    exact hcross

/-- A list of vertex-disjoint paths without repetitions has no repeated vertices. -/
theorem nodup_flatten_of_disjoint (L : List (List α)) (hL : L.Nodup)
    (h1 : ∀ l ∈ L, l.Nodup) (h2 : ∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → ∀ x ∈ l, x ∉ l') :
    L.flatten.Nodup := by
  rw [List.nodup_flatten]
  exact ⟨h1, hL.pairwise_of_forall_ne fun l hl l' hl' hne x hx hx' => h2 l hl l' hl' hne x hx hx'⟩

end OfLists

/-! ### Candidates of a matching class with cherries -/

section ClassCand

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The path `x w y` of the cherry `(w, x, y)`. -/
def cherryPath (ch : V × V × V) : List V := [ch.2.1, ch.1, ch.2.2]

/-- The vertices of a cherry. -/
def cherryVerts (ch : V × V × V) : Finset V := {ch.1, ch.2.1, ch.2.2}

/-- The vertices of a set of pairs. -/
def pairVerts (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

theorem mem_pairVerts {M : Finset (V × V)} {x : V} :
    x ∈ pairVerts M ↔ ∃ p ∈ M, x = p.1 ∨ x = p.2 := by
  simp only [pairVerts, mem_union, mem_image]
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, hp, Or.inl rfl⟩
    · exact ⟨p, hp, Or.inr rfl⟩
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

theorem mem_cherryVerts {ch : V × V × V} {x : V} :
    x ∈ cherryVerts ch ↔ x = ch.1 ∨ x = ch.2.1 ∨ x = ch.2.2 := by
  simp [cherryVerts]

/-- The vertices covered by `M` and `C`. -/
def coverSet (M : Finset (V × V)) (C : Finset (V × V × V)) : Finset V :=
  pairVerts M ∪ C.biUnion cherryVerts

/-- The hypotheses on a class: `M` is a matching of `A'B'`-pairs, `C` a set of cherries with
centres in `V₀` and ends in the clusters of the other side, all vertex-disjoint. -/
structure IsClassData (A A₀ B B₀ : Finset V) (M : Finset (V × V)) (C : Finset (V × V × V)) :
    Prop where
  parts : IsParts A A₀ B B₀
  pair : ∀ p ∈ M, p.1 ∈ A ∪ A₀ ∧ p.2 ∈ B ∪ B₀
  matching : ∀ p ∈ M, ∀ p' ∈ M, p ≠ p' → p.1 ≠ p'.1 ∧ p.2 ≠ p'.2
  centre : ∀ ch ∈ C, (ch.1 ∈ A₀ ∧ ch.2.1 ∈ B ∧ ch.2.2 ∈ B) ∨
    (ch.1 ∈ B₀ ∧ ch.2.1 ∈ A ∧ ch.2.2 ∈ A)
  ends_ne : ∀ ch ∈ C, ch.2.1 ≠ ch.2.2
  disj_M : ∀ ch ∈ C, ∀ x ∈ cherryVerts ch, x ∉ pairVerts M
  disj_C : ∀ ch ∈ C, ∀ ch' ∈ C, ch ≠ ch' → ∀ x ∈ cherryVerts ch, x ∉ cherryVerts ch'

/-- The `AB`-paths: the pairs of `M`. -/
def classAB (M : Finset (V × V)) : Finset (List V) := M.image fun p => [p.1, p.2]

/-- The `AA`-paths: cherries with centre in `B₀` and uncovered vertices of `A₀`. -/
def classAA (A₀ B₀ : Finset V) (M : Finset (V × V)) (C : Finset (V × V × V)) :
    Finset (List V) :=
  (C.filter fun ch => ch.1 ∈ B₀).image cherryPath ∪ (A₀ \ coverSet M C).image fun v => [v]

/-- The `BB`-paths: cherries with centre in `A₀` and uncovered vertices of `B₀`. -/
def classBB (A₀ B₀ : Finset V) (M : Finset (V × V)) (C : Finset (V × V × V)) :
    Finset (List V) :=
  (C.filter fun ch => ch.1 ∈ A₀).image cherryPath ∪ (B₀ \ coverSet M C).image fun v => [v]

/-- The candidate of the class `(M, C)`. -/
noncomputable def classCand (A₀ B₀ : Finset V) (M : Finset (V × V)) (C : Finset (V × V × V)) :
    ExcCand V :=
  ExcCand.ofLists (classAB M).toList (classAA A₀ B₀ M C).toList (classBB A₀ B₀ M C).toList

variable {A A₀ B B₀ : Finset V} {M : Finset (V × V)} {C : Finset (V × V × V)}

/-- The three kinds of paths. -/
theorem mem_class_paths (hD : IsClassData A A₀ B B₀ M C) {l : List V} :
    l ∈ (classAB M).toList ++ (classAA A₀ B₀ M C).toList ++ (classBB A₀ B₀ M C).toList ↔
      (∃ p ∈ M, l = [p.1, p.2]) ∨ (∃ ch ∈ C, l = cherryPath ch) ∨
        (∃ v ∈ (A₀ ∪ B₀) \ coverSet M C, l = [v]) := by
  rw [List.mem_append, List.mem_append, mem_toList, mem_toList, mem_toList]
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact Or.inl ⟨p, hp, rfl⟩
    · rcases mem_union.mp h with h | h
      · obtain ⟨ch, hch, rfl⟩ := mem_image.mp h
        exact Or.inr (Or.inl ⟨ch, (mem_filter.mp hch).1, rfl⟩)
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
        exact Or.inr (Or.inr ⟨v, mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1,
          (mem_sdiff.mp hv).2⟩, rfl⟩)
    · rcases mem_union.mp h with h | h
      · obtain ⟨ch, hch, rfl⟩ := mem_image.mp h
        exact Or.inr (Or.inl ⟨ch, (mem_filter.mp hch).1, rfl⟩)
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp h
        exact Or.inr (Or.inr ⟨v, mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hv).1,
          (mem_sdiff.mp hv).2⟩, rfl⟩)
  · rintro (⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact Or.inl (Or.inl (mem_image.mpr ⟨p, hp, rfl⟩))
    · rcases hD.centre ch hch with h | h
      · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨ch, mem_filter.mpr ⟨hch, h.1⟩, rfl⟩))
      · exact Or.inl (Or.inr (mem_union_left _
          (mem_image.mpr ⟨ch, mem_filter.mpr ⟨hch, h.1⟩, rfl⟩)))
    · rcases mem_union.mp (mem_sdiff.mp hv).1 with h | h
      · exact Or.inl (Or.inr (mem_union_right _
          (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨h, (mem_sdiff.mp hv).2⟩, rfl⟩)))
      · exact Or.inr (mem_union_right _
          (mem_image.mpr ⟨v, mem_sdiff.mpr ⟨h, (mem_sdiff.mp hv).2⟩, rfl⟩))

theorem IsClassData.ST (hD : IsClassData A A₀ B B₀ M C) : Disjoint (A ∪ A₀) (B ∪ B₀) :=
  hD.parts.ST

theorem IsClassData.centre_V₀ (hD : IsClassData A A₀ B B₀ M C) {ch : V × V × V} (hch : ch ∈ C) :
    ch.1 ∈ A₀ ∪ B₀ := by
  rcases hD.centre ch hch with h | h
  · exact mem_union_left _ h.1
  · exact mem_union_right _ h.1

theorem IsClassData.ends_notMem (hD : IsClassData A A₀ B B₀ M C) {ch : V × V × V}
    (hch : ch ∈ C) : ch.2.1 ∉ A₀ ∪ B₀ ∧ ch.2.2 ∉ A₀ ∪ B₀ := by
  have hP := hD.parts
  rcases hD.centre ch hch with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases mem_union.mp h with h' | h'
    · exact disjoint_left.mp hP.hA₀B h' h1
    · exact disjoint_left.mp hP.hBB₀ h1 h'
    · exact disjoint_left.mp hP.hA₀B h' h2
    · exact disjoint_left.mp hP.hBB₀ h2 h'
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases mem_union.mp h with h' | h'
    · exact disjoint_left.mp hP.hAA₀ h1 h'
    · exact disjoint_left.mp hP.hAB₀ h1 h'
    · exact disjoint_left.mp hP.hAA₀ h2 h'
    · exact disjoint_left.mp hP.hAB₀ h2 h'

theorem IsClassData.pair_ne (hD : IsClassData A A₀ B B₀ M C) {p : V × V} (hp : p ∈ M) :
    p.1 ≠ p.2 := fun h => disjoint_left.mp hD.ST (hD.pair p hp).1 (h ▸ (hD.pair p hp).2)

/-- Vertex-disjointness of the paths. -/
theorem class_paths_disjoint (hD : IsClassData A A₀ B B₀ M C) {l l' : List V}
    (hl : (∃ p ∈ M, l = [p.1, p.2]) ∨ (∃ ch ∈ C, l = cherryPath ch) ∨
      (∃ v ∈ (A₀ ∪ B₀) \ coverSet M C, l = [v]))
    (hl' : (∃ p ∈ M, l' = [p.1, p.2]) ∨ (∃ ch ∈ C, l' = cherryPath ch) ∨
      (∃ v ∈ (A₀ ∪ B₀) \ coverSet M C, l' = [v]))
    (hne : l ≠ l') : ∀ x ∈ l, x ∉ l' := by
  have hST := hD.ST
  have hpv : ∀ p ∈ M, ∀ x, (x = p.1 ∨ x = p.2) → x ∈ pairVerts M := fun p hp x hx =>
    mem_pairVerts.mpr ⟨p, hp, hx⟩
  have hcv : ∀ ch ∈ C, ∀ x, x ∈ cherryPath ch → x ∈ cherryVerts ch := by
    intro ch _ x hx
    simp only [cherryPath, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [mem_cherryVerts]; tauto
  have hcov1 : ∀ x ∈ pairVerts M, x ∈ coverSet M C := fun x hx => mem_union_left _ hx
  have hcov2 : ∀ ch ∈ C, ∀ x ∈ cherryVerts ch, x ∈ coverSet M C := fun ch hch x hx =>
    mem_union_right _ (mem_biUnion.mpr ⟨ch, hch, hx⟩)
  intro x hx hx'
  rcases hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨v, hv, rfl⟩ <;>
    rcases hl' with ⟨p', hp', rfl⟩ | ⟨ch', hch', rfl⟩ | ⟨v', hv', rfl⟩
  · have hpp : p ≠ p' := fun h => hne (by rw [h])
    obtain ⟨h1, h2⟩ := hD.matching p hp p' hp' hpp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    have a1 := hD.pair p hp
    have a2 := hD.pair p' hp'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact h1 h
    · exact disjoint_left.mp hST a1.1 (h ▸ a2.2)
    · exact disjoint_left.mp hST a2.1 (h ▸ a1.2)
    · exact h2 h
  · exact hD.disj_M ch' hch' x (hcv ch' hch' x hx') (hpv p hp x (by simpa using hx))
  · simp only [List.mem_singleton] at hx'
    subst hx'
    exact (mem_sdiff.mp hv').2 (hcov1 _ (hpv p hp _ (by simpa using hx)))
  · exact hD.disj_M ch hch x (hcv ch hch x hx) (hpv p' hp' x (by simpa using hx'))
  · have hcc : ch ≠ ch' := fun h => hne (by rw [h])
    exact hD.disj_C ch hch ch' hch' hcc x (hcv ch hch x hx) (hcv ch' hch' x hx')
  · simp only [List.mem_singleton] at hx'
    subst hx'
    exact (mem_sdiff.mp hv').2 (hcov2 ch hch _ (hcv ch hch _ hx))
  · simp only [List.mem_singleton] at hx
    subst hx
    exact (mem_sdiff.mp hv).2 (hcov1 _ (hpv p' hp' _ (by simpa using hx')))
  · simp only [List.mem_singleton] at hx
    subst hx
    exact (mem_sdiff.mp hv).2 (hcov2 ch' hch' _ (hcv ch' hch' _ hx'))
  · simp only [List.mem_singleton] at hx hx'
    exact hne (by rw [← hx, hx'])

theorem sum_union_le' {β : Type*} [DecidableEq β] (s t : Finset β) (f : β → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

theorem crossings_pair_le (S T : Finset V) (a b : V) : crossings S T [a, b] ≤ 1 := by
  simp only [crossings]; split_ifs <;> omega

theorem crossings_cherry_le (S T : Finset V) (ch : V × V × V) :
    crossings S T (cherryPath ch) ≤ 2 := by
  simp only [cherryPath, crossings]; split_ifs <;> omega

theorem card_classAB : #(classAB M) = #M :=
  card_image_of_injOn fun p _ p' _ h => by
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2

theorem classCand_paths (hev : Even #M) :
    (classCand A₀ B₀ M C).paths =
      (classAB M).toList ++ (classAA A₀ B₀ M C).toList ++ (classBB A₀ B₀ M C).toList := by
  apply ExcCand.ofLists_paths
  rw [length_toList, card_classAB]
  exact hev

/-- **The candidate of a class.** If `(M, C)` is class data with `|M|` even, then `classCand M C`
is an exceptional system candidate with parameter `ε₀` as soon as `|M| + 2|C| ≤ √ε₀ n / 2`. -/
theorem isESC_classCand (hD : IsClassData A A₀ B B₀ M C) (hev : Even #M) {ε₀ : ℝ} {n : ℕ}
    (hcross : ((#M + 2 * #C : ℕ) : ℝ) ≤ √ε₀ * n / 2) :
    IsESC A A₀ B B₀ ε₀ n (classCand A₀ B₀ M C) := by
  have hP := hD.parts
  have hST := hD.ST
  set L := (classAB M).toList ++ (classAA A₀ B₀ M C).toList ++ (classBB A₀ B₀ M C).toList
    with hLdef
  have hmem : ∀ l, l ∈ L ↔ ((∃ p ∈ M, l = [p.1, p.2]) ∨ (∃ ch ∈ C, l = cherryPath ch) ∨
      (∃ v ∈ (A₀ ∪ B₀) \ coverSet M C, l = [v])) := fun l => mem_class_paths hD
  have hAAside : ∀ l ∈ classAA A₀ B₀ M C, (∀ v ∈ l.head?, v ∈ A ∪ A₀) ∧
      ∀ v ∈ l.getLast?, v ∈ A ∪ A₀ := by
    intro l hl
    simp only [classAA, mem_union, mem_image, mem_filter, mem_sdiff] at hl
    rcases hl with ⟨ch, ⟨hch, hB₀⟩, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩
    · rcases hD.centre ch hch with h | h
      · exact absurd hB₀ (disjoint_left.mp hP.hA₀B₀ h.1)
      · simp only [cherryPath, List.head?_cons, Option.mem_def, Option.some.injEq,
          List.getLast?_cons_cons, List.getLast?_singleton]
        exact ⟨fun v hv => hv ▸ mem_union_left _ h.2.1,
          fun v hv => hv ▸ mem_union_left _ h.2.2⟩
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.getLast?_singleton]
      exact ⟨fun w hw => hw ▸ mem_union_right _ hv, fun w hw => hw ▸ mem_union_right _ hv⟩
  have hBBside : ∀ l ∈ classBB A₀ B₀ M C, (∀ v ∈ l.head?, v ∈ B ∪ B₀) ∧
      ∀ v ∈ l.getLast?, v ∈ B ∪ B₀ := by
    intro l hl
    simp only [classBB, mem_union, mem_image, mem_filter, mem_sdiff] at hl
    rcases hl with ⟨ch, ⟨hch, hA₀⟩, rfl⟩ | ⟨v, ⟨hv, -⟩, rfl⟩
    · rcases hD.centre ch hch with h | h
      · simp only [cherryPath, List.head?_cons, Option.mem_def, Option.some.injEq,
          List.getLast?_cons_cons, List.getLast?_singleton]
        exact ⟨fun v hv => hv ▸ mem_union_left _ h.2.1,
          fun v hv => hv ▸ mem_union_left _ h.2.2⟩
      · exact absurd h.1 (disjoint_left.mp hP.hA₀B₀ hA₀)
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.getLast?_singleton]
      exact ⟨fun w hw => hw ▸ mem_union_right _ hv, fun w hw => hw ▸ mem_union_right _ hv⟩
  have hABlen : ∀ l ∈ classAB M, l.length = 2 := by
    intro l hl
    obtain ⟨p, -, rfl⟩ := mem_image.mp hl
    rfl
  have hAAlen : ∀ l ∈ classAA A₀ B₀ M C, l.length ≠ 2 := by
    intro l hl
    simp only [classAA, mem_union, mem_image] at hl
    rcases hl with ⟨ch, -, rfl⟩ | ⟨v, -, rfl⟩ <;> simp [cherryPath]
  have hBBlen : ∀ l ∈ classBB A₀ B₀ M C, l.length ≠ 2 := by
    intro l hl
    simp only [classBB, mem_union, mem_image] at hl
    rcases hl with ⟨ch, -, rfl⟩ | ⟨v, -, rfl⟩ <;> simp [cherryPath]
  have hne : ∀ l ∈ L, l ≠ [] := by
    intro l hl
    rcases (hmem l).mp hl with ⟨p, -, rfl⟩ | ⟨ch, -, rfl⟩ | ⟨v, -, rfl⟩ <;> simp [cherryPath]
  -- no repeated vertices
  have hnd : L.flatten.Nodup := by
    refine nodup_flatten_of_disjoint L ?_ ?_ ?_
    · rw [hLdef, List.nodup_append, List.nodup_append]
      refine ⟨⟨nodup_toList _, nodup_toList _, ?_⟩, nodup_toList _, ?_⟩
      · intro l h1 l' h2 hll
        subst hll
        exact hAAlen l (mem_toList.mp h2) (hABlen l (mem_toList.mp h1))
      · intro l h1 l' h2 hll
        subst hll
        rw [List.mem_append] at h1
        rcases h1 with h1 | h1
        · exact hBBlen l (mem_toList.mp h2) (hABlen l (mem_toList.mp h1))
        · obtain ⟨u, t, hu⟩ := List.ne_nil_iff_exists_cons.mp (hne l (by
            rw [hLdef]; exact List.mem_append_left _ (List.mem_append_right _ h1)))
          have h3 := (hAAside l (mem_toList.mp h1)).1 u (by rw [hu]; rfl)
          have h4 := (hBBside l (mem_toList.mp h2)).1 u (by rw [hu]; rfl)
          exact disjoint_left.mp hST h3 h4
    · intro l hl
      rcases (hmem l).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨v, -, rfl⟩
      · simp [hD.pair_ne hp]
      · have hc := hD.ends_notMem hch
        have hw := hD.centre_V₀ hch
        have hne := hD.ends_ne ch hch
        have h1 : ch.2.1 ≠ ch.1 := fun h => hc.1 (h ▸ hw)
        have h2 : ch.1 ≠ ch.2.2 := fun h => hc.2 (h ▸ hw)
        simp [cherryPath, h1, h2, hne]
      · simp
    · intro l hl l' hl' hll
      exact class_paths_disjoint hD ((hmem l).mp hl) ((hmem l').mp hl') hll
  -- the sum of the crossings
  have hcr : ((L.map (crossings (A ∪ A₀) (B ∪ B₀))).sum) ≤ #M + 2 * #C := by
    simp only [hLdef, List.map_append, List.sum_append, sum_map_toList]
    have h1 : (classAB M).sum (crossings (A ∪ A₀) (B ∪ B₀)) ≤ #M := by
      rw [← card_classAB (M := M)]
      have := sum_le_card_nsmul (classAB M) (crossings (A ∪ A₀) (B ∪ B₀)) 1 (fun l hl => by
        obtain ⟨p, -, rfl⟩ := mem_image.mp hl
        exact crossings_pair_le _ _ _ _)
      simpa using this
    have hsing : ∀ X : Finset V,
        (X.image (fun v => [v])).sum (crossings (A ∪ A₀) (B ∪ B₀)) = 0 := by
      intro X
      refine sum_eq_zero fun l hl => ?_
      obtain ⟨v, -, rfl⟩ := mem_image.mp hl
      rfl
    have hch : ∀ Y : Finset (V × V × V),
        (Y.image cherryPath).sum (crossings (A ∪ A₀) (B ∪ B₀)) ≤ 2 * #Y := by
      intro Y
      have := sum_le_card_nsmul (Y.image cherryPath) (crossings (A ∪ A₀) (B ∪ B₀)) 2
        (fun l hl => by
          obtain ⟨ch, -, rfl⟩ := mem_image.mp hl
          exact crossings_cherry_le _ _ _)
      simp only [smul_eq_mul] at this
      have h' := card_image_le (s := Y) (f := cherryPath)
      nlinarith
    have h2 : (classAA A₀ B₀ M C).sum (crossings (A ∪ A₀) (B ∪ B₀)) ≤
        2 * #(C.filter fun ch => ch.1 ∈ B₀) := by
      have h5 := sum_union_le' ((C.filter fun ch => ch.1 ∈ B₀).image cherryPath)
        ((A₀ \ coverSet M C).image fun v => [v]) (crossings (A ∪ A₀) (B ∪ B₀))
      have h6 := hch (C.filter fun ch => ch.1 ∈ B₀)
      have h7 := hsing (A₀ \ coverSet M C)
      calc (classAA A₀ B₀ M C).sum (crossings (A ∪ A₀) (B ∪ B₀))
          ≤ ((C.filter fun ch => ch.1 ∈ B₀).image cherryPath).sum (crossings (A ∪ A₀) (B ∪ B₀)) +
            (((A₀ \ coverSet M C).image fun v => [v])).sum (crossings (A ∪ A₀) (B ∪ B₀)) := h5
        _ ≤ _ := by rw [h7]; simpa using h6
    have h3 : (classBB A₀ B₀ M C).sum (crossings (A ∪ A₀) (B ∪ B₀)) ≤
        2 * #(C.filter fun ch => ch.1 ∈ A₀) := by
      have h5 := sum_union_le' ((C.filter fun ch => ch.1 ∈ A₀).image cherryPath)
        ((B₀ \ coverSet M C).image fun v => [v]) (crossings (A ∪ A₀) (B ∪ B₀))
      have h6 := hch (C.filter fun ch => ch.1 ∈ A₀)
      have h7 := hsing (B₀ \ coverSet M C)
      calc (classBB A₀ B₀ M C).sum (crossings (A ∪ A₀) (B ∪ B₀))
          ≤ ((C.filter fun ch => ch.1 ∈ A₀).image cherryPath).sum (crossings (A ∪ A₀) (B ∪ B₀)) +
            (((B₀ \ coverSet M C).image fun v => [v])).sum (crossings (A ∪ A₀) (B ∪ B₀)) := h5
        _ ≤ _ := by rw [h7]; simpa using h6
    have h4 : #(C.filter fun ch => ch.1 ∈ B₀) + #(C.filter fun ch => ch.1 ∈ A₀) ≤ #C := by
      rw [← card_union_of_disjoint (disjoint_filter.mpr fun ch _ h1 h2 =>
        disjoint_left.mp hP.hA₀B₀ h2 h1)]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    omega
  refine isESC_ofLists _ _ _ ?_ hnd hne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [length_toList, card_classAB]; exact hev
  · intro l hl v hv
    rcases (hmem l).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨w, hw, rfl⟩
    · have := hD.pair p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact mem_union_left _ this.1
      · exact mem_union_right _ this.2
    · have hw := hD.centre_V₀ hch
      simp only [cherryPath, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hD.centre ch hch with h | h <;> rcases hv with rfl | rfl | rfl <;> simp_all
    · simp only [List.mem_singleton] at hv
      subst hv
      rcases mem_union.mp (mem_sdiff.mp hw).1 with h | h <;> simp [h]
  · intro v hv
    by_cases hc : v ∈ coverSet M C
    · rcases mem_union.mp hc with h | h
      · obtain ⟨p, hp, hvp⟩ := mem_pairVerts.mp h
        refine ⟨[p.1, p.2], (hmem _).mpr (Or.inl ⟨p, hp, rfl⟩), ?_⟩
        rcases hvp with rfl | rfl <;> simp
      · obtain ⟨ch, hch, hvc⟩ := mem_biUnion.mp h
        refine ⟨cherryPath ch, (hmem _).mpr (Or.inr (Or.inl ⟨ch, hch, rfl⟩)), ?_⟩
        rw [mem_cherryVerts] at hvc
        simp only [cherryPath, List.mem_cons, List.not_mem_nil, or_false]
        tauto
    · exact ⟨[v], (hmem _).mpr (Or.inr (Or.inr ⟨v, mem_sdiff.mpr ⟨hv, hc⟩, rfl⟩)), by simp⟩
  · intro l hl v hv
    rcases (hmem l).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨w, hw, rfl⟩
    · simp at hv
    · simp only [cherryPath, List.tail_cons, List.dropLast_cons₂, List.dropLast_singleton,
        List.mem_singleton] at hv
      exact hv ▸ hD.centre_V₀ hch
    · simp at hv
  · intro l hl v hlv
    rcases (hmem l).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨w, hw, rfl⟩
    · simp at hlv
    · simp [cherryPath] at hlv
    · simp only [List.cons.injEq, and_true] at hlv
      exact hlv ▸ (mem_sdiff.mp hw).1
  · intro l hl
    rcases (hmem l).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨w, hw, rfl⟩
    · have := hD.pair p hp
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨fun h => disjoint_left.mp hST (mem_union_left _ h.2) this.2,
        fun h => disjoint_left.mp hST this.1 (mem_union_left _ h.1)⟩
    · have hw := hD.centre_V₀ hch
      have hwA : ch.1 ∉ A := fun h => (mem_union.mp hw).elim
        (fun h' => disjoint_left.mp hP.hAA₀ h h') (fun h' => disjoint_left.mp hP.hAB₀ h h')
      have hwB : ch.1 ∉ B := fun h => (mem_union.mp hw).elim
        (fun h' => disjoint_left.mp hP.hA₀B h' h) (fun h' => disjoint_left.mp hP.hBB₀ h h')
      simp only [cherryPath, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨⟨fun h => hwA h.2, fun h => hwB h.2⟩, fun h => hwA h.1, fun h => hwB h.1⟩
    · exact List.isChain_singleton _
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.mp (mem_toList.mp hl)
    have := hD.pair p hp
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton]
    exact ⟨fun v hv => hv ▸ this.1, fun v hv => hv ▸ this.2⟩
  · intro l hl; exact hAAside l (mem_toList.mp hl)
  · intro l hl; exact hBBside l (mem_toList.mp hl)
  · refine le_trans ?_ hcross
    exact_mod_cast hcr

/-- The edges of the candidate of a class. -/
theorem mem_classCand_edges (hD : IsClassData A A₀ B B₀ M C) (hev : Even #M) {e : Sym2 V} :
    (∃ l ∈ (classCand A₀ B₀ M C).paths, e ∈ pathEdges l) ↔
      (∃ p ∈ M, e = s(p.1, p.2)) ∨ ∃ ch ∈ C, e = s(ch.2.1, ch.1) ∨ e = s(ch.1, ch.2.2) := by
  rw [classCand_paths hev]
  constructor
  · rintro ⟨l, hl, he⟩
    rcases (mem_class_paths hD).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨v, -, rfl⟩
    · simp only [pathEdges, List.mem_singleton] at he
      exact Or.inl ⟨p, hp, he⟩
    · simp only [cherryPath, pathEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      exact Or.inr ⟨ch, hch, he⟩
    · simp [pathEdges] at he
  · rintro (⟨p, hp, rfl⟩ | ⟨ch, hch, he⟩)
    · exact ⟨[p.1, p.2], (mem_class_paths hD).mpr (Or.inl ⟨p, hp, rfl⟩), by simp [pathEdges]⟩
    · refine ⟨cherryPath ch, (mem_class_paths hD).mpr (Or.inr (Or.inl ⟨ch, hch, rfl⟩)), ?_⟩
      simp only [cherryPath, pathEdges, List.mem_cons, List.not_mem_nil, or_false]
      exact he

/-- The paths of the candidate of a class follow any relation containing its edges. -/
theorem classCand_isChain (hD : IsClassData A A₀ B B₀ M C) (hev : Even #M) {R : V → V → Prop}
    (hM : ∀ p ∈ M, R p.1 p.2) (hC : ∀ ch ∈ C, R ch.2.1 ch.1 ∧ R ch.1 ch.2.2) :
    ∀ l ∈ (classCand A₀ B₀ M C).paths, l.IsChain R := by
  rw [classCand_paths hev]
  intro l hl
  rcases (mem_class_paths hD).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨v, -, rfl⟩
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; exact hM p hp
  · simp only [cherryPath, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact hC ch hch
  · exact List.isChain_singleton _

/-- The vertices of the candidate of a class. -/
theorem mem_classCand_verts (hD : IsClassData A A₀ B B₀ M C) (hev : Even #M) {v : V}
    (hv : v ∈ (classCand A₀ B₀ M C).verts) :
    v ∈ A₀ ∪ B₀ ∨ v ∈ pairVerts M ∨ ∃ ch ∈ C, v ∈ cherryVerts ch := by
  rw [ExcCand.verts, classCand_paths hev] at hv
  obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hv
  rcases (mem_class_paths hD).mp hl with ⟨p, hp, rfl⟩ | ⟨ch, hch, rfl⟩ | ⟨w, hw, rfl⟩
  · exact Or.inr (Or.inl (mem_pairVerts.mpr ⟨p, hp, by simpa using hvl⟩))
  · refine Or.inr (Or.inr ⟨ch, hch, ?_⟩)
    rw [mem_cherryVerts]
    simp only [cherryPath, List.mem_cons, List.not_mem_nil, or_false] at hvl
    tauto
  · simp only [List.mem_singleton] at hvl
    exact Or.inl (hvl ▸ (mem_sdiff.mp hw).1)

theorem classCand_ℓ (hev : Even #M) : 2 * (classCand A₀ B₀ M C).ℓ = #M := by
  rw [classCand, ExcCand.ofLists_ℓ, length_toList, card_classAB]
  obtain ⟨k, hk⟩ := hev
  omega

end ClassCand

end CKLOT
