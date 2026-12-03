/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CyclicList
public import CKLOTTwoCliques.TwoCliques.Framework
public import OverfullWork.RobustHamiltonDecomposition

/-!
# Exceptional systems (CKLOT, §2.3)

Let `A, A₀, B, B₀` partition the vertex set and `V₀ = A₀ ∪ B₀`. An exceptional system `J` is a
path system covering `V₀` whose non-trivial paths have both endpoints in `A ∪ B` and all interior
vertices in `V₀` ((EC1), (EC2)), with no edge inside `A` or inside `B` (EC3). We record `J` by its
non-trivial paths (`ExcSys`):

* `2ℓ` paths from `A` to `B`, enumerated as `x₁y₁, …, x_{2ℓ}y_{2ℓ}` in the memoir; here
  `x_{2j+1}y_{2j+1}` is `pa j` and `x_{2j+2}y_{2j+2}` is `pb j` (`j < ℓ`);
* paths `aa k` with both endpoints in `A` and paths `bb k` with both endpoints in `B`.

`J` is a Hamilton exceptional system if `ℓ > 0` and a matching exceptional system if it has no
`A'B'`-edge. The fictive edges are `J*_A = {x_{2i-1}x_{2i}} ∪ J*_{AB}[A]` and
`J*_B = {y_{2i}y_{2i+1}} ∪ J*_{AB}[B]`, ordered and oriented as in §5.3 of the memoir (`starA`,
`starB`). A Hamilton cycle on `A` consistent with `J*_A` is recorded by its segments between
consecutive fictive edges (`IsConsistentCycle`, see `IsSeg`).

* `exists_hamiltonCycle_of_consistent` (Proposition 2.3.1(i)): if `J` is a Hamilton exceptional
  system and `C_A`, `C_B` are consistent with `J*_A`, `J*_B`, then `C_A + C_B - J* + J` is a
  Hamilton cycle on `A ∪ B ∪ V₀`.
-/

@[expose] public section

namespace CKLOT

open List Finset

variable {α : Type*}

/-- A path of an exceptional system: endpoints `src`, `tgt` and interior `inner`. -/
structure JPath (α : Type*) where
  src : α
  inner : List α
  tgt : α

/-- The vertices of a path, in order. -/
def JPath.toList (p : JPath α) : List α := p.src :: (p.inner ++ [p.tgt])

/-- The non-trivial paths of an exceptional system (see the module docstring). -/
structure ExcSys (α : Type*) where
  ℓ : ℕ
  pa : Fin ℓ → JPath α
  pb : Fin ℓ → JPath α
  na : ℕ
  aa : Fin na → JPath α
  nb : ℕ
  bb : Fin nb → JPath α

namespace ExcSys

variable (J : ExcSys α)

/-- All non-trivial paths. -/
def paths : List (JPath α) := ofFn J.pa ++ ofFn J.pb ++ ofFn J.aa ++ ofFn J.bb

/-- The vertices of the non-trivial paths. -/
def verts : List α := (J.paths.map JPath.toList).flatten

/-- The interior vertices of all paths. -/
def inners : List α := (J.paths.map JPath.inner).flatten

/-- The ordered directed fictive matching `J*_{A,dir}`: `x_{2j+1} → x_{2j+2}` for `j < ℓ`, then the
`AA`-paths, each replaced by an edge between its endpoints. -/
def starA : Fin (J.ℓ + J.na) → α × α :=
  Fin.append (fun j => ((J.pa j).src, (J.pb j).src)) (fun k => ((J.aa k).src, (J.aa k).tgt))

/-- The ordered directed fictive matching `J*_{B,dir}`: `y_{2j+2} → y_{2j+3}` for `j < ℓ` (indices
modulo `2ℓ`), then the `BB`-paths. -/
def starB : Fin (J.ℓ + J.nb) → α × α :=
  Fin.append (fun j => ((J.pb j).tgt, (J.pa (finRotate J.ℓ j)).tgt))
    (fun k => ((J.bb k).src, (J.bb k).tgt))

theorem mem_paths_pa (j : Fin J.ℓ) : J.pa j ∈ J.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))

theorem mem_paths_pb (j : Fin J.ℓ) : J.pb j ∈ J.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem mem_paths_aa (k : Fin J.na) : J.aa k ∈ J.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨k, rfl⟩)

theorem mem_paths_bb (k : Fin J.nb) : J.bb k ∈ J.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inr ⟨k, rfl⟩

theorem count_inners [DecidableEq α] (a : α) :
    J.inners.count a = (ofFn fun j => (J.pa j).inner).flatten.count a +
      (ofFn fun j => (J.pb j).inner).flatten.count a +
      (ofFn fun k => (J.aa k).inner).flatten.count a +
      (ofFn fun k => (J.bb k).inner).flatten.count a := by
  simp only [inners, paths, List.map_append, List.map_ofFn, List.flatten_append,
    List.count_append]
  rfl

theorem inners_nodup (h : J.verts.Nodup) : J.inners.Nodup := by
  unfold verts at h
  unfold inners
  rw [List.nodup_flatten] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    have := h1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact ((this.of_cons).sublist (List.sublist_append_left _ _))
  · rw [List.pairwise_map] at h2 ⊢
    refine h2.imp fun {p q} hpq => ?_
    intro x hx hy
    exact hpq (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      (List.mem_cons_of_mem _ (List.mem_append_left _ hy))

end ExcSys

/-- `J` is an exceptional cover with respect to the partition `A, A₀, B, B₀` (conditions (EC1)–(EC3)
of the memoir, with the `AB`-paths enumerated in pairs). -/
structure IsExcCover [DecidableEq α] (A A₀ B B₀ : Finset α) (J : ExcSys α) : Prop where
  nodup : J.verts.Nodup
  inner_mem : ∀ p ∈ J.paths, ∀ v ∈ p.inner, v ∈ A₀ ∪ B₀
  cover : ∀ v ∈ A₀ ∪ B₀, ∃ p ∈ J.paths, v ∈ p.inner
  pa_src : ∀ j, (J.pa j).src ∈ A
  pa_tgt : ∀ j, (J.pa j).tgt ∈ B
  pb_src : ∀ j, (J.pb j).src ∈ A
  pb_tgt : ∀ j, (J.pb j).tgt ∈ B
  aa_src : ∀ k, (J.aa k).src ∈ A
  aa_tgt : ∀ k, (J.aa k).tgt ∈ A
  aa_inner : ∀ k, (J.aa k).inner ≠ []
  bb_src : ∀ k, (J.bb k).src ∈ B
  bb_tgt : ∀ k, (J.bb k).tgt ∈ B
  bb_inner : ∀ k, (J.bb k).inner ≠ []

/-- A Hamilton exceptional system (HES): the number `2ℓ` of `AB`-paths is positive, and at most
`√ε₀ n` (ES3). -/
structure IsHES [DecidableEq α] (A A₀ B B₀ : Finset α) (ε₀ : ℝ) (n : ℕ) (J : ExcSys α) : Prop
    extends IsExcCover A A₀ B B₀ J where
  pos : 0 < J.ℓ
  es3 : ((2 * J.ℓ : ℕ) : ℝ) ≤ √ε₀ * n

/-- A matching exceptional system (MES): there are no `A'B'`-edges, i.e. no `AB`-paths, the
`AA`-paths run through `A₀` and the `BB`-paths through `B₀`. -/
structure IsMES [DecidableEq α] (A A₀ B B₀ : Finset α) (J : ExcSys α) : Prop
    extends IsExcCover A A₀ B B₀ J where
  no_ab : J.ℓ = 0
  aa_inner_mem : ∀ k, ∀ v ∈ (J.aa k).inner, v ∈ A₀
  bb_inner_mem : ∀ k, ∀ v ∈ (J.bb k).inner, v ∈ B₀

/-- A Hamilton cycle on `S` consistent with the ordered directed matching `M` of fictive edges,
recorded by its segments `Q` between consecutive fictive edges; its real edges follow `R`. -/
structure IsConsistentCycle (R : α → α → Prop) (S : Finset α) {k : ℕ} (M : Fin k → α × α)
    (Q : Fin k → List α) : Prop where
  seg : IsSeg R M Q
  nodup : (ofFn Q).flatten.Nodup
  mem : ∀ v, v ∈ (ofFn Q).flatten ↔ v ∈ S

/-- **Proposition 2.3.1(i).** Let `J` be a Hamilton exceptional system (an exceptional cover with
`ℓ > 0`), whose paths follow `Rj`. Let `C_A` be a Hamilton cycle on `A` consistent with `J*_A` and
`C_B` one on `B` consistent with `J*_B`, with real edges following `R`. Then
`C_A + C_B - J* + J` is a Hamilton cycle on `A ∪ B ∪ V₀`: a cyclic list without repetitions,
covering exactly `A ∪ B ∪ A₀ ∪ B₀`, whose consecutive vertices are joined by real edges of `C_A`
or `C_B` or by edges of `J`. -/
theorem exists_hamiltonCycle_of_consistent [DecidableEq α] {A A₀ B B₀ : Finset α}
    (hAB : Disjoint A B) (hA : Disjoint A (A₀ ∪ B₀)) (hB : Disjoint B (A₀ ∪ B₀))
    {J : ExcSys α} (hJ : IsExcCover A A₀ B B₀ J) (hℓ : 0 < J.ℓ)
    {R Rj : α → α → Prop} (hR : ∀ a b, R a b → R b a) (hRj : ∀ a b, Rj a b → Rj b a)
    (hlink : ∀ p ∈ J.paths, Link Rj p.src p.inner p.tgt)
    {Q : Fin (J.ℓ + J.na) → List α} (hQ : IsConsistentCycle R A J.starA Q)
    {P : Fin (J.ℓ + J.nb) → List α} (hP : IsConsistentCycle R B J.starB P) :
    ∃ T : List α, T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
      CycChain (fun u v => R u v ∨ Rj u v) T := by
  set R' : α → α → Prop := fun u v => R u v ∨ Rj u v with hR'def
  have hR' : ∀ u v, R' u v → R' v u := fun u v h =>
    h.elim (fun h => Or.inl (hR u v h)) (fun h => Or.inr (hRj u v h))
  have hl : ∀ p ∈ J.paths, Link R' p.src p.inner p.tgt := fun p hp =>
    (hlink p hp).mono fun a b h => Or.inr h
  -- contract the `AA`-edges of `C_A` and the `BB`-edges of `C_B`
  obtain ⟨QA, hQA, hcA⟩ := IsSeg.contract hℓ (fun j => ((J.pa j).src, (J.pb j).src)) J.na
    (fun k => ((J.aa k).src, (J.aa k).tgt)) (fun k => (J.aa k).inner) J.starA Q
    (fun j => by simp [ExcSys.starA]) (fun k => by simp [ExcSys.starA])
    (hQ.seg.mono fun a b h => Or.inl h) (fun k => hl _ (J.mem_paths_aa k))
  obtain ⟨PB, hPB, hcB⟩ := IsSeg.contract hℓ
    (fun j => ((J.pb j).tgt, (J.pa (finRotate J.ℓ j)).tgt)) J.nb
    (fun k => ((J.bb k).src, (J.bb k).tgt)) (fun k => (J.bb k).inner) J.starB P
    (fun j => by simp [ExcSys.starB]) (fun k => by simp [ExcSys.starB])
    (hP.seg.mono fun a b h => Or.inl h) (fun k => hl _ (J.mem_paths_bb k))
  -- merge along the `AB`-paths
  obtain ⟨hchain, hcount⟩ := cross_merge hR' QA PB (fun j => (J.pa j).inner)
    (fun j => (J.pb j).inner) (fun j => (J.pa j).src) (fun j => (J.pa j).tgt)
    (fun j => (J.pb j).src) (fun j => (J.pb j).tgt) (fun j => hQA j) (fun j => hPB j)
    (fun j => hl _ (J.mem_paths_pa j)) (fun j => hl _ (J.mem_paths_pb j))
  refine ⟨_, ?_, ?_, hchain⟩
  · -- counting
    have key : ∀ a, (List.ofFn fun j => QA j ++ (J.pa (finRotate J.ℓ j)).inner ++ PB j ++
        ((J.pb (finRotate J.ℓ j)).inner).reverse).flatten.count a =
        (ofFn Q).flatten.count a + (ofFn P).flatten.count a + J.inners.count a := by
      intro a
      rw [hcount a, hcA a, hcB a, J.count_inners a]
      omega
    have hin := J.inners_nodup hJ.nodup
    rw [List.nodup_iff_count_le_one]
    intro a
    rw [key a]
    by_cases ha : a ∈ A₀ ∪ B₀
    · have h1 : (ofFn Q).flatten.count a = 0 := List.count_eq_zero.mpr fun h =>
        Finset.disjoint_left.mp hA ((hQ.mem a).mp h) ha
      have h2 : (ofFn P).flatten.count a = 0 := List.count_eq_zero.mpr fun h =>
        Finset.disjoint_left.mp hB ((hP.mem a).mp h) ha
      rw [h1, h2]
      have := List.nodup_iff_count_le_one.mp hin a
      omega
    · have h3 : J.inners.count a = 0 := List.count_eq_zero.mpr fun h => by
        obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
        exact ha (hJ.inner_mem p hp a hal)
      have hq := List.nodup_iff_count_le_one.mp hQ.nodup a
      have hp := List.nodup_iff_count_le_one.mp hP.nodup a
      by_cases hqa : a ∈ (ofFn Q).flatten
      · have : (ofFn P).flatten.count a = 0 := List.count_eq_zero.mpr fun h =>
          Finset.disjoint_left.mp hAB ((hQ.mem a).mp hqa) ((hP.mem a).mp h)
        omega
      · rw [List.count_eq_zero.mpr hqa]
        omega
  · intro v
    have key : ∀ a, (List.ofFn fun j => QA j ++ (J.pa (finRotate J.ℓ j)).inner ++ PB j ++
        ((J.pb (finRotate J.ℓ j)).inner).reverse).flatten.count a =
        (ofFn Q).flatten.count a + (ofFn P).flatten.count a + J.inners.count a := by
      intro a
      rw [hcount a, hcA a, hcB a, J.count_inners a]
      omega
    rw [← List.count_pos_iff, key v]
    simp only [Finset.mem_union]
    constructor
    · intro h
      rcases Nat.lt_or_ge 0 ((ofFn Q).flatten.count v) with h1 | h1
      · exact Or.inl (Or.inl ((hQ.mem v).mp (List.count_pos_iff.mp h1)))
      rcases Nat.lt_or_ge 0 ((ofFn P).flatten.count v) with h2 | h2
      · exact Or.inl (Or.inr ((hP.mem v).mp (List.count_pos_iff.mp h2)))
      have h3 : 0 < J.inners.count v := by omega
      obtain ⟨l, hl, hal⟩ := List.mem_flatten.mp (List.count_pos_iff.mp h3)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact Or.inr (Finset.mem_union.mp (hJ.inner_mem p hp v hal))
    · rintro ((h | h) | h)
      · have := List.count_pos_iff.mpr ((hQ.mem v).mpr h); omega
      · have := List.count_pos_iff.mpr ((hP.mem v).mpr h); omega
      · obtain ⟨p, hp, hvp⟩ := hJ.cover v (Finset.mem_union.mpr h)
        have : 0 < J.inners.count v := List.count_pos_iff.mpr
          (List.mem_flatten.mpr ⟨p.inner, List.mem_map.mpr ⟨p, hp, rfl⟩, hvp⟩)
        omega

end CKLOT
