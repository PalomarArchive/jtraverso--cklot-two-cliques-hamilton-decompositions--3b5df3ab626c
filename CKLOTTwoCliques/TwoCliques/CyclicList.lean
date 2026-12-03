/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cyclic lists, segments and fictive edges

Hamilton cycles are cyclic lists of vertices (as `HasSpanningCycle` in PALOMAR-2026-11-22-000032).
Cycles with fictive edges (CKLOT, §2.3) are described by their *segments*: if a cycle contains the
ordered directed matching `M = (f₀, …, f_{k-1})` of fictive edges and visits them in this order,
then removing the fictive edges leaves `k` paths `Q₀, …, Q_{k-1}`, where `Q j` starts at the head
of `f_j` and ends at the tail of `f_{j+1}` (`IsSeg`).

* `CycChain R L`: consecutive entries of `L`, and its last and first entry, are `R`-related.
* `Link R u ι v`: `u, ι, v` is an `R`-path from `u` to `v` with interior `ι`.
* `cycChain_flatten`, `cycChain_ofFn`: gluing blocks into a cyclic list.
* `IsSeg.contract`: replacing the trailing fictive edges of a segmentation by real paths.
* `cross_merge`: the combinatorial core of Proposition 2.3.1 (merging a cycle on `A` and a cycle
  on `B` along `2ℓ` paths between them).
-/

@[expose] public section

namespace CKLOT

open List Finset

variable {α : Type*} {R : α → α → Prop}

/-- `L`, read cyclically, follows `R`: consecutive entries and the pair (last, first) are
`R`-related. -/
def CycChain (R : α → α → Prop) (L : List α) : Prop := (L ++ L.take 1).IsChain R

/-- `u, ι, v` is an `R`-path from `u` to `v` with interior `ι`. -/
def Link (R : α → α → Prop) (u : α) (ι : List α) (v : α) : Prop := (u :: (ι ++ [v])).IsChain R

theorem Link.mono {R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) {u v : α} {ι : List α}
    (hl : Link R u ι v) : Link R' u ι v := hl.imp fun a b => h a b

theorem Link.reverse (hR : ∀ a b, R a b → R b a) {u v : α} {ι : List α} (h : Link R u ι v) :
    Link R v ι.reverse u := by
  have h' : (u :: (ι ++ [v])).reverse.IsChain R :=
    List.isChain_reverse.mpr (h.imp fun a b hab => hR a b hab)
  simpa [Link, List.reverse_append] using h'

/-- Two chains sharing an endpoint glue together. -/
theorem isChain_glue {l₁ l₂ : List α} {a : α} (h₁ : (l₁ ++ [a]).IsChain R)
    (h₂ : (a :: l₂).IsChain R) : (l₁ ++ a :: l₂).IsChain R := by
  rw [List.isChain_append] at h₁ ⊢
  exact ⟨h₁.1, h₂, by simpa using h₁.2.2⟩

/-- Appending the interior of a path that starts at the last entry. -/
theorem isChain_append_link {x ι : List α} {u v : α} (hx : x.IsChain R)
    (hxu : x.getLast? = some u) (h : Link R u ι v) : (x ++ ι).IsChain R := by
  obtain ⟨x', rfl⟩ := List.getLast?_eq_some_iff.mp hxu
  have h' : ((u :: ι) ++ [v]).IsChain R := by simpa [Link] using h
  have hu : (u :: ι).IsChain R := (List.isChain_append.mp h').1
  simpa using isChain_glue hx hu

/-- The last entry of `x ++ ι` is `R`-related to the endpoint `v` of the path `u, ι, v`. -/
theorem link_last {x ι : List α} {u v : α} (hxu : x.getLast? = some u) (h : Link R u ι v) :
    ∀ z ∈ (x ++ ι).getLast?, R z v := by
  obtain ⟨x', rfl⟩ := List.getLast?_eq_some_iff.mp hxu
  have h' : ((u :: ι) ++ [v]).IsChain R := by simpa [Link] using h
  have h3 := (List.isChain_append.mp h').2.2
  intro z hz
  have hz' : z ∈ (u :: ι).getLast? := by
    rw [List.append_assoc, List.getLast?_append] at hz
    simpa [List.getLast?_cons] using hz
  exact h3 z hz' v (by simp)

/-- Splicing a path between two chains. -/
theorem isChain_splice {x y ι : List α} {u v : α} (hx : x.IsChain R) (hy : y.IsChain R)
    (hxu : x.getLast? = some u) (hyv : y.head? = some v) (h : Link R u ι v) :
    (x ++ ι ++ y).IsChain R := by
  obtain ⟨y', rfl⟩ := List.head?_eq_some_iff.mp hyv
  have h1 := isChain_append_link hx hxu h
  rw [List.isChain_append]
  refine ⟨h1, hy, ?_⟩
  intro z hz w hw
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
  subst hw
  exact link_last hxu h z hz

theorem head?_append_of_ne_nil {x : List α} (y : List α) (hx : x ≠ []) :
    (x ++ y).head? = x.head? := by
  cases x with
  | nil => exact absurd rfl hx
  | cons a t => simp

theorem getLast?_append_of_ne_nil (x : List α) {y : List α} (hy : y ≠ []) :
    (x ++ y).getLast? = y.getLast? := by
  rw [List.getLast?_append]
  cases h : y.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hy
  | some b => rfl

/-! ### Gluing blocks into cyclic lists -/

/-- Blocks that are chains, with consecutive blocks (cyclically) joined by `R`, glue into a cyclic
chain. -/
theorem cycChain_flatten {L : List (List α)} (hL : [] ∉ L) (hc : ∀ l ∈ L, l.IsChain R)
    (ht : CycChain (fun l₁ l₂ => ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) L) :
    CycChain R L.flatten := by
  cases L with
  | nil => simp [CycChain]
  | cons l₀ L' =>
    cases l₀ with
    | nil => simp at hL
    | cons a t =>
      have key : (((a :: t) :: L') ++ [[a]]).flatten.IsChain R := by
        refine (List.isChain_flatten ?_).mpr ⟨?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hL, by simp⟩
        · intro l hl
          rcases List.mem_append.mp hl with hl | hl
          · exact hc l hl
          · simp only [List.mem_singleton] at hl
            subst hl
            exact List.isChain_singleton a
        · unfold CycChain at ht
          rw [List.isChain_append] at ht ⊢
          refine ⟨ht.1, List.isChain_singleton _, ?_⟩
          intro l hl x hx y hy z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz
          exact ht.2.2 l hl (a :: t) (by simp) y hy a (by simp)
      unfold CycChain
      simpa using key

/-- A function on `Fin n` whose consecutive values (cyclically) are `R`-related. -/
theorem cycChain_ofFn {n : ℕ} {f : Fin n → α} (h : ∀ j, R (f j) (f (finRotate n j))) :
    CycChain R (List.ofFn f) := by
  cases n with
  | zero => simp [CycChain]
  | succ n =>
    unfold CycChain
    have htake : (List.ofFn f).take 1 = [f 0] := by simp [List.ofFn_succ]
    rw [htake, List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at hi
    have hi' : i < n + 1 := by omega
    rw [List.getElem_append_left (by simpa using hi'), List.getElem_ofFn]
    by_cases hlast : i = n
    · subst hlast
      rw [List.getElem_append_right (by simp)]
      have := h (Fin.last i)
      rw [finRotate_last] at this
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
      exact this
    · rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
      have hr : finRotate (n + 1) ⟨i, hi'⟩ = ⟨i + 1, by omega⟩ :=
        Fin.ext (coe_finRotate_of_ne_last (by simp [Fin.ext_iff]; omega))
      have := h ⟨i, hi'⟩
      rwa [hr] at this

theorem count_flatten_ofFn [DecidableEq α] {n : ℕ} (f : Fin n → List α) (a : α) :
    (List.ofFn f).flatten.count a = ∑ j, (f j).count a := by
  rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-! ### Segmentations -/

/-- `Q` cuts a cycle at the ordered directed matching `M` of fictive edges: the cycle runs through
`Q 0`, the fictive edge `M 1`, `Q 1`, … , `Q (k-1)` and the fictive edge `M 0`. So `Q j` starts at
the head of `M j` and ends at the tail of `M (j + 1)`. -/
def IsSeg (R : α → α → Prop) {k : ℕ} (M : Fin k → α × α) (Q : Fin k → List α) : Prop :=
  ∀ j, (Q j).IsChain R ∧ (Q j).head? = some (M j).2 ∧ (Q j).getLast? = some (M (finRotate k j)).1

theorem IsSeg.mono {R' : α → α → Prop} (h : ∀ a b, R a b → R' a b) {k : ℕ}
    {M : Fin k → α × α} {Q : Fin k → List α} (hQ : IsSeg R M Q) : IsSeg R' M Q :=
  fun j => ⟨(hQ j).1.imp fun a b => h a b, (hQ j).2⟩

theorem ne_nil_of_head?_eq_some {x : List α} {a : α} (h : x.head? = some a) : x ≠ [] := by
  rintro rfl
  simp at h

private theorem finRotate_castSucc {n : ℕ} (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    finRotate (n + 1) j.castSucc = (finRotate n j).castSucc := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  apply Fin.ext
  rw [Fin.val_castSucc, coe_finRotate_of_ne_last, coe_finRotate_of_ne_last]
  · rfl
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; omega

/-- Replacing the last fictive edge of a segmentation by a real path merges the last two
segments. -/
theorem IsSeg.snoc [DecidableEq α] {n : ℕ} (hn : 0 < n) {M : Fin n → α × α} {m : α × α}
    {Q : Fin (n + 1) → List α} (hQ : IsSeg R (Fin.snoc M m) Q) {ι : List α}
    (hl : Link R m.1 ι m.2) :
    IsSeg R M (fun j => Q j.castSucc ++ if (j : ℕ) + 1 = n then ι ++ Q (Fin.last n) else []) ∧
      ∀ a, (List.ofFn fun j : Fin n =>
          Q j.castSucc ++ if (j : ℕ) + 1 = n then ι ++ Q (Fin.last n) else []).flatten.count a =
        (List.ofFn Q).flatten.count a + ι.count a := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · intro j
    obtain ⟨hc, hh, hlst⟩ := hQ j.castSucc
    rw [Fin.snoc_castSucc] at hh
    by_cases hj : (j : ℕ) + 1 = n' + 1
    · have hjl : j = Fin.last n' := Fin.ext (by simp; omega)
      subst hjl
      simp only [hj, ↓reduceIte]
      obtain ⟨hc', hh', hlst'⟩ := hQ (Fin.last (n' + 1))
      rw [Fin.snoc_last] at hh'
      have hrot : finRotate (n' + 1 + 1) (Fin.last n').castSucc = Fin.last (n' + 1) :=
        Fin.ext (by rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff])]; simp)
      rw [hrot, Fin.snoc_last] at hlst
      have h0 : finRotate (n' + 1 + 1) (Fin.last (n' + 1)) = (0 : Fin (n' + 1)).castSucc := by
        rw [finRotate_last]; rfl
      rw [h0, Fin.snoc_castSucc] at hlst'
      have hne' : Q (Fin.last (n' + 1)) ≠ [] := ne_nil_of_head?_eq_some hh'
      refine ⟨?_, ?_, ?_⟩
      · rw [← List.append_assoc]
        exact isChain_splice hc hc' hlst hh' hl
      · exact (head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hh)).trans hh
      · rw [finRotate_last, ← List.append_assoc,
          getLast?_append_of_ne_nil _ hne']
        exact hlst'
    · simp only [hj, ↓reduceIte, List.append_nil]
      have hlt : (j : ℕ) + 1 < n' + 1 := by have := j.isLt; omega
      rw [finRotate_castSucc j hlt, Fin.snoc_castSucc] at hlst
      exact ⟨hc, hh, hlst⟩
  · intro a
    rw [count_flatten_ofFn, count_flatten_ofFn, Fin.sum_univ_castSucc (fun j => (Q j).count a)]
    simp only [List.count_append, Finset.sum_add_distrib]
    have hs : ∑ j : Fin (n' + 1),
        (if (j : ℕ) + 1 = n' + 1 then ι ++ Q (Fin.last (n' + 1)) else []).count a =
        ι.count a + (Q (Fin.last (n' + 1))).count a := by
      rw [Finset.sum_eq_single (Fin.last n')]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ n' := fun h => hb (Fin.ext (by simp; omega))
        simp [this]
      · simp
    rw [hs]
    omega

/-- Replacing the trailing fictive edges `Ma` of a segmentation (with respect to `Mx` followed by
`Ma`) by real paths `ι` gives a segmentation with respect to `Mx`, whose vertices are those of the
old one together with the interiors of the paths. -/
theorem IsSeg.contract [DecidableEq α] {ℓ : ℕ} (hℓ : 0 < ℓ) (Mx : Fin ℓ → α × α) :
    ∀ (r : ℕ) (Ma : Fin r → α × α) (ι : Fin r → List α) (M : Fin (ℓ + r) → α × α)
      (Q : Fin (ℓ + r) → List α), (∀ j, M (Fin.castAdd r j) = Mx j) →
      (∀ k, M (Fin.natAdd ℓ k) = Ma k) → IsSeg R M Q → (∀ k, Link R (Ma k).1 (ι k) (Ma k).2) →
      ∃ Q' : Fin ℓ → List α, IsSeg R Mx Q' ∧
        ∀ a, (List.ofFn Q').flatten.count a =
          (List.ofFn Q).flatten.count a + (List.ofFn ι).flatten.count a := by
  intro r
  induction r with
  | zero =>
    intro Ma ι M Q hM _ hQ _
    refine ⟨Q, ?_, fun a => by simp⟩
    have hMx : M = Mx := funext fun j => (congrArg M (Fin.ext rfl)).trans (hM j)
    rw [← hMx]
    exact hQ
  | succ r ih =>
    intro Ma ι M Q hM hMa hQ hι
    have hsnoc : M = Fin.snoc (Fin.init M) (M (Fin.last (ℓ + r))) :=
      (Fin.snoc_init_self M).symm
    have hlast : M (Fin.last (ℓ + r)) = Ma (Fin.last r) :=
      (congrArg M (Fin.ext (by simp))).trans (hMa (Fin.last r))
    rw [hsnoc, hlast] at hQ
    obtain ⟨h1, h2⟩ := IsSeg.snoc (n := ℓ + r) (by omega) hQ (hι (Fin.last r))
    obtain ⟨Q', hQ', hcount⟩ := ih (fun k => Ma k.castSucc) (fun k => ι k.castSucc) (Fin.init M)
      _ (fun j => by
        rw [Fin.init]
        exact (congrArg M (Fin.ext (by simp))).trans (hM j))
      (fun k => by
        rw [Fin.init]
        exact (congrArg M (Fin.ext (by simp))).trans (hMa k.castSucc))
      h1 (fun k => hι k.castSucc)
    refine ⟨Q', hQ', fun a => ?_⟩
    rw [hcount a, h2 a, count_flatten_ofFn (fun k => ι k.castSucc), count_flatten_ofFn ι,
      Fin.sum_univ_castSucc (fun k => (ι k).count a)]
    omega

/-! ### Merging a cycle on `A` with a cycle on `B` (Proposition 2.3.1) -/

/-- The combinatorial core of Proposition 2.3.1. There are `ℓ ≥ 1` pairs of paths: `α_j` from
`xa j` to `ya j` with interior `ια j`, and `β_j` from `xb j` to `yb j` with interior `ιβ j`. The
cycle on `A` has segments `Q j` from `xb j` to `xa (j+1)` (its fictive edges are `xa j xb j`), the
cycle on `B` has segments `P j` from `ya (j+1)` to `yb (j+1)` (its fictive edges are
`yb j ya (j+1)`). Then `Q j, α_{j+1}, P j, β_{j+1}⁻¹, Q (j+1), …` is a cyclic chain whose
vertices are those of the `Q j`, `P j` and of the interiors. -/
theorem cross_merge [DecidableEq α] (hR : ∀ a b, R a b → R b a) {ℓ : ℕ} (Q P ια ιβ : Fin ℓ → List α)
    (xa ya xb yb : Fin ℓ → α)
    (hQ : ∀ j, (Q j).IsChain R ∧ (Q j).head? = some (xb j) ∧
      (Q j).getLast? = some (xa (finRotate ℓ j)))
    (hP : ∀ j, (P j).IsChain R ∧ (P j).head? = some (ya (finRotate ℓ j)) ∧
      (P j).getLast? = some (yb (finRotate ℓ j)))
    (hα : ∀ j, Link R (xa j) (ια j) (ya j)) (hβ : ∀ j, Link R (xb j) (ιβ j) (yb j)) :
    CycChain R (List.ofFn fun j =>
        Q j ++ ια (finRotate ℓ j) ++ P j ++ (ιβ (finRotate ℓ j)).reverse).flatten ∧
      ∀ a, (List.ofFn fun j =>
          Q j ++ ια (finRotate ℓ j) ++ P j ++ (ιβ (finRotate ℓ j)).reverse).flatten.count a =
        (List.ofFn Q).flatten.count a + (List.ofFn P).flatten.count a +
          (List.ofFn ια).flatten.count a + (List.ofFn ιβ).flatten.count a := by
  set s := finRotate ℓ
  set U : Fin ℓ → List α := fun j => Q j ++ ια (s j) ++ P j ++ (ιβ (s j)).reverse with hU
  have hQne : ∀ j, Q j ≠ [] := fun j => ne_nil_of_head?_eq_some (hQ j).2.1
  have hPne : ∀ j, P j ≠ [] := fun j => ne_nil_of_head?_eq_some (hP j).2.1
  have hX : ∀ j, (Q j ++ ια (s j) ++ P j).IsChain R ∧
      (Q j ++ ια (s j) ++ P j).getLast? = some (yb (s j)) := fun j =>
    ⟨isChain_splice (hQ j).1 (hP j).1 (hQ j).2.2 (hP j).2.1 (hα (s j)),
      (getLast?_append_of_ne_nil _ (hPne j)).trans (hP j).2.2⟩
  have hβr : ∀ j, Link R (yb j) (ιβ j).reverse (xb j) := fun j => (hβ j).reverse hR
  refine ⟨?_, ?_⟩
  · apply cycChain_flatten
    · intro hmem
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
      have : U j ≠ [] := by
        simp only [hU]
        exact List.append_ne_nil_of_left_ne_nil
          (List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil (hQne j) _) _) _
      exact this hj
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact isChain_append_link (hX j).1 (hX j).2 (hβr (s j))
    · apply cycChain_ofFn
      intro j x hx y hy
      have hy' : y = xb (s j) := by
        have : (U (s j)).head? = some (xb (s j)) := by
          simp only [hU]
          rw [List.append_assoc, List.append_assoc]
          exact (head?_append_of_ne_nil _ (hQne _)).trans (hQ (s j)).2.1
        rw [this] at hy
        simpa using hy.symm
      subst hy'
      exact link_last (hX j).2 (hβr (s j)) x hx
  · intro a
    simp only [count_flatten_ofFn, hU, List.count_append, List.count_reverse,
      Finset.sum_add_distrib]
    rw [Equiv.sum_comp s (fun j => (ια j).count a), Equiv.sum_comp s (fun j => (ιβ j).count a)]
    omega

end CKLOT
