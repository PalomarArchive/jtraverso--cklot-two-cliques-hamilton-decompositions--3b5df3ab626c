/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Theorem 1.3.3 of Csaba–Kühn–Lo–Osthus–Treglown (the two-cliques case)

B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and Hamilton
decomposition conjectures*, Memoirs of the AMS 244 (2016), no. 1154 (arXiv:1401.4159),
Theorem 1.3.3.

`CKLOT.theorem133 : CKLOT.Theorem133`: there are `ε_ex > 0` and `n₀` such that every `D`-regular
graph `G` on `n ≥ n₀` vertices with `D ≥ n - 2⌊n/4⌋ - 1` which is `ε_ex`-close to the union of
two disjoint copies of `K_{n/2}` decomposes into `⌊min(D, F)/2⌋` Hamilton cycles and
`D - 2⌊min(D, F)/2⌋` perfect matchings, where `F` is the size of a minimum cut of `G`.

* `pairs G A B`: the ordered pairs `(a, b)` with `a ∈ A`, `b ∈ B`, `a ~ b`; so
  `#(pairs G A Aᶜ) = e(A, V ∖ A)`.
* `IsCloseTwoCliques G ε`: some `A` with `|A| = ⌊n/2⌋` has `e(A, V ∖ A) ≤ ε n²`.
* `CycAdj L u v`: `u` and `v` are consecutive (cyclically, in either order) in the list `L`.
* `HamMatchDecomp G h p`: the edge set of `G` is the disjoint union of the edge sets of `h`
  Hamilton cycles (lists without repetitions through every vertex, of length at least `3`, edges
  = cyclically consecutive pairs) and of `p` perfect matchings (fixed-point-free involutions).
* `IsMinCut G F`: `F` is the minimum of `e(S, V ∖ S)` over nonempty proper subsets `S`.
-/

@[expose] public section

namespace CKLOT

open Finset

section Pairs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs from `A` to `B`. -/
def pairs (A B : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2

/-- `G` is `ε`-close to the union of two disjoint copies of `K_{n/2}`. -/
def IsCloseTwoCliques (ε : ℝ) : Prop :=
  ∃ A : Finset V, #A = Fintype.card V / 2 ∧
    (#(pairs G A Aᶜ) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

end Pairs

open scoped Classical

universe u

section CycAdj

variable {α : Type*}

/-- `u` and `v` are consecutive, in either order, in the cyclic list `L`. -/
def CycAdj (L : List α) (u v : α) : Prop :=
  ∃ i : Fin L.length, (L.get i = u ∧ L.get (finRotate _ i) = v) ∨
    (L.get i = v ∧ L.get (finRotate _ i) = u)

end CycAdj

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

/-- **Theorem 1.3.3** of Csaba–Kühn–Lo–Osthus–Treglown. -/
theorem theorem133 : Theorem133.{u} := by
  sorry

end CKLOT
