# Hamilton decompositions of regular graphs close to two cliques (CKLOT, Theorem 1.3.3) in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

Source: B. Csaba, D. Kühn, A. Lo, D. Osthus, A. Treglown, *Proof of the 1-factorization and
Hamilton decomposition conjectures*, Memoirs of the American Mathematical Society 244 (2016),
no. 1154 (arXiv:1401.4159), **Theorem 1.3.3**. The formalization is by a different author; the
memoir's authors were not involved.

**Theorem (CKLOT, Theorem 1.3.3; formal version `CKLOT.theorem133`).** There are `ε_ex > 0` and
`n₀` such that the following holds for every `n ≥ n₀`. Let `G` be a `D`-regular graph on `n`
vertices with `D ≥ n − 2⌊n/4⌋ − 1` which is `ε_ex`-close to the union of two disjoint copies of
`K_{n/2}`, and let `F` be the size of a minimum cut of `G`. Then `G` decomposes into
`⌊min(D, F)/2⌋` Hamilton cycles and `D − 2⌊min(D, F)/2⌋` perfect matchings.

The audited statement is in [`CKLOTTwoCliquesChallenge.lean`](CKLOTTwoCliquesChallenge.lean),
which imports only Mathlib:

```lean
def Theorem133 : Prop :=
  ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D F : ℕ), n₀ ≤ Fintype.card V →
    (∀ v, G.degree v = D) → Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
    IsCloseTwoCliques G εex → IsMinCut G F →
    HamMatchDecomp G (min D F / 2) (D - 2 * (min D F / 2))

theorem theorem133 : Theorem133.{u}
```

* `pairs G A B`: ordered pairs `(a, b)` with `a ∈ A`, `b ∈ B`, `a ~ b`; `#(pairs G A Aᶜ)` is
  `e(A, V ∖ A)`.
* `IsCloseTwoCliques G ε`: some `A` with `|A| = ⌊n/2⌋` has `e(A, V ∖ A) ≤ ε n²` (the memoir's
  definition in §1.3.1).
* `IsMinCut G F`: `F` is the minimum of `e(S, V ∖ S)` over nonempty proper subsets `S`.
* `HamMatchDecomp G h p`: there are `h` Hamilton cycles (lists without repetitions through every
  vertex, of length at least 3, whose edges are the cyclically consecutive pairs `CycAdj`) and
  `p` perfect matchings (fixed-point-free involutions `V → V`) such that every edge of `G` lies
  in exactly one of them and every one of their edges is an edge of `G`.

`ε_ex` and `n₀` are not computed. The memoir's text reads "for every ε_ex > 0 there exists n₀";
its proof (§2.10) takes `ε_ex` small in the hierarchy of constants, and it is applied, together
with Lemma 1.3.2, in that form. Closeness is monotone in `ε`, so the formal "there is `ε_ex > 0`"
is the same as "for every sufficiently small `ε_ex > 0`". Large `ε_ex` is not covered.

## Structure of the proof

The development follows Chapters 2, 3 and 5 of the memoir (193 modules under
`CKLOTTwoCliques/`, about 56 500 lines).

* `Pairs.lean`, `Trichotomy.lean`: edge counting between vertex sets, the closeness notions and
  Lemma 1.3.2 (the trichotomy). The trichotomy is proved here but it is not part of the audited
  statement.
* `TwoCliques/`, §§2.2–2.5 and Chapter 5. This part contains frameworks (Proposition 2.2.5),
  exceptional systems, schemes, Lemma 2.4.2, and localized Hamilton exceptional systems
  (Lemmas 2.5.1–2.5.3). It proves Lemma 2.5.4 through Walecki orderings and Lemmas 5.1.1 and
  5.4.1, and then Theorem 1.3.9 (`Theorem139.lean`).
* `TwoCliques/`, §§2.6–2.8 and Chapter 3. This part covers Lemmas 2.6.1–2.6.3 and
  Lemmas 2.7.3–2.7.5, which handle critical and non-critical graphs (the `Crit*`, `NonCrit*` and
  `FewCross*` files).
* `RobustDecomp/`, §2.9. This part contains the robust decomposition lemma with the special path
  systems kept (Lemma 2.9.4) and Corollary 2.9.5. It is obtained from the strengthened ("keep")
  forms of the Kühn–Osthus robust decomposition lemma exported by version 2 of
  PALOMAR-2026-11-22-000032.
* `TwoCliques/Thm133*.lean`, `TwoCliques/P4d*.lean`, §2.10. These files hold Steps 1–8 of the
  proof of Theorem 1.3.3, the explicit constants (`ε₀ ≤ 10⁻¹⁴`) and the final count via the
  minimum cut (`HamMatchDecomp.minCut_count`).

Some comments mention planning notes (`P4D_PLAN.md`, `BLUEPRINT.md`). Those notes belong to the
development repository and are not included here.

## Dependencies (lake `require`, pinned; no code is copied)

* [overfull-criteria](https://github.com/jtraverso/overfull-criteria) @ `6a0889e`
  (version 2 of PALOMAR-2026-11-22-000032). It provides robust expanders, the Kühn–Osthus robust
  decomposition machinery, Vizing's theorem and other tools. Version 2 adds the keep forms
  used here: the modules `OverfullWork.KuhnOsthus*Keep` and
  `OverfullWork.KuhnOsthusPrescribedEndpointInterval`.
* [dense-hamilton-decompositions](https://github.com/jtraverso/dense-hamilton-decompositions) @
  `7243fec` (PALOMAR-2026-11-30-000040, Phase 1 of this CKLOT formalization). This package
  imports its module `DenseHamDecomp.Robust`.
* [walecki-decompositions](https://github.com/jtraverso/walecki-decompositions) @ `5e8a6ea`
  (PALOMAR-2026-11-08-000007). From it, `Walecki.hamiltonian_cycles_odd` is used.

Three files in `RobustDecomp/` generalise packing lemmas of PALOMAR-2026-11-22-000032, and their
proofs follow the dependency's: `PrescribedWinding` (prescribed exceptional endpoints),
`AssemblyDeletion` (packing after deleting a sparse digraph) and `IndexedPacking`
(index-dependent steps). Each names the lemma it generalises.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

The dependency overfull-criteria is large: about 860 of its modules are compiled the first time.
The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
