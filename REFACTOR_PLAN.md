# Refactor plan: the adapted 000032 files in `RobustDecomp/`

Goal: remove proof text copied from PALOMAR-2026-11-22-000032 (jtraverso/overfull-criteria @ ce7f10c)
by deriving the strengthened ("keep") statements from the registered lemmas used as black boxes.

## Summary

* **No black-box derivation exists for any of the eight files.** In every case the 000032 lemma
  ends in `∃ witness, P witness` (cycles `F`, prepared systems `T`/`Q`, packets `E`, …). The
  extra conjunct is a property of the *specific witness* that the proof builds. The exported
  statement records a strictly weaker property, or none, and it does not determine the witness.
  Re-running the black box cannot recover the information either. The reasons are given per file
  below; the general one is that the contracted containment `basicExceptionalPathSystem Q Z ≤
  basicExceptionalPathSystem F Z` does not determine which arcs `F` uses when fictive arcs
  `x → z → y` run parallel to real arcs `x → y`, or when another exceptional vertex `z'` is
  available.
* What the keep files *do* reuse as black boxes: the bottom lemmas of 000032 that already export
  the full information, for example `exists_original_chord_completions_of_cluster_budgets` (full
  containment `hKeep`), `chord_original_system_of_ordinary`,
  `kuhn_osthus_lemma_11_2_of_ambient_chord_pack`, `exists_projected_exceptional_arcs` and
  `exists_original_interval_of_scheduled_chords_lower`. The duplicated text is the *composition
  skeleton* that 000032 itself uses between those bottom lemmas and the exported statements: the
  long hypothesis lists and the chains of `obtain … := …`. The skeleton cannot be shorter than the
  000032 one, because it must carry the extra conjunct through the same steps.
* **Exact duplicates.** A scan of statements and bodies found four *verbatim* copies, all of
  them `private` helpers in 000032, so they cannot be imported:
  - `arc_owners_of_disjoint_sup` (PrepareKeep) = `exact_arc_owners_of_disjoint_sup`
    (KuhnOsthusChordRoundOwners, private);
  - `lifted_arc_owners_of` (PrepareKeep) = `lifted_arc_owners` (same file, private);
  - `finRotate_eq_zero_iff` (PrescribedWinding) = `finRotate_to_first`
    (KuhnOsthusWindingExceptionalPacking, private);
  - `finCongr_finRotate` (AssemblyHelpers) = `finCongr_finRotate` (KuhnOsthusWalkCoordinates,
    private).

  These four are re-proved independently (done; see "Implemented").
* The real fix is a **000032 v2** that exports the keep information (minimal list below). After
  that, the eight files reduce to `require` plus a few thin corollaries.

## Per file

Effort is for the work in this repository. "v2" lists what 000032 would have to export.

### 1. `Keep.lean`: `lemma_9_7_keep`, `lemma_11_2_from_prepared_keep`
* **Adapts:** `kuhn_osthus_lemma_9_7_of_prepared_rounds` (KuhnOsthusLemma97Assembly) and
  `kuhn_osthus_lemma_11_2_from_prepared_chord_rounds` (KuhnOsthusChordAbsorptionLink).
* **Extra conclusion:** full containment `∀ i x y, (Q.system i).Adj x y → F (e i) x = y`. The
  originals only give `basic(Q.system i) ≤ basic(F (e i))` (contracted at `Z`).
* **Black box? No.**
  - The cycles `F` are existential. Contracted containment does not determine `F`: for a fictive
    path `x → z → y` of system `i`, the cycle may use a real arc `x → y`, or `x → z' → y` with
    another `z' ∈ Z`. Every system covers every `z`, so `x → z'` and `z' → y` are arcs of `P`
    owned by other systems.
  - Counting does not exclude swaps. Arc-disjointness, `P ≤ ⋃F` and unique ownership still allow
    two systems to exchange their fictive paths when each contains the other's parallel real arc.
  - Making exceptional vertices private to one system is forbidden by `CoversExceptional`.
* **Already black-box:** the proof is 000032's 25-line skeleton around the public lemmas
  `exists_original_chord_completions_of_cluster_budgets`, `chord_round_count_budget`,
  `chord_round_residue_degrees`, `chord_residue_degree_formula` and
  `kuhn_osthus_lemma_11_2_of_ambient_chord_pack`. Nothing longer is copied.
* **v2:** add the conjunct `(∀ i x y, (Q.system i).Adj x y → F (finProdFinEquiv i) x = y)` to
  `kuhn_osthus_lemma_9_7_of_prepared_rounds`. Its proof already has `hKeep`; the current
  `basic` conjunct follows from the new one in 5 lines. Add the analogous conjunct to
  `kuhn_osthus_lemma_11_2_from_prepared_chord_rounds`.

### 2. `PrepareKeep.lean`: five `*_keep` lemmas and two helpers
* **Adapts:** `assemble_original_chord_round`, `exists_prepared_chord_systems`,
  `prepare_original_chord_round`, `prepare_chord_systems_from_interval_cells` and
  `prepare_chord_systems_from_wound_factors`.
* **Extra conclusion:** `C i ≤ T i` / `C i ≤ Q.system i`, i.e. the original exceptional path
  system assigned to slot `i` lies inside the prepared system `i`.
* **Black box? No.**
  - `T` is existential, and the only exported link is `basic(T i) = D i ⊔ M i ⊔ basic(C i)`.
    That is contracted again, with the same ambiguity as in item 1.
  - `T i := lift (D i ⊔ M i) ⊔ C i` could be rebuilt by hand, but its partition property comes
    from the two private helpers. Its other properties need the inline proof of
    `assemble_original_chord_round`, which only calls the public
    `chord_original_system_of_ordinary`.
  - The higher lemmas thread `T` through the Hall/round machinery inline, again with an
    existential output.
* **Partially done:** the two helpers (verbatim copies of 000032 private lemmas) are re-proved
  independently.
* **v2:** add `∀ i, C i ≤ T i` to `assemble_original_chord_round` (it is `le_sup_right`), and
  `∀ i, C i ≤ Q.system i` (or the slot-indexed analogue) to the four lemmas above it. Each is a
  one-line addition to the existing proofs.

### 3. `JointKeep.lean`: `joint_absorption_reserve_keep`
* **Adapts:** `kuhn_osthus_joint_absorption_reserve` (KuhnOsthusJointAbsorptionReserve).
* **Extra conclusion:** the prepared chord systems become an *input* (`∀ Q`) instead of a
  hypothesis `Nonempty (PreparedChordSystems …)`. The conclusion keeps every chord cycle `⊇ Q.system i`
  and every parity cycle `⊇` its absorption block.
* **Black box? No.**
  - With `∀ Q` the original could be instantiated (its hypothesis is `fun … => ⟨Q⟩`).
  - Its conclusion, however, says nothing about `Q`: it only gives `matchingUnion F = H ⊔ RB`,
    the cycles and disjointness.
* **v2:** state the 000032 lemma with `∀ Q` and the two keep conjuncts. The current statement
  follows with `Classical.choice` on the `Nonempty` hypothesis.

### 4. `ParityKeep.lean`: four `*_keep` lemmas and `parityPieceOrder`
* **Adapts:** `exists_parity_packet_of_original_intervals`,
  `project_wound_intervals_to_parity_packet` and
  `project_wound_interval_family_to_parity_packets` (KuhnOsthusParityPacketProjection), and
  `parity_packets_of_original_winding_factors` (KuhnOsthusParityWindingFactors).
* **Extra conclusion:** `E.absorptionOrder k = pull (F (parityPieceOrder k)).digraph`, i.e. block
  `k` of the packet is exactly one original piece. The originals only give
  `E.original = pull (⨆ i, F i)`.
* **Black box? No.** `E` is existential, and the union does not determine the seven blocks. The
  packet `⟨⊤, ⟨P₂,P₃,P₄,P₅⟩, P₁, P₆, P₇, K₁…K₇⟩` must be built by hand from the public
  `OriginalInterval.exists_projected_exceptional_arcs`. That construction is what 000032 does
  inline.
* **Possible cosmetic reduction (not a derivation):** derive the union equation from the
  per-block identities, using a lemma `E.original = ⨆ k, E.absorptionOrder k` (not checked
  whether 000032 has it) and reindexing along the permutation `parityPieceOrder`, instead of the copied 20-line `fin_cases` proof. This shortens
  the overlap but still rebuilds `E` the same way. It is not done, because it does not remove the
  structural duplication.
* **v2:** add the block identity to the four lemmas, plus `parityPieceOrder` (or the inverse
  permutation that is used internally).

### 5. `ParityReserveKeep.lean`: two `*_keep` lemmas
* **Adapts:** `kuhn_osthus_parity_reserve_from_original_factors` and
  `kuhn_osthus_parity_reserve_from_wound_pack`.
* **Extra conclusion:** the absorption block `L j k` is the pullback of the piece
  `F j (0, parityPieceOrder k)`.
* **Black box? No.** `L` is existential, with only absorption/disjointness properties. This
  depends on item 4.
* **v2:** add the identity, following item 4.

### 6. `ParityCommonKeep.lean`: `parity_on_common_partition_keep`
* **Adapts:** `exists_kuhn_osthus_parity_on_common_partition`.
* **Extra conclusion:** the identity of item 5, carried to the common partition.
* **Black box? No.** Same reason as items 4 and 5.
* **v2:** add the identity.

### 7. `RobustDecompKeep.lean`: `lemma_11_2_from_physical_reserves_keep`
* **Adapts:** `kuhn_osthus_lemma_11_2_from_physical_reserves` (KuhnOsthusAssemblePhysicalReserves).
* **Extra conclusion:** an injective `π` from chord labels to the pieces of the factor packing,
  where chord cycle `i` contains piece `π i` in full, and every parity cycle contains its
  absorption block. The original's conclusion is only `matchingUnion T = H ⊔ RB` together with
  the cycles and disjointness.
* **Black box? No.**
  - The original's output says nothing about pieces.
  - Calling it on a modified host, with pieces forced by deleting alternatives, fails. The
    statement fixes the degrees of `CA` and the reserve structure, and every exceptional vertex
    must keep `q*r₃` arcs.
* **v2:** export the two conjuncts. They follow from items 1–6 inside 000032.

### 8. `PrescribedPiece.lean`: three lemmas with prescribed endpoints
* **Adapts:** `exists_original_interval_of_physical_pairs` (KuhnOsthusPhysicalExceptionalInterval)
  and `exists_original_interval_after_prefix_deletion` (KuhnOsthusResidualExceptionalInterval).
* **Extra conclusion:** none. The hypotheses change instead.
  - The original *chooses* the exceptional endpoints, which needs many neighbours at each
    `z ∈ Z` (`2|Z| + budget·m < inNeighbours G E z`).
  - The prescribed version takes an injective `endpoint : Bool × Z → V` with
    `G.Adj (endpoint (false,z)) z` and `G.Adj z (endpoint (true,z))`.
  - CKLOT's dummy exceptional vertices have exactly the prescribed arcs, so the original's
    degree hypotheses fail.
* **Black box? No.** The original cannot be applied to the dummy host, because of its degree
  hypotheses. Restricting `G` at `Z` to the prescribed arcs destroys exactly those hypotheses.
* **v2:** factor 000032's proof into `…_of_endpoints` (endpoints as input; essentially the
  current `original_interval_of_physical_pairs_prescribed`), with the endpoint selection as a
  separate step. The current lemma becomes selection plus `…_of_endpoints`. Do the same for the
  residual version.

### Secondary overlaps (not in the eight, 30–45 % line overlap)
`PrescribedWinding`, `AssemblyDeletion` and `IndexedPacking` are variants of
`pack_original_intervals_on_winding_intervals` and `exists_disjoint_exceptional_factor_packing`,
generalised (prescribed endpoints, deletion of a sparse digraph, index-dependent steps). They are
not derivable either: the originals' hypotheses are stronger than the CKLOT instance provides. A
v2 would export the generalised forms. The private helper `finRotate_eq_zero_iff` in
`PrescribedWinding` is re-proved (see above).

## Minimal 000032 v2 (for the author; NOT done here)

Leave every existing statement valid (as a corollary), and add these exports:

1. `kuhn_osthus_lemma_9_7_of_prepared_rounds` and
   `kuhn_osthus_lemma_11_2_from_prepared_chord_rounds`: the full containment conjunct.
2. `assemble_original_chord_round`, `exists_prepared_chord_systems`,
   `prepare_original_chord_round`, `prepare_chord_systems_from_interval_cells` and
   `prepare_chord_systems_from_wound_factors`: `C i ≤ T i` (each is a one-line change).
3. `kuhn_osthus_joint_absorption_reserve`: prepared systems as input (`∀ Q`) and both keep
   conjuncts.
4. The four parity-packet lemmas plus `parityPieceOrder`: the block identity. Then the two
   parity-reserve lemmas and `exists_kuhn_osthus_parity_on_common_partition`: the identity
   `L j k = pull (piece (0, order k))`.
5. `kuhn_osthus_lemma_11_2_from_physical_reserves`: the injective piece assignment `π` and the
   parity-block conjunct.
6. `exists_original_interval_of_physical_pairs` and
   `exists_original_interval_after_prefix_deletion`: an `…_of_endpoints` form with prescribed
   endpoints.
7. `pack_original_intervals_on_winding_intervals` and
   `exists_disjoint_exceptional_factor_packing`: the generalised forms of `PrescribedWinding`,
   `AssemblyDeletion` and `IndexedPacking` (optional, lower overlap).
8. Make public: `exact_arc_owners_of_disjoint_sup`, `lifted_arc_owners`, `finRotate_to_first`
   and `finCongr_finRotate`. Optional, since the copies here are now independent proofs.

Effort for v2:
* The proofs exist; they are these keep files moved back into 000032, with the old statements
  derived from the new ones.
* About half a day of editing, plus a rebuild of the touched part of 000032 (~250
  `KuhnOsthus*` modules, a few hours with one Lean process) and a v2 registration (with
  `existing_id`).
* This package would then pin 000032 v2 and delete the eight files, plus the three secondary
  ones if item 7 is done. They would be replaced by `require`, and the keep lemmas would be
  referenced under their 000032 names.

Effort to stay without v2: nothing more to do. Only the composition skeletons remain, around
public black boxes, with new names, new statements and attribution in every docstring.

## Implemented in this round

* The four verbatim private-helper copies are re-proved with independent proofs:
  `arc_owners_of_disjoint_sup`, `lifted_arc_owners_of`, `finRotate_eq_zero_iff` and
  `finCongr_finRotate`. This is done in both cklot_two_cliques and cklot_hd, keeping the names
  and statements.
* Scans after the change:
  - Declarations with a body identical to a 000032, walecki or 000040 declaration: 4 before,
    0 after. No declaration names are shared.
  - Long-line (≥ 50 chars) overlap with the dependencies: 1302/23738 (5.48 %) before,
    1298/23740 (5.47 %) after.
  - The per-file overlap of the eight files is unchanged: 61–84 %, PrescribedPiece 54 %.
    Without a 000032 v2 this overlap is structural, as explained above.

## Switch to 000032 v2 (done)

* `robust_expansion_palomar` is pinned to overfull-criteria @ `6a0889e`, version 2 of 000032 on
  branch cklot-keep-v2. The dependency clone is
  `C:\lean\cklot_two_cliques_deps\oc_v2_6a0889e`: a standalone clone at the pinned commit, with
  the build of `C:\lean\oc_v2` copied in.
* The eight adapted files are deleted. `Assembly`, `PrescribedWinding`, `AssemblyDeletion` and
  `PrescribedPacking` (the last only in a comment) now use the v2 theorems
  `kuhn_osthus_lemma_11_2_from_physical_reserves_keep`,
  `exists_kuhn_osthus_parity_on_common_partition_keep`, `parityPieceOrder`,
  `exists_original_interval_after_prefix_deletion_of_endpoints(_ordinary)`. Their statements are
  textually identical to the deleted local ones.
* Scans against v2:
  - No shared declaration names and no identical declaration bodies.
  - Long-line overlap 566/22713 (2.49 %), down from 5.47 %.
  - Remaining files above 20 %: `PrescribedWinding` (43 %), `IndexedPacking` (43 %) and
    `AssemblyDeletion` (33 %). These are the secondary generalisations of
    `pack_original_intervals_on_winding_intervals` and
    `exists_disjoint_exceptional_factor_packing` (item 7 of the v2 list, not exported by v2).
* cklot_hd is not switched. Its `robust_expansion_palomar` junction points to the shared
  `C:\lean\cklot_deps\oc` (ce7f10c), which the P3 session is using.
