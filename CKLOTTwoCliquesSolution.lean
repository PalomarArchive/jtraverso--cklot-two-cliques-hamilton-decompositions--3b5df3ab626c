/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSteps

/-!
# Proof of the statement in `CKLOTTwoCliquesChallenge.lean`

`CKLOT.theorem133 : CKLOT.Theorem133` is proved in `CKLOTTwoCliques/TwoCliques/P4dSteps.lean`
(the constants of §2.10 of the memoir), from `theorem133_of_steps`
(`CKLOTTwoCliques/TwoCliques/Thm133Main.lean`: Step 1 of §2.10 and the minimum-cut count) and
`p4d_first_half` / `p4d_second_half` (Steps 2–8). The definitions `pairs`, `IsCloseTwoCliques`,
`CycAdj`, `HamMatchDecomp`, `IsMinCut` and `Theorem133` are those of
`CKLOTTwoCliques/Pairs.lean`, `CKLOTTwoCliques/Trichotomy.lean`,
`CKLOTTwoCliques/TwoCliques/BridgeCycAdj.lean` and `CKLOTTwoCliques/TwoCliques/Thm133Statement.lean`.
-/
