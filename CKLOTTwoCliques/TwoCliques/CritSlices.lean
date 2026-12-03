/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritLabel
public import CKLOTTwoCliques.TwoCliques.NonCrit6

/-!
# Lemma 3.3.1 (CKLOT): the graphs `H(i, i')` in the critical case

`lemma_3_3_1`: slice the exceptional scheme `G*` by Lemma 2.5.2 with symmetric slices
(`exists_slices_symm`) and relabel the `A'B'`-pairs `P` by `exists_crit_labelling`:
* (b1) the slice graphs `G(i, i')` are localized (own-side edges `A₀A_i`, `B₀B_{i'}` stay in
  their slice);
* (b3) slice `(i, i')` gets exactly `b_{ii'} = sliceSize |P| (i, i')` pairs;
* (b6), (b7) `w₁`, `w₂` get exactly `degTarget d(w_j) (i, i')` pairs, `2 · degTarget ≤ b`;
* (b2) pairs keeping their slice are localized, and slice `c` receives / loses at most
  `Dev c + (b_c - σ_c)` / `Dev c + (σ_c - b_c)` pairs, where `σ_c` is the number of pairs of the
  slice graph and `Dev c` the distance of the slice degrees of `w₁`, `w₂` from their targets;
* (a3), (a4) the slice graphs satisfy the bounds of Lemma 2.5.2 (so `σ_c ≥ (|P| - 4εM)/K²` and the
  degrees of the vertices of `V₀` in the slice graphs are `(d ± 2εn)/K²`).
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 3.3.1 (critical case).** -/
theorem lemma_3_3_1 (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {K m : ℕ} {ε₀ ε : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 0 < K)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hev : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (w₁ w₂ : V)
    (hd₁ : 2 * edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁ ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hd₂ : 2 * edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂ ≤
      #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hfrozen : (∀ p ∈ pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl),
        (p.1 = w₁ ∨ p.2 = w₁) → (p.1 = w₂ ∨ p.2 = w₂) → False) ∨
      K ^ 2 ≤ edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂)
    (hboth : #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
      fun p => (p.1 = w₁ ∨ p.2 = w₁) ∧ (p.1 = w₂ ∨ p.2 = w₂)) ≤ 1) :
    ∃ (sl : V → V → Fin K × Fin K) (κ : V × V → Fin K × Fin K),
      -- the slices (Lemma 2.5.2)
      (∀ u v, Gs.Adj u v → sl u v = sl v u) ∧
      (∀ i i' u v, (sliceGraph Gs sl i i').Adj u v → u ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i') ∧
      (∀ i i', ((#(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) : ℝ) -
          4 * ε * max (Fintype.card V : ℝ)
            (#(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))) / K ^ 2 ≤
        #(pairs (sliceGraph Gs sl i i') (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) ∧
      (∀ i i', ∀ v ∈ A₀ ∪ B₀,
        |(neighboursIn (sliceGraph Gs sl i i') (clusterUnion Acl) v : ℝ) -
          neighboursIn Gs (clusterUnion Acl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2 ∧
        |(neighboursIn (sliceGraph Gs sl i i') (clusterUnion Bcl) v : ℝ) -
          neighboursIn Gs (clusterUnion Bcl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2) ∧
      -- the pairs of the slice graph are the pairs labelled by the slice
      (∀ i i', (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          (fun p => sl p.1 p.2 = (i, i')) =
        pairs (sliceGraph Gs sl i i') (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ∧
      -- (b3), (b6)
      (∀ c, #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun p => κ p = c) =
        sliceSize #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) c) ∧
      (∀ c, edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun p => κ p = c) w₁ =
        degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁) c) ∧
      (∀ c, edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun p => κ p = c) w₂ =
        degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂) c) ∧
      -- (b2): pairs keeping their slice are localized; few pairs change slice
      (∀ i i', ∀ p ∈ pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl),
        κ p = (i, i') → sl p.1 p.2 = (i, i') →
          p.1 ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i' ∧ p.2 ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i') ∧
      (∀ c, #((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun p => κ p = c ∧ sl p.1 p.2 ≠ c) ≤
        (degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁) c -
          edgeDeg (pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl)
            (B₀ ∪ clusterUnion Bcl)) w₁) +
        (edgeDeg (pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl)
            (B₀ ∪ clusterUnion Bcl)) w₁ -
          degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₁) c) +
        (degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂) c -
          edgeDeg (pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl)
            (B₀ ∪ clusterUnion Bcl)) w₂) +
        (edgeDeg (pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl)
            (B₀ ∪ clusterUnion Bcl)) w₂ -
          degTarget (edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) w₂) c) +
        2 + (sliceSize #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) c -
          #(pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))))
      := by
  classical
  set P := pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) with hPdef
  obtain ⟨sl, hsym, -, hloc, hpairs, hdegs⟩ := exists_slices_symm Gs hK hS hA₀ hB₀ hεn hε₀
  have hcard : Fintype.card (Fin K × Fin K) = K ^ 2 := by simp [sq]
  have hI : 0 < Fintype.card (Fin K × Fin K) := by rw [hcard]; positivity
  obtain ⟨κ, hsize, hdeg₁, hdeg₂, hin, -⟩ := exists_crit_labelling hI P
    (fun p => sl p.1 p.2) hev w₁ w₂ hd₁ hd₂ (by rw [hcard]; exact hfrozen) hboth
  have hfilt : ∀ i i', P.filter (fun p => sl p.1 p.2 = (i, i')) =
      pairs (sliceGraph Gs sl i i') (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) :=
    fun i i' => filter_pairs_slice Gs sl hsym _ _ i i'
  refine ⟨sl, κ, hsym, hloc, hpairs, hdegs, hfilt, hsize, hdeg₁, hdeg₂, ?_, fun c => ?_⟩
  · intro i i' p hp _ hsl
    have hmem : p ∈ pairs (sliceGraph Gs sl i i') (A₀ ∪ clusterUnion Acl)
        (B₀ ∪ clusterUnion Bcl) := by
      rw [← hfilt i i']
      exact mem_filter.mpr ⟨hp, hsl⟩
    simp only [pairs, mem_filter, mem_univ, true_and] at hmem
    have hadj : (sliceGraph Gs sl i i').Adj p.1 p.2 := hmem.2.2
    exact ⟨hloc i i' _ _ hadj, hloc i i' _ _ hadj.symm⟩
  · have h := hin c
    have e : P.filter (fun p => sl p.1 p.2 = c) =
        pairs (sliceGraph Gs sl c.1 c.2) (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) := by
      rw [← hfilt c.1 c.2]
    try simp only at h
    rw [e] at h
    exact h

end Crit

end CKLOT
