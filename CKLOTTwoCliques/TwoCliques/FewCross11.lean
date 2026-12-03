/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross9
public import CKLOTTwoCliques.TwoCliques.NonCritSlices

/-!
# The initial slices of the cross edges (CKLOT, proof of Lemma 2.7.5, second case)

`fc_initial_slices`: Lemma 2.5.2 with symmetric slices (`exists_slices_symm`) applied to `G*`
gives a labelling `τ₀` of the `A'B'`-pairs `X` of `G*` by the `K²` slices such that every pair
is localized in its slice, every slice has at least `(e - 4εn)/K²` pairs (`e = |X| ≤ n`) and
every exceptional vertex `v` has `d_X(v)/K² ± (2εn/K² + ε₀n)` pairs in every slice.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem neighboursIn_le_card' (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) (v : V) :
    neighboursIn G T v ≤ #T :=
  card_le_card fun x hx => (mem_filter.mp hx).2

theorem abs_add_sub_le {x y a b c t : ℝ} (hxy : |x - y| ≤ t) (ha : 0 ≤ a) (ha' : a ≤ c)
    (hb : 0 ≤ b) (hb' : b ≤ c) : |x + a - (y + b)| ≤ t + c := by
  rw [abs_le] at hxy ⊢
  constructor <;> linarith [hxy.1, hxy.2]

/-- **The initial slices.** -/
theorem fc_initial_slices (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {K m : ℕ} {ε₀ ε : ℝ}
    {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (hK : 0 < K)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀))
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hen : #(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) ≤ Fintype.card V) :
    ∃ τ₀ : V × V → Fin K × Fin K,
      (∀ p ∈ pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ,
        p.1 ∈ A₀ ∪ Acl (τ₀ p).1 ∧ p.2 ∈ B₀ ∪ Bcl (τ₀ p).2) ∧
      (∀ s, ((#(pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) : ℝ) -
          4 * ε * Fintype.card V) / K ^ 2 ≤
        #((pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ).filter fun p => τ₀ p = s)) ∧
      (∀ s, ∀ v ∈ A₀ ∪ B₀,
        |(edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ).filter
            fun p => τ₀ p = s) v : ℝ) -
          edgeDeg (pairs Gs (A₀ ∪ clusterUnion Acl) (A₀ ∪ clusterUnion Acl)ᶜ) v / K ^ 2| ≤
        2 * ε * Fintype.card V / K ^ 2 + ε₀ * Fintype.card V) := by
  classical
  set n := Fintype.card V with hn
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set S := A₀ ∪ A with hSdef
  set X := pairs Gs S Sᶜ with hXdef
  have hP := hS.partition
  obtain ⟨hAA₀, hAB, hAB₀, hA₀B, hA₀B₀, hBB₀, -, -, hall⟩ := fcPartition hP
  have hSc : Sᶜ = B₀ ∪ B := by
    ext x
    rw [mem_compl]
    constructor
    · intro h; exact (hall x).resolve_left h
    · intro h h'
      exact (mem_union.mp h').elim
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hA₀B₀ h'')
          (disjoint_left.mp hA₀B h''))
        (fun h'' => (mem_union.mp h).elim (disjoint_left.mp hAB₀ h'') (disjoint_left.mp hAB h''))
  obtain ⟨σ, hsym, -, hloc, hsize, hdeg⟩ := exists_slices_symm Gs hK hS hA₀ hB₀ hεn hε₀
  set τ₀ : V × V → Fin K × Fin K := fun p => σ p.1 p.2 with hτ₀
  have hslice : ∀ s : Fin K × Fin K, pairs (sliceGraph Gs σ s.1 s.2) S Sᶜ =
      X.filter fun p => τ₀ p = s := by
    intro s
    ext p
    simp only [hXdef, pairs, mem_filter, mem_univ, true_and, sliceGraph_adj, hτ₀]
    constructor
    · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4, (hsym _ _ h3).symm.trans h4⟩
  have hV₀n : (#(A₀ ∪ B₀) : ℝ) ≤ ε₀ * n := hP.card_exc
  have hA₀n : (#A₀ : ℝ) ≤ ε₀ * n := le_trans (by exact_mod_cast card_le_card subset_union_left)
    hV₀n
  have hB₀n : (#B₀ : ℝ) ≤ ε₀ * n := le_trans (by exact_mod_cast card_le_card subset_union_right)
    hV₀n
  have hK2 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith
  refine ⟨τ₀, fun p hp => ?_, fun s => ?_, fun s v hv => ?_⟩
  · -- localization
    simp only [hXdef, pairs, mem_filter, mem_univ, true_and] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    have hadj : (sliceGraph Gs σ (τ₀ p).1 (τ₀ p).2).Adj p.1 p.2 :=
      ⟨h3, rfl, (hsym _ _ h3).symm⟩
    have hl1 := hloc _ _ _ _ hadj
    have hl2 := hloc _ _ _ _ hadj.symm
    have h2' : p.2 ∈ B₀ ∪ B := by rw [← hSc]; exact h2
    have hST : Disjoint S (B₀ ∪ B) := by rw [← hSc]; exact disjoint_compl_right
    constructor
    · rcases mem_union.mp hl1 with h | h
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact mem_union_left _ h
          · exact absurd (mem_union_left _ h) (disjoint_left.mp hST h1)
        · exact mem_union_right _ h
      · exact absurd (mem_union_right _ (mem_clusterUnion.mpr ⟨_, h⟩)) (disjoint_left.mp hST h1)
    · rcases mem_union.mp hl2 with h | h
      · rcases mem_union.mp h with h | h
        · rcases mem_union.mp h with h | h
          · exact absurd h2' (disjoint_left.mp hST (mem_union_left _ h))
          · exact mem_union_left _ h
        · exact absurd h2' (disjoint_left.mp hST (mem_union_right _ (mem_clusterUnion.mpr ⟨_, h⟩)))
      · exact mem_union_right _ h
  · -- sizes
    have h := hsize s.1 s.2
    have hX' : pairs Gs (A₀ ∪ A) (B₀ ∪ B) = X := by rw [hXdef, hSc]
    have hsl : pairs (sliceGraph Gs σ s.1 s.2) (A₀ ∪ A) (B₀ ∪ B) = X.filter fun p => τ₀ p = s := by
      rw [← hslice s, hSc]
    rw [hX', hsl] at h
    have hmax : max (n : ℝ) (#X) = n := max_eq_left (by exact_mod_cast hen)
    rw [hmax] at h
    exact h
  · -- degrees at the exceptional vertices
    obtain ⟨hdA, hdB⟩ := hdeg s.1 s.2 v hv
    have hc : edgeDeg (X.filter fun p => τ₀ p = s) v =
        crossDeg (sliceGraph Gs σ s.1 s.2) S v := by
      rw [crossDeg, hslice s]
    have hc' : edgeDeg X v = crossDeg Gs S v := rfl
    rw [hc, hc']
    rcases mem_union.mp hv with hvA | hvB
    · have hvS : v ∈ S := mem_union_left _ hvA
      rw [crossDeg_of_mem _ hvS, crossDeg_of_mem _ hvS, hSc,
        neighboursIn_union_of_disjoint _ hBB₀.symm, neighboursIn_union_of_disjoint _ hBB₀.symm]
      push_cast
      have h1 := neighboursIn_le_card' (sliceGraph Gs σ s.1 s.2) B₀ v
      have h2 := neighboursIn_le_card' Gs B₀ v
      have hb : (neighboursIn Gs B₀ v : ℝ) / K ^ 2 ≤ ε₀ * n :=
        (div_le_self (Nat.cast_nonneg _) hK2).trans (le_trans (by exact_mod_cast h2) hB₀n)
      have key := abs_add_sub_le (x := (neighboursIn (sliceGraph Gs σ s.1 s.2) B v : ℝ))
        (y := (neighboursIn Gs B v : ℝ) / K ^ 2) (a := (neighboursIn (sliceGraph Gs σ s.1 s.2) B₀ v : ℝ))
        (b := (neighboursIn Gs B₀ v : ℝ) / K ^ 2) (c := ε₀ * n) hdB (Nat.cast_nonneg _)
        (le_trans (by exact_mod_cast h1) hB₀n) (by positivity) hb
      have e1 : ((neighboursIn Gs B₀ v : ℝ) + neighboursIn Gs B v) / K ^ 2 =
          (neighboursIn Gs B v : ℝ) / K ^ 2 + (neighboursIn Gs B₀ v : ℝ) / K ^ 2 := by ring
      rw [e1, show ((neighboursIn (sliceGraph Gs σ s.1 s.2) B₀ v : ℝ) +
        neighboursIn (sliceGraph Gs σ s.1 s.2) B v) = (neighboursIn (sliceGraph Gs σ s.1 s.2) B v
          : ℝ) + neighboursIn (sliceGraph Gs σ s.1 s.2) B₀ v by ring]
      exact key
    · have hvS : v ∉ S := fun h => (mem_union.mp h).elim (fun h' => disjoint_left.mp hA₀B₀ h' hvB)
        (fun h' => disjoint_left.mp hAB₀ h' hvB)
      rw [crossDeg_of_notMem _ hvS, crossDeg_of_notMem _ hvS,
        neighboursIn_union_of_disjoint _ hAA₀.symm, neighboursIn_union_of_disjoint _ hAA₀.symm]
      push_cast
      have h1 := neighboursIn_le_card' (sliceGraph Gs σ s.1 s.2) A₀ v
      have h2 := neighboursIn_le_card' Gs A₀ v
      have hb : (neighboursIn Gs A₀ v : ℝ) / K ^ 2 ≤ ε₀ * n :=
        (div_le_self (Nat.cast_nonneg _) hK2).trans (le_trans (by exact_mod_cast h2) hA₀n)
      have key := abs_add_sub_le (x := (neighboursIn (sliceGraph Gs σ s.1 s.2) A v : ℝ))
        (y := (neighboursIn Gs A v : ℝ) / K ^ 2) (a := (neighboursIn (sliceGraph Gs σ s.1 s.2) A₀ v : ℝ))
        (b := (neighboursIn Gs A₀ v : ℝ) / K ^ 2) (c := ε₀ * n) hdA (Nat.cast_nonneg _)
        (le_trans (by exact_mod_cast h1) hA₀n) (by positivity) hb
      have e1 : ((neighboursIn Gs A₀ v : ℝ) + neighboursIn Gs A v) / K ^ 2 =
          (neighboursIn Gs A v : ℝ) / K ^ 2 + (neighboursIn Gs A₀ v : ℝ) / K ^ 2 := by ring
      rw [e1, show ((neighboursIn (sliceGraph Gs σ s.1 s.2) A₀ v : ℝ) +
        neighboursIn (sliceGraph Gs σ s.1 s.2) A v) = (neighboursIn (sliceGraph Gs σ s.1 s.2) A v
          : ℝ) + neighboursIn (sliceGraph Gs σ s.1 s.2) A₀ v by ring]
      exact key

end CKLOT
