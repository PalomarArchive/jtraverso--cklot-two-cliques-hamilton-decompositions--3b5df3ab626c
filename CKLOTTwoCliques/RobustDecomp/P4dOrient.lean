/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.PairDensity

@[expose] public section

/-!
# Orientation for Corollary 2.9.5: coarse superregular pairs with balanced fine cells

In the proof of Theorem 1.3.3 (Step 4) the side `A` is split into `K` coarse clusters
`X a = ⋃_h C (h, a)`, each the union of `L` fine clusters (the cells, of size `mF`) of the
`(K L, m/L, ε₀)`-partition given by Lemma 2.4.2. The robust decomposition lemma needs an oriented
side in which every pair of different coarse clusters is superregular and in which the in- and
out-neighbourhoods of every vertex are equally spread over the `L` cells of every coarse cluster
(`UniformProfileCell`).

`exists_coarse_orientation`: orient the edges between different fine clusters by the discrepancy
signing of `exists_cluster_pair_orientation`, keep only the arcs between different coarse
clusters. The cut and degree errors of the `L²` fine pairs add up to errors `4ε₁ m²` and `2ε₁ m`
(`m = L mF`, independent of `L`), so `superregular_of_balanced` applies to the coarse pairs; the
per-fine-cluster degree balance gives the profile condition.
-/

namespace CKLOT

open Finset OverfullWork OverfullWork.PrunedCore OverfullWork.DirectedRobustExpansion
  OverfullWork.DirectedRegularPairs
open scoped Classical

universe u

variable {V : Type*} [Fintype V]

/-- The coarse cluster `X a = ⋃_h C (h, a)`. -/
noncomputable def coarseCl {L K : ℕ} (C : Fin L × Fin K → Finset V) (a : Fin K) : Finset V :=
  univ.biUnion fun h => C (h, a)

theorem mem_coarseCl {L K : ℕ} {C : Fin L × Fin K → Finset V} {a : Fin K} {v : V} :
    v ∈ coarseCl C a ↔ ∃ h, v ∈ C (h, a) := by
  simp [coarseCl]

/-- The signed arc count `2·(arcs from S to T) − (edges between S and T)`. -/
noncomputable def signedCount (D : Digraph V) (G : SimpleGraph V) (S T : Finset V) : ℝ :=
  ∑ v ∈ T, ∑ u ∈ S, ((2 : ℝ) * (if D.Adj u v then 1 else 0) - if G.Adj u v then 1 else 0)

theorem neighboursIn_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) :
    (neighboursIn G S x : ℝ) = ∑ u ∈ S, if G.Adj u x then (1 : ℝ) else 0 := by
  unfold neighboursIn
  have h : (G.neighborFinset x).filter (· ∈ S) = S.filter (fun u => G.Adj u x) := by
    ext u
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
  rw [h, card_filter]
  push_cast
  rfl

theorem signedCount_eq (D : Digraph V) (G : SimpleGraph V) (S T : Finset V) :
    signedCount D G S T =
      2 * (incidences D S T : ℝ) - (EdgeSigningWeights.incidences G S T : ℝ) := by
  rw [incidences_eq_sum]
  unfold EdgeSigningWeights.incidences signedCount
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [neighboursIn_eq_sum, mul_sum, ← sum_sub_distrib]

theorem signedCount_singleton_left (D : Digraph V) (G : SimpleGraph V) (x : V) (T : Finset V) :
    signedCount D G {x} T =
      2 * (incidences D {x} T : ℝ) - (EdgeSigningWeights.incidences G T {x} : ℝ) := by
  rw [signedCount_eq]
  have h1 : (EdgeSigningWeights.incidences G {x} T : ℝ) =
      ∑ v ∈ T, if G.Adj v x then (1 : ℝ) else 0 := by
    unfold EdgeSigningWeights.incidences
    push_cast
    refine sum_congr rfl fun v _ => ?_
    rw [neighboursIn_eq_sum, sum_singleton]
    simp only [G.adj_comm]
  have h2 : (EdgeSigningWeights.incidences G T {x} : ℝ) =
      ∑ v ∈ T, if G.Adj v x then (1 : ℝ) else 0 := by
    unfold EdgeSigningWeights.incidences
    rw [sum_singleton, neighboursIn_eq_sum]
  rw [h1, h2]

/-- Splitting the left set along a partition. -/
theorem signedCount_split_left (D : Digraph V) (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    (P : ι → Finset V) (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {S : Finset V}
    (hS : S ⊆ univ.biUnion P) (T : Finset V) :
    signedCount D G S T = ∑ i, signedCount D G (S ∩ P i) T := by
  have hSe : S = univ.biUnion fun i => S ∩ P i := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · intro hv
      obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hS hv)
      exact ⟨i, hv, hi⟩
    · rintro ⟨i, hv, -⟩; exact hv
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun i => S ∩ P i := by
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right (hP i j hij)
  unfold signedCount
  rw [sum_comm]
  conv_lhs => rw [hSe, sum_biUnion hpd]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- Splitting the right set along a partition. -/
theorem signedCount_split_right (D : Digraph V) (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    (P : ι → Finset V) (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (S : Finset V) {T : Finset V}
    (hT : T ⊆ univ.biUnion P) :
    signedCount D G S T = ∑ i, signedCount D G S (T ∩ P i) := by
  have hTe : T = univ.biUnion fun i => T ∩ P i := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · intro hv
      obtain ⟨i, -, hi⟩ := mem_biUnion.mp (hT hv)
      exact ⟨i, hv, hi⟩
    · rintro ⟨i, hv, -⟩; exact hv
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun i => T ∩ P i := by
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right (hP i j hij)
  unfold signedCount
  conv_lhs => rw [hTe, sum_biUnion hpd]

theorem signedCount_congr {D D' : Digraph V} (G : SimpleGraph V) {S T : Finset V}
    (h : ∀ u ∈ S, ∀ v ∈ T, (D.Adj u v ↔ D'.Adj u v)) :
    signedCount D G S T = signedCount D' G S T := by
  unfold signedCount
  refine sum_congr rfl fun v hv => sum_congr rfl fun u hu => ?_
  rw [if_congr (h u hu v hv) rfl rfl]

/-- An entry of a family of reals lying in `[lo, hi]` is within `hi - lo` of the average. -/
theorem abs_sub_avg_le {L : ℕ} (hL : 0 < L) (c : Fin L → ℝ) {lo hi : ℝ}
    (hc : ∀ h, lo ≤ c h ∧ c h ≤ hi) (h : Fin L) :
    |c h - (∑ h', c h') / L| ≤ hi - lo := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hs1 : (L : ℝ) * lo ≤ ∑ h', c h' := by
    have := Finset.card_nsmul_le_sum univ c lo (fun h' _ => (hc h').1)
    simpa [nsmul_eq_mul] using this
  have hs2 : ∑ h', c h' ≤ (L : ℝ) * hi := by
    have := Finset.sum_le_card_nsmul univ c hi (fun h' _ => (hc h').2)
    simpa [nsmul_eq_mul] using this
  have ha1 : lo ≤ (∑ h', c h') / L := by rw [le_div_iff₀ hLR]; linarith
  have ha2 : (∑ h', c h') / L ≤ hi := by rw [div_le_iff₀ hLR]; linarith
  rw [abs_le]
  constructor <;> linarith [(hc h).1, (hc h).2]

/-- **Orientation of a side for Corollary 2.9.5.** -/
theorem exists_coarse_orientation (ε' : ℝ) (hε' : 0 < ε') (hε'1 : ε' ≤ 1) (ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {L K mF : ℕ}
      (C : Fin L × Fin K → Finset V) (μ : ℝ), 0 < L → 0 ≤ μ → μ ≤ ε'^2/4 → μ ≤ ε₀/4 →
      N ≤ mF →
      (∀ x y, x ≠ y → Disjoint (C x) (C y)) → (∀ x, #(C x) = mF) →
      (∀ x y, x ≠ y → ∀ v ∈ C y, (1-μ)*mF ≤ (neighboursIn G (C x) v:ℝ)) →
      ∃ D : Digraph V,
        (∀ u v, D.Adj u v → G.Adj u v ∧ ∃ a b, a ≠ b ∧ u ∈ coarseCl C a ∧ v ∈ coarseCl C b) ∧
        (∀ u v, ¬ (D.Adj u v ∧ D.Adj v u)) ∧
        (∀ a b, a ≠ b → ∀ u ∈ coarseCl C a, ∀ v ∈ coarseCl C b, G.Adj u v →
          D.Adj u v ∨ D.Adj v u) ∧
        (∀ a b, a ≠ b → IsSuperregularPair D ε' (1/2) (coarseCl C a) (coarseCl C b)) ∧
        ∀ x, UniformProfileCell (inProfile D) (coarseCl C x.2) (C x) L ε₀ ∧
          UniformProfileCell (outProfile D) (coarseCl C x.2) (C x) L ε₀ := by
  set ε₁ : ℝ := min (ε'^3/16) (ε₀/16) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁a : ε₁ ≤ ε'^3/16 := min_le_left _ _
  have hε₁b : ε₁ ≤ ε₀/16 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := exists_cluster_pair_orientation.{u} ε₁ hε₁0
  refine ⟨N₀ + 1, ?_⟩
  intro V _ G L K mF C μ hL hμ0 hμ hμ₀ hNm hDis hSize hMiss
  have hmF : 0 < mF := by omega
  let e : Fin (L * K) ≃ Fin L × Fin K := finProdFinEquiv.symm
  let C' : Fin (L * K) → Finset V := fun i => C (e i)
  have hDis' : ∀ i j, i ≠ j → Disjoint (C' i) (C' j) := fun i j hij =>
    hDis _ _ (fun h => hij (e.injective h))
  have hUnion : ∀ x y, x ≠ y → #(C x ∪ C y) = 2 * mF := by
    intro x y hxy
    rw [card_union_of_disjoint (hDis x y hxy), hSize, hSize]; ring
  obtain ⟨D₀, hArc, hAnti, hTot, hIn, hOut, hCut⟩ := hN₀ G C' hDis' (fun i j hij => by
    rw [hUnion _ _ (fun h => hij (e.injective h))]; omega)
  -- the fine estimates, indexed by `Fin L × Fin K`
  have hUR : ∀ x y, x ≠ y → (#(C x ∪ C y) : ℝ) = 2 * mF := by
    intro x y hxy; rw [hUnion x y hxy]; push_cast; ring
  have hInF : ∀ x y, x ≠ y → ∀ v ∈ C y,
      |signedCount D₀ G (C x) {v}| < ε₁ * (2 * mF) := by
    intro x y hxy v hv
    have h := hIn (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)) v
      (by simpa [C'] using hv)
    simp only [C', Equiv.apply_symm_apply] at h
    rw [hUR x y hxy] at h
    rw [signedCount_eq]
    exact h
  have hOutF : ∀ x y, x ≠ y → ∀ v ∈ C x,
      |signedCount D₀ G {v} (C y)| < ε₁ * (2 * mF) := by
    intro x y hxy v hv
    have h := hOut (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)) v
      (by simpa [C'] using hv)
    simp only [C', Equiv.apply_symm_apply] at h
    rw [hUR x y hxy] at h
    rw [signedCount_singleton_left]
    exact h
  have hCutF : ∀ x y, x ≠ y → ∀ S ⊆ C x, ∀ T ⊆ C y,
      |signedCount D₀ G S T| < ε₁ * (2 * mF) ^ 2 := by
    intro x y hxy S hS T hT
    have h := hCut (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h)) S
      (by simpa [C'] using hS) T (by simpa [C'] using hT)
    simp only [C', Equiv.apply_symm_apply] at h
    rw [hUR x y hxy] at h
    rw [signedCount_eq]
    exact h
  -- coarse clusters
  set X : Fin K → Finset V := coarseCl C with hXdef
  have hXdis : ∀ a b, a ≠ b → Disjoint (X a) (X b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    obtain ⟨h, hh⟩ := mem_coarseCl.mp hva
    obtain ⟨h', hh'⟩ := mem_coarseCl.mp hvb
    exact Finset.disjoint_left.mp (hDis (h, a) (h', b) (by simp [hab])) hh hh'
  have hXsize : ∀ a, #(X a) = L * mF := by
    intro a
    rw [hXdef, coarseCl, card_biUnion (fun h _ h' _ hne => hDis _ _ (by simp [hne]))]
    simp [hSize]
  have hPa : ∀ a, ∀ h h' : Fin L, h ≠ h' → Disjoint (C (h, a)) (C (h', a)) :=
    fun a h h' hne => hDis _ _ (by simp [hne])
  -- the coarse orientation
  let D : Digraph V := ⟨fun u v => D₀.Adj u v ∧ ∃ a b, a ≠ b ∧ u ∈ X a ∧ v ∈ X b⟩
  have hDD₀ : ∀ a b, a ≠ b → ∀ u ∈ X a, ∀ v ∈ X b, (D.Adj u v ↔ D₀.Adj u v) := by
    intro a b hab u hu v hv
    exact ⟨fun h => h.1, fun h => ⟨h, a, b, hab, hu, hv⟩⟩
  have hpos : (0 : ℝ) < mF := by exact_mod_cast hmF
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hincG1 : ∀ (S : Finset V) (y : V),
      (EdgeSigningWeights.incidences G S {y} : ℝ) = neighboursIn G S y := by
    intro S y
    unfold EdgeSigningWeights.incidences
    rw [sum_singleton]
  have hnbX : ∀ a (y : V),
      (neighboursIn G (X a) y : ℝ) = ∑ h, (neighboursIn G (C (h, a)) y : ℝ) := by
    intro a y
    rw [neighboursIn_eq_sum, hXdef, coarseCl,
      sum_biUnion (fun h _ h₂ _ hne => hPa a h h₂ hne)]
    refine sum_congr rfl fun h _ => ?_
    rw [neighboursIn_eq_sum]
  have hmemX : ∀ {a : Fin K} {v : V}, v ∈ X a → ∃ h, v ∈ C (h, a) := fun hv =>
    mem_coarseCl.mp hv
  -- every vertex of `X b` has at least `(1 - μ) L mF` neighbours in `X a`, `a ≠ b`
  have hMissX : ∀ a b, a ≠ b → ∀ y ∈ X b,
      (1 - μ) * ((L * mF : ℕ) : ℝ) ≤ (neighboursIn G (X a) y : ℝ) := by
    intro a b hab y hy
    obtain ⟨h₁, hh₁⟩ := hmemX hy
    rw [hnbX]
    have := Finset.card_nsmul_le_sum univ (fun h => (neighboursIn G (C (h, a)) y : ℝ))
      ((1 - μ) * mF) (fun h _ => hMiss (h, a) (h₁, b) (by simp [hab]) y hh₁)
    simp only [nsmul_eq_mul, card_univ, Fintype.card_fin] at this
    push_cast
    nlinarith
  have hnbXle : ∀ a (y : V), (neighboursIn G (X a) y : ℝ) ≤ ((L * mF : ℕ) : ℝ) := by
    intro a y
    rw [← hXsize a]
    exact_mod_cast neighboursIn_le_card G (X a) y
  -- the coarse signed counts
  have hsplit : ∀ a b, a ≠ b → ∀ S ⊆ X a, ∀ T ⊆ X b,
      signedCount D G S T = ∑ h, ∑ h₁, signedCount D₀ G (S ∩ C (h, a)) (T ∩ C (h₁, b)) := by
    intro a b hab S hS T hT
    rw [signedCount_split_left D G (fun h => C (h, a)) (hPa a) hS]
    refine sum_congr rfl fun h _ => ?_
    rw [signedCount_split_right D G (fun h₁ => C (h₁, b)) (hPa b) _ hT]
    refine sum_congr rfl fun h₁ _ => ?_
    exact signedCount_congr G fun u hu v hv =>
      hDD₀ a b hab u (hS (mem_inter.mp hu).1) v (hT (mem_inter.mp hv).1)
  have hne : (univ : Finset (Fin L)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hL⟩⟩
  have hcutX : ∀ a b, a ≠ b → ∀ S ⊆ X a, ∀ T ⊆ X b,
      |signedCount D G S T| < 4 * ε₁ * ((L * mF : ℕ) : ℝ) ^ 2 := by
    intro a b hab S hS T hT
    rw [hsplit a b hab S hS T hT]
    calc |∑ h, ∑ h₁, signedCount D₀ G (S ∩ C (h, a)) (T ∩ C (h₁, b))|
        ≤ ∑ h, |∑ h₁, signedCount D₀ G (S ∩ C (h, a)) (T ∩ C (h₁, b))| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ h, ∑ h₁, |signedCount D₀ G (S ∩ C (h, a)) (T ∩ C (h₁, b))| :=
          sum_le_sum fun h _ => abs_sum_le_sum_abs _ _
      _ < ∑ _h : Fin L, ∑ _h₁ : Fin L, ε₁ * (2 * mF) ^ 2 := by
          apply sum_lt_sum_of_nonempty hne
          intro h _
          apply sum_lt_sum_of_nonempty hne
          intro h₁ _
          exact hCutF (h, a) (h₁, b) (by simp [hab]) _ inter_subset_right _ inter_subset_right
      _ = 4 * ε₁ * ((L * mF : ℕ) : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hsubC : ∀ a h, C (h, a) ⊆ X a := fun a h =>
    subset_biUnion_of_mem (fun h => C (h, a)) (mem_univ h)
  have hinX : ∀ a b, a ≠ b → ∀ y ∈ X b,
      |signedCount D G (X a) {y}| < 2 * ε₁ * ((L * mF : ℕ) : ℝ) := by
    intro a b hab y hy
    obtain ⟨h₁, hh₁⟩ := hmemX hy
    rw [signedCount_split_left D G (fun h => C (h, a)) (hPa a) (S := X a) (fun _ hv => hv)]
    calc |∑ h, signedCount D G (X a ∩ C (h, a)) {y}|
        ≤ ∑ h, |signedCount D G (X a ∩ C (h, a)) {y}| := abs_sum_le_sum_abs _ _
      _ < ∑ _h : Fin L, ε₁ * (2 * mF) := by
          apply sum_lt_sum_of_nonempty hne
          intro h _
          rw [inter_eq_right.mpr (hsubC a h), signedCount_congr G fun u hu v hv =>
            hDD₀ a b hab u (hsubC a h hu) v (by rw [mem_singleton.mp hv]; exact hy)]
          exact hInF (h, a) (h₁, b) (by simp [hab]) y hh₁
      _ = 2 * ε₁ * ((L * mF : ℕ) : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have houtX : ∀ a b, a ≠ b → ∀ x ∈ X a,
      |signedCount D G {x} (X b)| < 2 * ε₁ * ((L * mF : ℕ) : ℝ) := by
    intro a b hab x hx
    obtain ⟨h, hh⟩ := hmemX hx
    rw [signedCount_split_right D G (fun h₁ => C (h₁, b)) (hPa b) _ (T := X b) (fun _ hv => hv)]
    calc |∑ h₁, signedCount D G {x} (X b ∩ C (h₁, b))|
        ≤ ∑ h₁, |signedCount D G {x} (X b ∩ C (h₁, b))| := abs_sum_le_sum_abs _ _
      _ < ∑ _h : Fin L, ε₁ * (2 * mF) := by
          apply sum_lt_sum_of_nonempty hne
          intro h₁ _
          rw [inter_eq_right.mpr (hsubC b h₁), signedCount_congr G fun u hu v hv =>
            hDD₀ a b hab u (by rw [mem_singleton.mp hu]; exact hx) v (hsubC b h₁ hv)]
          exact hOutF (h, a) (h₁, b) (by simp [hab]) x hh
      _ = 2 * ε₁ * ((L * mF : ℕ) : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hm0 : 0 < L * mF := Nat.mul_pos hL hmF
  have hmR : (0 : ℝ) < ((L * mF : ℕ) : ℝ) := by exact_mod_cast hm0
  have h4ε : 4 * ε₁ ≤ ε'^3/4 := by linarith
  -- arcs into (out of) `y` from (to) `X a` only if `y` lies in another coarse cluster
  have hprofIn0 : ∀ a (y : V), (∀ b, b ≠ a → y ∉ X b) → X a ∩ inProfile D y = ∅ := by
    intro a y hy
    ext u
    simp only [mem_inter, inProfile, mem_filter, mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hu hD
    obtain ⟨a₁, b₁, hab₁, hu₁, hy₁⟩ := hD.2
    have ha₁ : a₁ = a := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hXdis a₁ a hne') hu₁ hu
    subst ha₁
    exact hy b₁ (fun h => hab₁ h.symm) hy₁
  have hprofOut0 : ∀ a (y : V), (∀ b, b ≠ a → y ∉ X b) → X a ∩ outProfile D y = ∅ := by
    intro a y hy
    ext u
    simp only [mem_inter, outProfile, mem_filter, mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hu hD
    obtain ⟨a₁, b₁, hab₁, hy₁, hu₁⟩ := hD.2
    have hb₁ : b₁ = a := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hXdis b₁ a hne') hu₁ hu
    subst hb₁
    exact hy a₁ hab₁ hy₁
  have hprofSum : ∀ a (Q : Finset V),
      profileCount (X a) Q = ∑ h, profileCount (C (h, a)) Q := by
    intro a Q
    unfold profileCount
    have : X a ∩ Q = univ.biUnion fun h => C (h, a) ∩ Q := by
      rw [hXdef, coarseCl, biUnion_inter]
    rw [this, card_biUnion (fun h _ h₁ _ hne' =>
      Disjoint.mono inter_subset_left inter_subset_left (hPa a h h₁ hne'))]
    push_cast; rfl
  have hprofile : ∀ (c : Fin L → ℝ) (h : Fin L),
      (∀ h₂, (1 - μ - 2 * ε₁) * mF / 2 ≤ c h₂ ∧ c h₂ ≤ (1 + 2 * ε₁) * mF / 2) →
      |c h - (∑ h₂, c h₂) / L| ≤ ε₀ * ((∑ h₂, c h₂) / L) := by
    intro c h hc
    have hav := abs_sub_avg_le hL c hc h
    have hlo : (1 - μ - 2 * ε₁) * mF / 2 ≤ (∑ h₂, c h₂) / L := by
      rw [le_div_iff₀ hLR]
      have := Finset.card_nsmul_le_sum univ c _ (fun h₂ _ => (hc h₂).1)
      simp only [nsmul_eq_mul, card_univ, Fintype.card_fin] at this
      linarith
    have h1 : (1 + 2 * ε₁) * mF / 2 - (1 - μ - 2 * ε₁) * mF / 2 = (μ + 4 * ε₁) * mF / 2 := by
      ring
    rw [h1] at hav
    have hb1 : μ + 4 * ε₁ ≤ ε₀ / 2 := by linarith
    have hb2 : 1 / 2 ≤ 1 - μ - 2 * ε₁ := by
      have : ε₀ / 4 ≤ 1 / 4 := by linarith
      linarith
    have hb3 : (μ + 4 * ε₁) * mF / 2 ≤ ε₀ * ((1 - μ - 2 * ε₁) * mF / 2) := by
      have h3 : ε₀ / 2 ≤ ε₀ * (1 - μ - 2 * ε₁) := by nlinarith
      have h4 : (μ + 4 * ε₁) * mF ≤ ε₀ * (1 - μ - 2 * ε₁) * mF :=
        mul_le_mul_of_nonneg_right (hb1.trans h3) hpos.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hlo hε₀.le
    linarith
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact ⟨(hArc u v huv.1).1, huv.2⟩
  · intro u v ⟨h1, h2⟩
    exact hAnti u v ⟨h1.1, h2.1⟩
  · intro a b hab u hu v hv huv
    obtain ⟨h, hh⟩ := hmemX hu
    obtain ⟨h₁, hh₁⟩ := hmemX hv
    have hne' : e.symm (h, a) ≠ e.symm (h₁, b) := fun heq =>
      hab (congrArg Prod.snd (e.symm.injective heq))
    rcases hTot _ _ hne' u (by simpa [C'] using hh) v (by simpa [C'] using hh₁) huv with
      h1 | h1
    · exact Or.inl ⟨h1, a, b, hab, hu, hv⟩
    · exact Or.inr ⟨h1, b, a, fun h => hab h.symm, hv, hu⟩
  · intro a b hab
    apply superregular_of_balanced hm0 (hXsize a) (hXsize b) hε' hε'1 hμ0 hμ
      (by positivity) h4ε
    · intro S hS T hT
      exact incidences_lower_of_missing G (hXsize a) hS (fun y hy => hMissX a b hab y (hT hy))
    · intro S _ T _
      exact incidences_upper G S T
    · intro S hS T hT
      rw [← signedCount_eq]
      exact hcutX a b hab S hS T hT
    · intro x hx
      rw [hincG1]
      exact ⟨hMissX b a (fun h => hab h.symm) x hx, hnbXle b x⟩
    · intro y hy
      rw [hincG1]
      exact ⟨hMissX a b hab y hy, hnbXle a y⟩
    · intro x hx
      rw [← signedCount_singleton_left]
      exact (houtX a b hab x hx).trans_le (by nlinarith)
    · intro y hy
      have := hinX a b hab y hy
      rw [signedCount_eq] at this
      exact this.trans_le (by nlinarith)
  · rintro ⟨h, a⟩
    constructor
    · intro y hy
      by_cases hyb : ∃ b, b ≠ a ∧ y ∈ X b
      · obtain ⟨b, hba, hyb⟩ := hyb
        obtain ⟨h₁, hh₁⟩ := hmemX hyb
        let c : Fin L → ℝ := fun h₂ => profileCount (C (h₂, a)) (inProfile D y)
        have hc : ∀ h₂, (1 - μ - 2 * ε₁) * mF / 2 ≤ c h₂ ∧ c h₂ ≤ (1 + 2 * ε₁) * mF / 2 := by
          intro h₂
          have hab' : (h₂, a) ≠ (h₁, b) := fun heq => hba (congrArg Prod.snd heq).symm
          have hs := hInF (h₂, a) (h₁, b) hab' y hh₁
          have hcong := signedCount_congr (D := D) (D' := D₀) G (S := C (h₂, a)) (T := {y})
            fun u hu v hv => hDD₀ a b (fun h => hba h.symm) u (hsubC a h₂ hu) v
              (by rw [mem_singleton.mp hv]; exact hyb)
          rw [← hcong, signedCount_eq, hincG1, incidences_singleton_right] at hs
          have hlow := hMiss (h₂, a) (h₁, b) hab' y hh₁
          have hup : (neighboursIn G (C (h₂, a)) y : ℝ) ≤ mF := by
            rw [← hSize (h₂, a)]; exact_mod_cast neighboursIn_le_card G _ y
          rw [abs_lt] at hs
          constructor <;> simp only [c] <;> nlinarith
        have := hprofile c h hc
        simp only [c] at this
        rw [hprofSum a]
        exact this
      · push Not at hyb
        exfalso
        have h0 := hprofIn0 a y (fun b hb => hyb b hb)
        unfold profileCount at hy
        rw [h0, card_empty, Nat.cast_zero, hXsize] at hy
        have : (0 : ℝ) < ε₀ * ((L * mF : ℕ) : ℝ) := by positivity
        linarith
    · intro y hy
      by_cases hyb : ∃ b, b ≠ a ∧ y ∈ X b
      · obtain ⟨b, hba, hyb⟩ := hyb
        obtain ⟨h₁, hh₁⟩ := hmemX hyb
        let c : Fin L → ℝ := fun h₂ => profileCount (C (h₂, a)) (outProfile D y)
        have hc : ∀ h₂, (1 - μ - 2 * ε₁) * mF / 2 ≤ c h₂ ∧ c h₂ ≤ (1 + 2 * ε₁) * mF / 2 := by
          intro h₂
          have hab' : (h₂, a) ≠ (h₁, b) := fun heq => hba (congrArg Prod.snd heq).symm
          have hs := hOutF (h₁, b) (h₂, a) hab'.symm y hh₁
          have hcong := signedCount_congr (D := D) (D' := D₀) G (S := {y}) (T := C (h₂, a))
            fun u hu v hv => hDD₀ b a hba u (by rw [mem_singleton.mp hu]; exact hyb) v
              (hsubC a h₂ hv)
          rw [← hcong, signedCount_singleton_left, hincG1, incidences_singleton_left] at hs
          have hlow := hMiss (h₂, a) (h₁, b) hab' y hh₁
          have hup : (neighboursIn G (C (h₂, a)) y : ℝ) ≤ mF := by
            rw [← hSize (h₂, a)]; exact_mod_cast neighboursIn_le_card G _ y
          rw [abs_lt] at hs
          constructor <;> simp only [c] <;> nlinarith
        have := hprofile c h hc
        simp only [c] at this
        rw [hprofSum a]
        exact this
      · push Not at hyb
        exfalso
        have h0 := hprofOut0 a y (fun b hb => hyb b hb)
        unfold profileCount at hy
        rw [h0, card_empty, Nat.cast_zero, hXsize] at hy
        have : (0 : ℝ) < ε₀ * ((L * mF : ℕ) : ℝ) := by positivity
        linarith

end CKLOT
