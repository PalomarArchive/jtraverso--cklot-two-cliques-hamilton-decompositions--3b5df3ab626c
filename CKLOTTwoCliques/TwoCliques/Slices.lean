/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ManyHES
public import CKLOTTwoCliques.TwoCliques.Scheme

/-!
# Localized slices of an exceptional scheme (CKLOT, Lemma 2.5.2)

* `exists_balanced_sizes`: `N` split into `|I|` parts of sizes `⌊N/|I|⌋` or `⌊N/|I|⌋ + 1`.
* `exists_star_split`: a set `W` (of edges) can be partitioned into parts of prescribed sizes so
  that every "star" `S_x ⊆ W` (`x ∈ ι`) meets every part in `(size/|W|) |S_x| ± t`, provided
  `|ι| · max |S_x| < t²` (Chebyshev's inequality for random subsets of fixed size,
  `probability_weighted_dev_le`, and the union bound `exists_partition_avoiding` of
  PALOMAR-2026-11-22-000032).
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore OverfullWork.UniformSubsetSampling

theorem card_filter_val_lt {K r : ℕ} (h : r ≤ K) :
    #((univ : Finset (Fin K)).filter fun j => j.val < r) = r := by
  have hm : ((univ : Finset (Fin K)).filter fun j => j.val < r).map Fin.valEmbedding = range r := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, hm, card_range]

/-- `N` objects can be split into `|I|` parts whose sizes differ by at most one. -/
theorem exists_balanced_sizes {I : Type*} [Fintype I] (hI : 0 < Fintype.card I) (N : ℕ) :
    ∃ size : I → ℕ, ∑ i, size i = N ∧
      ∀ i, N / Fintype.card I ≤ size i ∧ size i ≤ N / Fintype.card I + 1 := by
  classical
  set c := Fintype.card I with hc
  let e := Fintype.equivFin I
  refine ⟨fun i => N / c + if (e i).val < N % c then 1 else 0, ?_,
    fun i => ⟨by beta_reduce; split_ifs <;> omega, by beta_reduce; split_ifs <;> omega⟩⟩
  have hcount : #((univ : Finset I).filter fun i => (e i).val < N % c) = N % c := by
    refine (?_ : _ = #((univ : Finset (Fin c)).filter fun j => j.val < N % c)).trans
      (card_filter_val_lt (Nat.mod_lt _ hI).le)
    rw [← card_map e.toEmbedding]
    congr 1
    ext j
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨e.symm j, by simpa using hj, by simp⟩
  rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_boole, hcount, ← hc]
  simp only [Nat.cast_id]
  have := Nat.div_add_mod N c
  linarith

/-- **Star-balanced partitions.** If `|ι| · D < t²` and every star `S_x` has at most `D`
elements, then `W` has a partition into parts of the prescribed sizes in which every star meets
the `i`-th part in `(size i / |W|) |S_x| ± t`. -/
theorem exists_star_split {W I ι : Type*} [Fintype W] [DecidableEq W] [Fintype I] [Fintype ι]
    (size : I → ℕ) (hsize : ∑ i, size i = Fintype.card W) (star : ι → Finset W) {D t : ℝ}
    (ht : 1 < t) (hstar : ∀ x, (#(star x) : ℝ) ≤ D) (hcheb : Fintype.card ι * D < t ^ 2) :
    ∃ rank : W → I, (∀ i, #(slice rank i) = size i) ∧
      ∀ x i, |(#(slice rank i ∩ star x) : ℝ) - size i / Fintype.card W * #(star x)| < t := by
  classical
  have hk : ∀ i, size i ≤ Fintype.card W := fun i =>
    hsize ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  by_cases hW : 2 ≤ Fintype.card W
  · have hW0 : (0 : ℝ) < Fintype.card W := by exact_mod_cast (by omega : 0 < Fintype.card W)
    let w : ι → W → ℝ := fun x u => if u ∈ star x then 1 else 0
    have hsumw : ∀ x (X : Finset W), ∑ u ∈ X, w x u = #(X ∩ star x) := by
      intro x X
      simp only [w, sum_boole, filter_mem_eq_inter]
    have hsq : ∀ x, ∑ u, w x u ^ 2 = #(star x) := by
      intro x
      have : ∀ u, w x u ^ 2 = w x u := fun u => by simp only [w]; split_ifs <;> norm_num
      simp only [this]
      rw [hsumw, univ_inter]
    let bad : I → Finset W → Prop := fun i X =>
      ∃ x, t ≤ |∑ u ∈ X, w x u - (size i : ℝ) / Fintype.card W * ∑ u, w x u|
    have ht0 : 0 < t := by linarith
    have hP : ∀ i, probability (size i) (bad i) ≤
        (size i : ℝ) / Fintype.card W * (Fintype.card ι * D) / t ^ 2 := by
      intro i
      refine (probability_exists_le _ _).trans ?_
      calc ∑ x, probability (size i) (fun X =>
            t ≤ |∑ u ∈ X, w x u - (size i : ℝ) / Fintype.card W * ∑ u, w x u|)
          ≤ ∑ x : ι, (size i : ℝ) / Fintype.card W * (∑ u, w x u ^ 2) / t ^ 2 :=
            sum_le_sum fun x _ => probability_weighted_dev_le (size i) hW (hk i) (w x) ht0
        _ ≤ ∑ _x : ι, (size i : ℝ) / Fintype.card W * D / t ^ 2 := by
            refine sum_le_sum fun x _ => ?_
            rw [hsq x]
            have : 0 ≤ (size i : ℝ) / Fintype.card W := by positivity
            gcongr
            exact hstar x
        _ = (size i : ℝ) / Fintype.card W * (Fintype.card ι * D) / t ^ 2 := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            ring
    have hBad : ∑ i, probability (size i) (bad i) < 1 := by
      calc ∑ i, probability (size i) (bad i)
          ≤ ∑ i, (size i : ℝ) / Fintype.card W * (Fintype.card ι * D) / t ^ 2 :=
            sum_le_sum fun i _ => hP i
        _ = (Fintype.card ι * D) / t ^ 2 := by
            have hs' : ∑ i, (size i : ℝ) = Fintype.card W := by exact_mod_cast hsize
            simp_rw [div_eq_mul_inv]
            rw [← sum_mul, ← sum_mul, ← sum_mul, hs', mul_inv_cancel₀ hW0.ne', one_mul]
        _ < 1 := (div_lt_one (by positivity)).mpr hcheb
    obtain ⟨rank, hrank⟩ := exists_partition_avoiding size hsize bad hBad
    refine ⟨rank, fun i => (hrank i).1, fun x i => ?_⟩
    have h := (hrank i).2
    simp only [bad, not_exists, not_le] at h
    have h' := h x
    rw [hsumw, hsumw, univ_inter] at h'
    exact h'
  · obtain ⟨rank, hrank⟩ := exists_partition_avoiding size hsize (fun _ _ => False) (by
      simp [probability])
    refine ⟨rank, fun i => (hrank i).1, fun x i => ?_⟩
    have hW1 : Fintype.card W ≤ 1 := by omega
    have h1 : (#(slice rank i ∩ star x) : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_univ _).trans hW1
    have h0 : (0 : ℝ) ≤ #(slice rank i ∩ star x) := Nat.cast_nonneg _
    have h2 : (size i : ℝ) / Fintype.card W * #(star x) ≤ 1 := by
      have hs : (size i : ℝ) / Fintype.card W ≤ 1 := by
        rcases Nat.eq_zero_or_pos (Fintype.card W) with h | h
        · rw [h]; simp
        · exact div_le_one_of_le₀ (by exact_mod_cast hk i) (Nat.cast_nonneg _)
      have hs' : (#(star x) : ℝ) ≤ 1 := by exact_mod_cast (card_le_univ _).trans hW1
      calc (size i : ℝ) / Fintype.card W * #(star x) ≤ 1 * 1 :=
            mul_le_mul hs hs' (Nat.cast_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h3 : (0 : ℝ) ≤ (size i : ℝ) / Fintype.card W * #(star x) := by positivity
    rw [abs_sub_lt_iff]
    constructor <;> linarith

/-! ### Counting pairs -/

section PairCounts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_pairs_union_left {S₁ S₂ : Finset V} (h : Disjoint S₁ S₂) (T : Finset V) :
    #(pairs G (S₁ ∪ S₂) T) = #(pairs G S₁ T) + #(pairs G S₂ T) := by
  rw [card_pairs, card_pairs, card_pairs, sum_union h]

theorem card_pairs_union_right (S : Finset V) {T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    #(pairs G S (T₁ ∪ T₂)) = #(pairs G S T₁) + #(pairs G S T₂) := by
  rw [card_pairs_comm, card_pairs_union_left G h, card_pairs_comm G T₁, card_pairs_comm G T₂]

theorem card_pairs_mono {S S' T T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    #(pairs G S T) ≤ #(pairs G S' T') :=
  card_le_card fun p hp => by
    simp only [pairs, mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨hS hp.1, hT hp.2.1, hp.2.2⟩

end PairCounts

/-- `N / c` rounded down is at least `N / c - 1`, in the form `N ≤ (⌊N / c⌋ + 1) c`. -/
theorem le_nat_div_add_one_mul {N c : ℕ} (hc : 0 < c) : (N : ℝ) ≤ ((N / c : ℕ) + 1) * c := by
  have h := Nat.div_add_mod N c
  have hr := Nat.mod_lt N hc
  have h' : (N : ℝ) = c * (N / c : ℕ) + (N % c : ℕ) := by exact_mod_cast h.symm
  have hr' : ((N % c : ℕ) : ℝ) < c := by exact_mod_cast hr
  nlinarith

/-- A part of size `⌊N / c⌋` or `⌊N / c⌋ + 1` meets a star of size `d ≤ N` in
`(s / N) d = d / c ± 1` elements on average. -/
theorem abs_part_star_le {N s d c : ℕ} (hc : 0 < c) (hs1 : N / c ≤ s) (hs2 : s ≤ N / c + 1)
    (hd : d ≤ N) : |(s : ℝ) / N * d - d / c| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : d = 0 := by omega
    subst this
    simp
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hq1 : ((N / c : ℕ) : ℝ) ≤ (N : ℝ) / c := Nat.cast_div_le
  have hq2 : (N : ℝ) / c ≤ (N / c : ℕ) + 1 := by
    rw [div_le_iff₀ hcR]; exact le_nat_div_add_one_mul hc
  have hs1' : ((N / c : ℕ) : ℝ) ≤ s := by exact_mod_cast hs1
  have hs2' : (s : ℝ) ≤ (N / c : ℕ) + 1 := by exact_mod_cast hs2
  have hkey : |(s : ℝ) - N / c| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hdN : (d : ℝ) / N ≤ 1 := by
    rw [div_le_one hNR]; exact_mod_cast hd
  have hdN0 : (0 : ℝ) ≤ d / N := by positivity
  have he : (s : ℝ) / N * d - d / c = d / N * (s - N / c) := by
    field_simp
  rw [he, abs_mul, abs_of_nonneg hdN0]
  calc (d : ℝ) / N * |(s : ℝ) - N / c| ≤ 1 * 1 :=
        mul_le_mul hdN hkey (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

section SplitPairs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Random partitions of the edges between `S` and `T`** (proof of Lemma 2.5.2): the pairs
from `S` to `T` can be split into `|I|` parts of size at least `⌊e(S, T)/|I|⌋` so that every
`x ∈ S` has `d(x, T) / |I| ± (t + 1)` neighbours in `T` through each part, provided
`|S| n < t²`. -/
theorem exists_split_pairs (S T : Finset V) {I : Type*} [Fintype I] [DecidableEq I] (d : I)
    {t : ℝ} (ht : 1 < t) (hcheb : (#S : ℝ) * Fintype.card V < t ^ 2) :
    ∃ ρ : V × V → I,
      (∀ j, #(pairs G S T) / Fintype.card I ≤ #((pairs G S T).filter fun p => ρ p = j)) ∧
      ∀ x ∈ S, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ T ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G T x / Fintype.card I| < t + 1 := by
  classical
  have hI : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨d⟩
  set E := pairs G S T with hEdef
  obtain ⟨size, hsum, hsz⟩ := exists_balanced_sizes hI (Fintype.card E)
  let star : S → Finset E := fun x => univ.filter fun p => p.1.1 = x.1
  have hstarc : ∀ x : S, #(star x) = neighboursIn G T x.1 := by
    intro x
    unfold neighboursIn
    refine card_bij (fun p _ => p.1.2) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun w hw => ?_)
    · simp only [star, mem_filter, mem_univ, true_and] at hp
      have h := p.2
      simp only [hEdef, pairs, mem_filter, mem_univ, true_and] at h
      simp only [mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨hp ▸ h.2.2, h.2.1⟩
    · simp only [star, mem_filter, mem_univ, true_and] at hp hq
      exact Subtype.ext (Prod.ext (hp.trans hq.symm) h)
    · simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
      have hmem : (x.1, w) ∈ E := by
        simp only [hEdef, pairs, mem_filter, mem_univ, true_and]
        exact ⟨x.2, hw.2, hw.1⟩
      exact ⟨⟨(x.1, w), hmem⟩, by simp [star], rfl⟩
  have hstarE : ∀ x : S, #(star x) ≤ Fintype.card E := fun x => card_le_univ _
  obtain ⟨rank, hrank1, hrank2⟩ := exists_star_split size hsum star (D := Fintype.card V) ht
    (fun x => by
      rw [hstarc]
      exact_mod_cast (DenseHamDecomp.neighboursIn_le_card G T x.1).trans (card_le_univ T))
    (by rw [Fintype.card_coe]; exact hcheb)
  let ρ : V × V → I := fun p => if h : p ∈ E then rank ⟨p, h⟩ else d
  have hρ : ∀ p : E, ρ p.1 = rank p := fun p => by simp [ρ, p.2]
  refine ⟨ρ, fun j => ?_, fun x hx j => ?_⟩
  · have hc : #(E.filter fun p => ρ p = j) = #(slice rank j) := by
      refine (card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q _ q' _ h => Subtype.ext h)
        (fun p hp => ?_)).symm
      · simp only [mem_slice] at hq
        simp only [mem_filter]
        exact ⟨q.2, (hρ q).trans hq⟩
      · simp only [mem_filter] at hp
        exact ⟨⟨p, hp.1⟩, by simp only [mem_slice]; rw [← hρ ⟨p, hp.1⟩]; exact hp.2, rfl⟩
    rw [hc, hrank1 j, ← Fintype.card_coe E]
    exact (hsz j).1
  · have hc : #((G.neighborFinset x).filter fun w => w ∈ T ∧ ρ (x, w) = j) =
        #(slice rank j ∩ star ⟨x, hx⟩) := by
      refine (card_bij (fun q _ => q.1.2) (fun q hq => ?_) (fun q hq q' hq' h => ?_)
        (fun w hw => ?_)).symm
      · simp only [mem_inter, mem_slice, star, mem_filter, mem_univ, true_and] at hq
        have h := q.2
        simp only [hEdef, pairs, mem_filter, mem_univ, true_and] at h
        simp only [mem_filter, SimpleGraph.mem_neighborFinset]
        have hq1 : (x, q.1.2) = q.1 := Prod.ext hq.2.symm rfl
        refine ⟨hq.2 ▸ h.2.2, h.2.1, ?_⟩
        rw [hq1, hρ q]; exact hq.1
      · simp only [mem_inter, mem_slice, star, mem_filter, mem_univ, true_and] at hq hq'
        exact Subtype.ext (Prod.ext (hq.2.trans hq'.2.symm) h)
      · simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hw
        have hmem : (x, w) ∈ E := by
          simp only [hEdef, pairs, mem_filter, mem_univ, true_and]
          exact ⟨hx, hw.2.1, hw.1⟩
        refine ⟨⟨(x, w), hmem⟩, ?_, rfl⟩
        simp only [mem_inter, mem_slice, star, mem_filter, mem_univ, true_and]
        exact ⟨(hρ ⟨(x, w), hmem⟩).symm.trans hw.2.2, trivial⟩
    have h1 := hrank2 ⟨x, hx⟩ j
    have h2 := abs_part_star_le (N := Fintype.card E) (s := size j)
      (d := #(star ⟨x, hx⟩)) hI (hsz j).1 (hsz j).2 (hstarE _)
    rw [hc]
    rw [hstarc] at h1 h2
    calc |(#(slice rank j ∩ star ⟨x, hx⟩) : ℝ) - neighboursIn G T x / Fintype.card I|
        ≤ |(#(slice rank j ∩ star ⟨x, hx⟩) : ℝ) - size j / Fintype.card E *
            neighboursIn G T x| +
          |(size j : ℝ) / Fintype.card E * neighboursIn G T x -
            neighboursIn G T x / Fintype.card I| := abs_sub_le _ _ _
      _ < t + 1 := by
          have := h1
          linarith

end SplitPairs

/-! ### Slice indices -/

section SliceIndex

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

/-- The index of the cluster containing `v` (`d0` if there is none). -/
noncomputable def clIdx (C : Fin K → Finset V) (d0 : Fin K) (v : V) : Fin K :=
  if h : ∃ i, v ∈ C i then h.choose else d0

omit [Fintype V] in
theorem clIdx_eq {C : Fin K → Finset V} (hC : Pairwise fun i j => Disjoint (C i) (C j))
    (d0 : Fin K) {v : V} {i : Fin K} (hv : v ∈ C i) : clIdx C d0 v = i := by
  have h : ∃ i, v ∈ C i := ⟨i, hv⟩
  simp only [clIdx, h, ↓reduceDIte]
  by_contra hne
  exact disjoint_left.mp (hC hne) h.choose_spec hv

omit [Fintype V] in
theorem mem_clusterUnion {C : Fin K → Finset V} {v : V} :
    v ∈ clusterUnion C ↔ ∃ i, v ∈ C i := by
  simp [clusterUnion]

/-- The random choices of Lemma 2.5.2: `ρA i` sends `A₀A_i`-edges to an index `i'`, `ρAB i'`
sends `A₀B_{i'}`-edges to an index `i`, `ρB i'` sends `B₀B_{i'}`-edges to an index `i`, `ρBA i`
sends `B₀A_i`-edges to an index `i'`, and `U` sends `A₀B₀`-edges to a pair `(i, i')`. -/
structure SliceData (V : Type*) (K : ℕ) where
  ρA : Fin K → V × V → Fin K
  ρAB : Fin K → V × V → Fin K
  ρB : Fin K → V × V → Fin K
  ρBA : Fin K → V × V → Fin K
  U : V × V → Fin K × Fin K

variable (A₀ B₀ : Finset V) (Acl Bcl : Fin K → Finset V) (d0 : Fin K) (D : SliceData V K)

/-- The slice of an edge `av` with `a ∈ A₀`. -/
noncomputable def sliceA₀ (a v : V) : Fin K × Fin K :=
  if v ∈ B₀ then D.U (a, v)
  else if v ∈ clusterUnion Acl then (clIdx Acl d0 v, D.ρA (clIdx Acl d0 v) (a, v))
  else (D.ρAB (clIdx Bcl d0 v) (a, v), clIdx Bcl d0 v)

/-- The slice of an edge `bv` with `b ∈ B₀` and `v ∉ A₀`. -/
noncomputable def sliceB₀ (b v : V) : Fin K × Fin K :=
  if v ∈ clusterUnion Bcl then (D.ρB (clIdx Bcl d0 v) (b, v), clIdx Bcl d0 v)
  else (clIdx Acl d0 v, D.ρBA (clIdx Acl d0 v) (b, v))

/-- The slice `(i, i')` of the (ordered) pair `uv`. -/
noncomputable def sliceIdx (u v : V) : Fin K × Fin K :=
  if u ∈ A₀ then sliceA₀ B₀ Acl Bcl d0 D u v
  else if v ∈ A₀ then sliceA₀ B₀ Acl Bcl d0 D v u
  else if u ∈ B₀ then sliceB₀ Acl Bcl d0 D u v
  else if v ∈ B₀ then sliceB₀ Acl Bcl d0 D v u
  else if u ∈ clusterUnion Acl then (clIdx Acl d0 u, clIdx Bcl d0 v)
  else (clIdx Acl d0 v, clIdx Bcl d0 u)

variable {A₀ B₀ Acl Bcl}
variable {m : ℕ} {ε₀ : ℝ} (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
include hP

theorem notMem_A₀_of_Acl {v : V} {i : Fin K} (hv : v ∈ Acl i) : v ∉ A₀ := fun h =>
  disjoint_left.mp (hP.disj_A_exc i) hv (mem_union_left _ h)

theorem notMem_B₀_of_Acl {v : V} {i : Fin K} (hv : v ∈ Acl i) : v ∉ B₀ := fun h =>
  disjoint_left.mp (hP.disj_A_exc i) hv (mem_union_right _ h)

theorem notMem_A₀_of_Bcl {v : V} {i : Fin K} (hv : v ∈ Bcl i) : v ∉ A₀ := fun h =>
  disjoint_left.mp (hP.disj_B_exc i) hv (mem_union_left _ h)

theorem notMem_B₀_of_Bcl {v : V} {i : Fin K} (hv : v ∈ Bcl i) : v ∉ B₀ := fun h =>
  disjoint_left.mp (hP.disj_B_exc i) hv (mem_union_right _ h)

theorem notMem_B_of_Acl {v : V} {i : Fin K} (hv : v ∈ Acl i) : v ∉ clusterUnion Bcl := by
  rw [mem_clusterUnion]
  rintro ⟨j, hj⟩
  exact disjoint_left.mp (hP.disj_AB i j) hv hj

theorem notMem_A_of_Bcl {v : V} {i : Fin K} (hv : v ∈ Bcl i) : v ∉ clusterUnion Acl := by
  rw [mem_clusterUnion]
  rintro ⟨j, hj⟩
  exact disjoint_left.mp (hP.disj_AB j i) hj hv

theorem sliceA₀_A {a v : V} {j : Fin K} (hv : v ∈ Acl j) :
    sliceA₀ B₀ Acl Bcl d0 D a v = (j, D.ρA j (a, v)) := by
  have h1 := notMem_B₀_of_Acl hP hv
  have h2 : v ∈ clusterUnion Acl := mem_clusterUnion.mpr ⟨j, hv⟩
  simp only [sliceA₀, h1, h2, ↓reduceIte]
  rw [clIdx_eq hP.disj_A d0 hv]

theorem sliceA₀_B {a v : V} {j : Fin K} (hv : v ∈ Bcl j) :
    sliceA₀ B₀ Acl Bcl d0 D a v = (D.ρAB j (a, v), j) := by
  have h1 := notMem_B₀_of_Bcl hP hv
  have h2 := notMem_A_of_Bcl hP hv
  simp only [sliceA₀, h1, h2, ↓reduceIte]
  rw [clIdx_eq hP.disj_B d0 hv]

omit hP [Fintype V] in
theorem sliceA₀_B₀ {a v : V} (hv : v ∈ B₀) : sliceA₀ B₀ Acl Bcl d0 D a v = D.U (a, v) := by
  simp only [sliceA₀, hv, ↓reduceIte]

theorem sliceB₀_B {b v : V} {j : Fin K} (hv : v ∈ Bcl j) :
    sliceB₀ Acl Bcl d0 D b v = (D.ρB j (b, v), j) := by
  have h2 : v ∈ clusterUnion Bcl := mem_clusterUnion.mpr ⟨j, hv⟩
  simp only [sliceB₀, h2, ↓reduceIte]
  rw [clIdx_eq hP.disj_B d0 hv]

theorem sliceB₀_A {b v : V} {j : Fin K} (hv : v ∈ Acl j) :
    sliceB₀ Acl Bcl d0 D b v = (j, D.ρBA j (b, v)) := by
  have h2 := notMem_B_of_Acl hP hv
  simp only [sliceB₀, h2, ↓reduceIte]
  rw [clIdx_eq hP.disj_A d0 hv]

omit hP [Fintype V] in
theorem sliceIdx_A₀ {v w : V} (hv : v ∈ A₀) (hw : w ∉ A₀) :
    sliceIdx A₀ B₀ Acl Bcl d0 D v w = sliceA₀ B₀ Acl Bcl d0 D v w ∧
      sliceIdx A₀ B₀ Acl Bcl d0 D w v = sliceA₀ B₀ Acl Bcl d0 D v w := by
  constructor <;> simp only [sliceIdx, hv, hw, ↓reduceIte]

theorem sliceIdx_B₀ {v w : V} (hv : v ∈ B₀) (hw : w ∉ A₀) (hw' : w ∉ B₀) :
    sliceIdx A₀ B₀ Acl Bcl d0 D v w = sliceB₀ Acl Bcl d0 D v w ∧
      sliceIdx A₀ B₀ Acl Bcl d0 D w v = sliceB₀ Acl Bcl d0 D v w := by
  have hv' : v ∉ A₀ := fun h => disjoint_left.mp hP.disj_exc h hv
  constructor <;> simp only [sliceIdx, hv, hv', hw, hw', ↓reduceIte]

theorem sliceIdx_AB {u v : V} {i i' : Fin K} (hu : u ∈ Acl i) (hv : v ∈ Bcl i') :
    sliceIdx A₀ B₀ Acl Bcl d0 D u v = (i, i') ∧ sliceIdx A₀ B₀ Acl Bcl d0 D v u = (i, i') := by
  have h1 := notMem_A₀_of_Acl hP hu
  have h2 := notMem_B₀_of_Acl hP hu
  have h3 := notMem_A₀_of_Bcl hP hv
  have h4 := notMem_B₀_of_Bcl hP hv
  have h5 : u ∈ clusterUnion Acl := mem_clusterUnion.mpr ⟨i, hu⟩
  have h6 := notMem_A_of_Bcl hP hv
  constructor <;> simp only [sliceIdx, h1, h2, h3, h4, h5, h6, ↓reduceIte] <;>
    rw [clIdx_eq hP.disj_A d0 hu, clIdx_eq hP.disj_B d0 hv]

end SliceIndex

/-! ### Slices -/

section SliceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {K : ℕ}

/-- The slice `G(i, i')`: the edges `uv` of `G` with `σ u v = σ v u = (i, i')`. -/
def sliceGraph (G : SimpleGraph V) (σ : V → V → Fin K × Fin K) (i i' : Fin K) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ σ u v = (i, i') ∧ σ v u = (i, i')
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → V → Fin K × Fin K) (i i' : Fin K) :
    DecidableRel (sliceGraph G σ i i').Adj := fun u v =>
  decidable_of_iff (G.Adj u v ∧ σ u v = (i, i') ∧ σ v u = (i, i')) Iff.rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem sliceGraph_adj {G : SimpleGraph V} {σ : V → V → Fin K × Fin K} {i i' : Fin K}
    {u v : V} : (sliceGraph G σ i i').Adj u v ↔ G.Adj u v ∧ σ u v = (i, i') ∧ σ v u = (i, i') :=
  Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem sliceGraph_le (G : SimpleGraph V) (σ : V → V → Fin K × Fin K) (i i' : Fin K) :
    sliceGraph G σ i i' ≤ G := fun _ _ h => h.1

end SliceGraph

/-! ### Lemma 2.5.2 -/

section Lemma252

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {K m : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V} {Acl Bcl : Fin K → Finset V} (d0 : Fin K)
  (D : SliceData V K)

theorem lb_div_sq {x y z k : ℝ} (hk : 0 < k) (h : |x - y / k| ≤ z / k) :
    y / k ^ 2 - z / k ^ 2 ≤ x / k := by
  have h1 := (abs_le.mp h).1
  have h2 : y / k - z / k ≤ x := by linarith
  have h3 := div_le_div_of_nonneg_right h2 hk.le
  have e : y / k ^ 2 - z / k ^ 2 = (y / k - z / k) / k := by
    rw [sub_div, div_div, div_div, ← sq]
  rw [e]; exact h3

theorem abs_combine {x b a k e t : ℝ} (hk : 0 < k) (h1 : |x - b / k| < t + 1)
    (h2 : |b - a / k| ≤ e / k) (ht : t + 1 ≤ e / k ^ 2) : |x - a / k ^ 2| ≤ 2 * e / k ^ 2 := by
  have e1 : |b / k - a / k ^ 2| ≤ e / k ^ 2 := by
    have : b / k - a / k ^ 2 = (b - a / k) / k := by
      rw [sub_div, div_div, ← sq]
    rw [this, abs_div, abs_of_pos hk, show e / k ^ 2 = e / k / k by rw [div_div, ← sq]]
    exact div_le_div_of_nonneg_right h2 hk.le
  calc |x - a / k ^ 2| ≤ |x - b / k| + |b / k - a / k ^ 2| := abs_sub_le _ _ _
    _ ≤ 2 * e / k ^ 2 := by
        have : 2 * e / k ^ 2 = e / k ^ 2 + e / k ^ 2 := by ring
        rw [this]; linarith

variable {G}
variable {d0 D}

omit [DecidableRel G.Adj] in
/-- The slice neighbours in `A` of `v ∈ A₀`. -/
theorem nbrs_slice_A_of_A₀ (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, G.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀)) {v : V} (hv : v ∈ A₀) (i i' : Fin K) (w : V) :
    ((sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i').Adj v w ∧ w ∈ clusterUnion Acl) ↔
      (G.Adj v w ∧ w ∈ Acl i ∧ D.ρA i (v, w) = i') := by
  simp only [sliceGraph_adj]
  constructor
  · rintro ⟨⟨hadj, h1, -⟩, hwA⟩
    have hw0 : w ∉ A₀ := fun h => hA₀ v w hadj ⟨hv, h⟩
    rw [(sliceIdx_A₀ d0 D hv hw0).1] at h1
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hwA
    rw [sliceA₀_A d0 D hP hj] at h1
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    exact ⟨hadj, hj, h2⟩
  · rintro ⟨hadj, hwi, hρ⟩
    have hw0 := notMem_A₀_of_Acl hP hwi
    obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D hv hw0
    rw [h1, h2, sliceA₀_A d0 D hP hwi, hρ]
    exact ⟨⟨hadj, rfl, rfl⟩, mem_clusterUnion.mpr ⟨i, hwi⟩⟩

omit [DecidableRel G.Adj] in
theorem nbrs_slice_B_of_A₀ (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, G.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀)) {v : V} (hv : v ∈ A₀) (i i' : Fin K) (w : V) :
    ((sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i').Adj v w ∧ w ∈ clusterUnion Bcl) ↔
      (G.Adj v w ∧ w ∈ Bcl i' ∧ D.ρAB i' (v, w) = i) := by
  simp only [sliceGraph_adj]
  constructor
  · rintro ⟨⟨hadj, h1, -⟩, hwB⟩
    have hw0 : w ∉ A₀ := fun h => hA₀ v w hadj ⟨hv, h⟩
    rw [(sliceIdx_A₀ d0 D hv hw0).1] at h1
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hwB
    rw [sliceA₀_B d0 D hP hj] at h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    exact ⟨hadj, hj, h2⟩
  · rintro ⟨hadj, hwi, hρ⟩
    have hw0 := notMem_A₀_of_Bcl hP hwi
    obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D hv hw0
    rw [h1, h2, sliceA₀_B d0 D hP hwi, hρ]
    exact ⟨⟨hadj, rfl, rfl⟩, mem_clusterUnion.mpr ⟨i', hwi⟩⟩

omit [DecidableRel G.Adj] in
theorem nbrs_slice_B_of_B₀ (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {v : V} (hv : v ∈ B₀) (i i' : Fin K) (w : V) :
    ((sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i').Adj v w ∧ w ∈ clusterUnion Bcl) ↔
      (G.Adj v w ∧ w ∈ Bcl i' ∧ D.ρB i' (v, w) = i) := by
  simp only [sliceGraph_adj]
  constructor
  · rintro ⟨⟨hadj, h1, -⟩, hwB⟩
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hwB
    rw [(sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Bcl hP hj) (notMem_B₀_of_Bcl hP hj)).1,
      sliceB₀_B d0 D hP hj] at h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
    exact ⟨hadj, hj, h2⟩
  · rintro ⟨hadj, hwi, hρ⟩
    obtain ⟨h1, h2⟩ := sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Bcl hP hwi) (notMem_B₀_of_Bcl hP hwi)
    rw [h1, h2, sliceB₀_B d0 D hP hwi, hρ]
    exact ⟨⟨hadj, rfl, rfl⟩, mem_clusterUnion.mpr ⟨i', hwi⟩⟩

omit [DecidableRel G.Adj] in
theorem nbrs_slice_A_of_B₀ (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl) {v : V} (hv : v ∈ B₀) (i i' : Fin K) (w : V) :
    ((sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i').Adj v w ∧ w ∈ clusterUnion Acl) ↔
      (G.Adj v w ∧ w ∈ Acl i ∧ D.ρBA i (v, w) = i') := by
  simp only [sliceGraph_adj]
  constructor
  · rintro ⟨⟨hadj, h1, -⟩, hwA⟩
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp hwA
    rw [(sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Acl hP hj) (notMem_B₀_of_Acl hP hj)).1,
      sliceB₀_A d0 D hP hj] at h1
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
    exact ⟨hadj, hj, h2⟩
  · rintro ⟨hadj, hwi, hρ⟩
    obtain ⟨h1, h2⟩ := sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Acl hP hwi) (notMem_B₀_of_Acl hP hwi)
    rw [h1, h2, sliceB₀_A d0 D hP hwi, hρ]
    exact ⟨⟨hadj, rfl, rfl⟩, mem_clusterUnion.mpr ⟨i, hwi⟩⟩

theorem nIn_slice_eq {H : SimpleGraph V} [DecidableRel H.Adj] {T : Finset V} {v : V}
    {P : V → Prop} [DecidablePred P] (h : ∀ w, (H.Adj v w ∧ w ∈ T) ↔ (G.Adj v w ∧ P w)) :
    neighboursIn H T v = #((G.neighborFinset v).filter P) := by
  unfold neighboursIn
  congr 1
  ext w
  simp only [mem_filter, SimpleGraph.mem_neighborFinset]
  exact h w

omit [DecidableRel G.Adj] in
/-- Every edge of the slice `(i, i')` lies in `G[A₀ ∪ A_i ∪ B₀ ∪ B_{i'}]`. -/
theorem slice_loc (hP : IsKMPartition K m ε₀ A₀ B₀ Acl Bcl)
    (noA : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl))
    (noB : ∀ u v, G.Adj u v → ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl))
    {i i' : Fin K} {u v : V} (h : (sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i').Adj u v) :
    u ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i' := by
  obtain ⟨hadj, h1, -⟩ := h
  simp only [mem_union]
  rcases hP.cover u with hu | hu | ⟨j, hu | hu⟩
  · exact Or.inl (Or.inl (Or.inl hu))
  · exact Or.inl (Or.inl (Or.inr hu))
  · rcases hP.cover v with hv | hv | ⟨k, hv | hv⟩
    · rw [(sliceIdx_A₀ d0 D hv (notMem_A₀_of_Acl hP hu)).2, sliceA₀_A d0 D hP hu] at h1
      exact Or.inl (Or.inr ((Prod.mk.inj h1).1 ▸ hu))
    · rw [(sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Acl hP hu) (notMem_B₀_of_Acl hP hu)).2,
        sliceB₀_A d0 D hP hu] at h1
      exact Or.inl (Or.inr ((Prod.mk.inj h1).1 ▸ hu))
    · exact absurd ⟨mem_clusterUnion.mpr ⟨j, hu⟩, mem_clusterUnion.mpr ⟨k, hv⟩⟩ (noA u v hadj)
    · rw [(sliceIdx_AB d0 D hP hu hv).1] at h1
      exact Or.inl (Or.inr ((Prod.mk.inj h1).1 ▸ hu))
  · rcases hP.cover v with hv | hv | ⟨k, hv | hv⟩
    · rw [(sliceIdx_A₀ d0 D hv (notMem_A₀_of_Bcl hP hu)).2, sliceA₀_B d0 D hP hu] at h1
      exact Or.inr ((Prod.mk.inj h1).2 ▸ hu)
    · rw [(sliceIdx_B₀ d0 D hP hv (notMem_A₀_of_Bcl hP hu) (notMem_B₀_of_Bcl hP hu)).2,
        sliceB₀_B d0 D hP hu] at h1
      exact Or.inr ((Prod.mk.inj h1).2 ▸ hu)
    · rw [(sliceIdx_AB d0 D hP hv hu).2] at h1
      exact Or.inr ((Prod.mk.inj h1).2 ▸ hu)
    · exact absurd ⟨mem_clusterUnion.mpr ⟨j, hu⟩, mem_clusterUnion.mpr ⟨k, hv⟩⟩ (noB u v hadj)

variable (G)

/-- **Lemma 2.5.2.** Let `(G, P)` be a `(K, m, ε₀, ε)`-exceptional scheme with no edges inside
`A₀` (the memoir also assumes none inside `B₀`; it is not needed), with `4K² ≤ ε n` and `8K⁴ ε₀ ≤ ε²`. Then there is an assignment `σ` of slices
`(i, i')` to the edges of `G` such that the slices `G(i, i')` (edge-disjoint by construction)
satisfy:
* (a1, a2) every edge of `G(i, i')` lies in `G[A₀ ∪ A_i ∪ B₀ ∪ B_{i'}]`;
* (a3) `e_{G(i,i')}(A', B') ≥ (e_G(A', B') - 4ε max{n, e_G(A', B')}) / K²`;
* (a4, a5) every `v ∈ V₀` has `(d_G(v, A) ± 2εn) / K²` neighbours in `A` and
  `(d_G(v, B) ± 2εn) / K²` neighbours in `B` in `G(i, i')`. -/
theorem exists_slices (hK : 0 < K) (hS : IsExcScheme G K m ε₀ ε A₀ B₀ Acl Bcl)
    (hA₀ : ∀ u v, G.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀))
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2) :
    ∃ σ : V → V → Fin K × Fin K,
      (∀ i i' j j' u v, (sliceGraph G σ i i').Adj u v → (sliceGraph G σ j j').Adj u v →
        i = j ∧ i' = j') ∧
      (∀ i i' u v, (sliceGraph G σ i i').Adj u v → u ∈ A₀ ∪ B₀ ∪ Acl i ∪ Bcl i') ∧
      (∀ i i', ((#(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) : ℝ) -
          4 * ε * max (Fintype.card V : ℝ)
            (#(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))) / K ^ 2 ≤
        #(pairs (sliceGraph G σ i i') (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl))) ∧
      (∀ i i', ∀ v ∈ A₀ ∪ B₀,
        |(neighboursIn (sliceGraph G σ i i') (clusterUnion Acl) v : ℝ) -
          neighboursIn G (clusterUnion Acl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2 ∧
        |(neighboursIn (sliceGraph G σ i i') (clusterUnion Bcl) v : ℝ) -
          neighboursIn G (clusterUnion Bcl) v / K ^ 2| ≤ 2 * ε * Fintype.card V / K ^ 2) := by
  classical
  set n := Fintype.card V with hn
  have hP := hS.partition
  set d0 : Fin K := ⟨0, hK⟩
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hεn0 : 0 < ε * n := by nlinarith
  have hε : 0 < ε := by
    by_contra h
    push Not at h
    nlinarith
  set t : ℝ := ε * n / (2 * (K : ℝ) ^ 2) with ht_def
  have ht2 : 2 ≤ t := by
    rw [ht_def, le_div_iff₀ (by positivity)]; linarith
  have ht1 : 1 < t := by linarith
  have htK : t + 1 ≤ ε * n / (K : ℝ) ^ 2 := by
    have : ε * n / (K : ℝ) ^ 2 = 2 * t := by rw [ht_def]; field_simp
    rw [this]; linarith
  have hcheb : ∀ X ⊆ A₀ ∪ B₀, (#X : ℝ) * n < t ^ 2 := by
    intro X hX
    have h1 : (#X : ℝ) ≤ ε₀ * n :=
      le_trans (by exact_mod_cast card_le_card hX) hP.card_exc
    have hε₀' : ε₀ ≤ ε ^ 2 / (8 * (K : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε₀ * n * n ≤ t ^ 2 / 2 := by
      have e : t ^ 2 / 2 = ε ^ 2 / (8 * (K : ℝ) ^ 4) * (n * n) := by
        rw [ht_def]; field_simp; ring
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_right hε₀' (by positivity)
    have h3 : 0 < t ^ 2 := by positivity
    calc (#X : ℝ) * n ≤ ε₀ * n * n := mul_le_mul_of_nonneg_right h1 hn0
      _ ≤ t ^ 2 / 2 := h2
      _ < t ^ 2 := by linarith
  have hA₀sub : A₀ ⊆ A₀ ∪ B₀ := subset_union_left
  have hB₀sub : B₀ ⊆ A₀ ∪ B₀ := subset_union_right
  -- the random choices
  have hρA : ∀ i : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G A₀ (Acl i)) / K ≤ #((pairs G A₀ (Acl i)).filter fun p => ρ p = j)) ∧
      ∀ x ∈ A₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Acl i ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Acl i) x / K| < t + 1 := fun i => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G A₀ (Acl i) d0 ht1 (hcheb A₀ hA₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρAB : ∀ i' : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G A₀ (Bcl i')) / K ≤ #((pairs G A₀ (Bcl i')).filter fun p => ρ p = j)) ∧
      ∀ x ∈ A₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Bcl i' ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Bcl i') x / K| < t + 1 := fun i' => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G A₀ (Bcl i') d0 ht1 (hcheb A₀ hA₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρB : ∀ i' : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G B₀ (Bcl i')) / K ≤ #((pairs G B₀ (Bcl i')).filter fun p => ρ p = j)) ∧
      ∀ x ∈ B₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Bcl i' ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Bcl i') x / K| < t + 1 := fun i' => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G B₀ (Bcl i') d0 ht1 (hcheb B₀ hB₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  have hρBA : ∀ i : Fin K, ∃ ρ : V × V → Fin K,
      (∀ j, #(pairs G B₀ (Acl i)) / K ≤ #((pairs G B₀ (Acl i)).filter fun p => ρ p = j)) ∧
      ∀ x ∈ B₀, ∀ j, |(#((G.neighborFinset x).filter fun w => w ∈ Acl i ∧ ρ (x, w) = j) : ℝ) -
        neighboursIn G (Acl i) x / K| < t + 1 := fun i => by
    obtain ⟨ρ, h1, h2⟩ := exists_split_pairs G B₀ (Acl i) d0 ht1 (hcheb B₀ hB₀sub)
    exact ⟨ρ, by simpa using h1, by simpa using h2⟩
  obtain ⟨ρU, hU1, -⟩ := exists_split_pairs G A₀ B₀ (d0, d0) ht1 (hcheb A₀ hA₀sub)
  choose ρA hA1 hA2 using hρA
  choose ρAB hAB1 hAB2 using hρAB
  choose ρB hB1 hB2 using hρB
  choose ρBA hBA1 hBA2 using hρBA
  obtain ⟨D, hDA, hDAB, hDB, hDBA, hDU⟩ : ∃ D : SliceData V K, D.ρA = ρA ∧ D.ρAB = ρAB ∧
      D.ρB = ρB ∧ D.ρBA = ρBA ∧ D.U = ρU := ⟨⟨ρA, ρAB, ρB, ρBA, ρU⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sliceIdx A₀ B₀ Acl Bcl d0 D, ?_, ?_, ?_, ?_⟩
  · intro i i' j j' u v h1 h2
    have := h1.2.1.symm.trans h2.2.1
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩
  · intro i i' u v h
    exact slice_loc hP hS.noA hS.noB h
  · intro i i'
    have mem_pairs : ∀ {S T : Finset V} {p : V × V}, p ∈ pairs G S T ↔
        p.1 ∈ S ∧ p.2 ∈ T ∧ G.Adj p.1 p.2 := by
      intro S T p; simp [pairs]
    have hAA₀ : Disjoint A₀ (clusterUnion Acl) := disjoint_left.mpr fun v hv h => by
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp h; exact notMem_A₀_of_Acl hP hj hv
    have hBB₀ : Disjoint B₀ (clusterUnion Bcl) := disjoint_left.mpr fun v hv h => by
      obtain ⟨j, hj⟩ := mem_clusterUnion.mp h; exact notMem_B₀_of_Bcl hP hj hv
    set S1 := pairs G (Acl i) (Bcl i') with hS1
    set S2 := (pairs G A₀ (Bcl i')).filter fun p => ρAB i' p = i with hS2
    set S3 := (pairs G (Acl i) B₀).filter fun p => ρBA i (p.2, p.1) = i' with hS3
    set S4 := (pairs G A₀ B₀).filter fun p => ρU p = (i, i') with hS4
    have hsub : S1 ∪ S2 ∪ S3 ∪ S4 ⊆ pairs (sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i')
        (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl) := by
      intro p hp
      simp only [pairs, mem_filter, mem_univ, true_and, sliceGraph_adj]
      simp only [mem_union] at hp
      rcases hp with ((h | h) | h) | h
      · rw [hS1, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_AB d0 D hP h.1 h.2.1
        exact ⟨mem_union_right _ (mem_clusterUnion.mpr ⟨i, h.1⟩),
          mem_union_right _ (mem_clusterUnion.mpr ⟨i', h.2.1⟩), h.2.2, h1, h2⟩
      · rw [hS2, mem_filter, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D h.1.1 (notMem_A₀_of_Bcl hP h.1.2.1)
        rw [h1, h2, sliceA₀_B d0 D hP h.1.2.1, hDAB, Prod.mk.eta, h.2]
        exact ⟨mem_union_left _ h.1.1, mem_union_right _ (mem_clusterUnion.mpr ⟨i', h.1.2.1⟩),
          h.1.2.2, rfl, rfl⟩
      · rw [hS3, mem_filter, mem_pairs] at h
        obtain ⟨h1, h2⟩ := sliceIdx_B₀ d0 D hP h.1.2.1 (notMem_A₀_of_Acl hP h.1.1)
          (notMem_B₀_of_Acl hP h.1.1)
        rw [h1, h2, sliceB₀_A d0 D hP h.1.1, hDBA, h.2]
        exact ⟨mem_union_right _ (mem_clusterUnion.mpr ⟨i, h.1.1⟩), mem_union_left _ h.1.2.1,
          h.1.2.2, rfl, rfl⟩
      · rw [hS4, mem_filter, mem_pairs] at h
        have hn0 : p.2 ∉ A₀ := fun h' => disjoint_left.mp hP.disj_exc h' h.1.2.1
        obtain ⟨h1, h2⟩ := sliceIdx_A₀ d0 D h.1.1 hn0
        rw [h1, h2, sliceA₀_B₀ d0 D h.1.2.1, hDU, Prod.mk.eta, h.2]
        exact ⟨mem_union_left _ h.1.1, mem_union_left _ h.1.2.1, h.1.2.2, rfl, rfl⟩
    have d12 : Disjoint S1 S2 := disjoint_left.mpr fun p h1 h2 => by
      rw [hS1, mem_pairs] at h1; rw [hS2, mem_filter, mem_pairs] at h2
      exact notMem_A₀_of_Acl hP h1.1 h2.1.1
    have d3 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun p h12 h3 => by
      rw [hS3, mem_filter, mem_pairs] at h3
      rcases mem_union.mp h12 with h | h
      · rw [hS1, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.2.1 h3.1.2.1
      · rw [hS2, mem_filter, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.1.2.1 h3.1.2.1
    have d4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := disjoint_left.mpr fun p h123 h4 => by
      rw [hS4, mem_filter, mem_pairs] at h4
      rcases mem_union.mp h123 with h12 | h
      · rcases mem_union.mp h12 with h | h
        · rw [hS1, mem_pairs] at h; exact notMem_A₀_of_Acl hP h.1 h4.1.1
        · rw [hS2, mem_filter, mem_pairs] at h; exact notMem_B₀_of_Bcl hP h.1.2.1 h4.1.2.1
      · rw [hS3, mem_filter, mem_pairs] at h; exact notMem_A₀_of_Acl hP h.1.1 h4.1.1
    have hcard : #(S1 ∪ S2 ∪ S3 ∪ S4) = #S1 + #S2 + #S3 + #S4 := by
      rw [card_union_of_disjoint d4, card_union_of_disjoint d3, card_union_of_disjoint d12]
    have c3 : #S3 = #((pairs G B₀ (Acl i)).filter fun p => ρBA i p = i') := by
      refine card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
        (fun q hq => ?_)
      · rw [hS3, mem_filter, mem_pairs] at hp
        rw [mem_filter, mem_pairs]
        exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
      · simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rw [mem_filter, mem_pairs] at hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        rw [hS3, mem_filter, mem_pairs]
        exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.symm⟩, hq.2⟩
    -- the numbers
    have h1 := card_pairs_union_left G hAA₀ (B₀ ∪ clusterUnion Bcl)
    have h2 := card_pairs_union_right G A₀ hBB₀
    have h3 := card_pairs_union_right G (clusterUnion Acl) hBB₀
    have h4 := card_pairs_comm G (clusterUnion Acl) B₀
    have h5 := card_pairs_mono G (subset_union_right : clusterUnion Acl ⊆ A₀ ∪ clusterUnion Acl)
      (subset_union_left : B₀ ⊆ B₀ ∪ clusterUnion Bcl)
    set eAB := #(pairs G (clusterUnion Acl) (clusterUnion Bcl)) with heAB
    set eA₀B := #(pairs G A₀ (clusterUnion Bcl)) with heA₀B
    set eB₀A := #(pairs G B₀ (clusterUnion Acl)) with heB₀A
    set eA₀B₀ := #(pairs G A₀ B₀) with heA₀B₀
    set e := #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) with he_def
    set M := max (n : ℝ) (e : ℝ) with hM
    have hen : e = eA₀B₀ + eA₀B + (eB₀A + eAB) := by omega
    have he : (e : ℝ) = eA₀B₀ + eA₀B + (eB₀A + eAB) := by exact_mod_cast hen
    have hle : ∀ x : ℕ, x ≤ e → ε * max (n : ℝ) x / K ^ 2 ≤ ε * M / K ^ 2 := by
      intro x hx
      apply div_le_div_of_nonneg_right _ hK2.le
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact max_le_max le_rfl (by exact_mod_cast hx)
    have hAB_le : eAB ≤ e := card_pairs_mono G subset_union_right subset_union_right
    have hA₀B_le : eA₀B ≤ e := card_pairs_mono G subset_union_left subset_union_right
    have hB₀A_le : eB₀A ≤ e := by omega
    have hM3 : 3 ≤ ε * M / (K : ℝ) ^ 2 := by
      have h1 : ε * n ≤ ε * M := mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
      rw [le_div_iff₀ hK2]
      linarith
    -- the four parts
    have b1 : (eAB : ℝ) / K ^ 2 - ε * max (n : ℝ) eAB / K ^ 2 ≤ #S1 := by
      have := (abs_le.mp (hS.e_AB i i')).1
      linarith
    have b2 : (eA₀B : ℝ) / K ^ 2 - ε * max (n : ℝ) eA₀B / K ^ 2 - 1 ≤ #S2 := by
      have h1 := lb_div_sq hKR (hS.e_A₀B i')
      have h2 := le_nat_div_add_one_mul (N := #(pairs G A₀ (Bcl i'))) hK
      have h3 : ((#(pairs G A₀ (Bcl i')) / K : ℕ) : ℝ) ≤ #S2 := by exact_mod_cast hAB1 i' i
      have h4 : (#(pairs G A₀ (Bcl i')) : ℝ) / K ≤ #S2 + 1 := by
        rw [div_le_iff₀ hKR]
        calc (#(pairs G A₀ (Bcl i')) : ℝ) ≤ ((#(pairs G A₀ (Bcl i')) / K : ℕ) + 1) * K := h2
          _ ≤ (#S2 + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hKR.le
      linarith
    have b3 : (eB₀A : ℝ) / K ^ 2 - ε * max (n : ℝ) eB₀A / K ^ 2 - 1 ≤ #S3 := by
      have h1 := lb_div_sq hKR (hS.e_B₀A i)
      have h2 := le_nat_div_add_one_mul (N := #(pairs G B₀ (Acl i))) hK
      have h3 : ((#(pairs G B₀ (Acl i)) / K : ℕ) : ℝ) ≤ #S3 := by
        rw [c3]; exact_mod_cast hBA1 i i'
      have h4 : (#(pairs G B₀ (Acl i)) : ℝ) / K ≤ #S3 + 1 := by
        rw [div_le_iff₀ hKR]
        calc (#(pairs G B₀ (Acl i)) : ℝ) ≤ ((#(pairs G B₀ (Acl i)) / K : ℕ) + 1) * K := h2
          _ ≤ (#S3 + 1) * K := mul_le_mul_of_nonneg_right (by linarith) hKR.le
      linarith
    have b4 : (eA₀B₀ : ℝ) / K ^ 2 - 1 ≤ #S4 := by
      have hKK : 0 < K * K := Nat.mul_pos hK hK
      have h2 := le_nat_div_add_one_mul (N := eA₀B₀) hKK
      have h3 : ((eA₀B₀ / (K * K) : ℕ) : ℝ) ≤ #S4 := by
        have := hU1 (i, i')
        simp only [Fintype.card_prod, Fintype.card_fin] at this
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hK2]
      push_cast at h2
      calc (eA₀B₀ : ℝ) ≤ ((eA₀B₀ / (K * K) : ℕ) + 1) * ((K : ℝ) * K) := h2
        _ ≤ (#S4 + 1) * ((K : ℝ) * K) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (#S4 + 1) * K ^ 2 := by ring
    have hX : ((#S1 + #S2 + #S3 + #S4 : ℕ) : ℝ) ≤
        #(pairs (sliceGraph G (sliceIdx A₀ B₀ Acl Bcl d0 D) i i')
          (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) := by
      rw [← hcard]; exact_mod_cast card_le_card hsub
    push_cast at hX
    have hL : ((e : ℝ) - 4 * ε * M) / K ^ 2 = (eA₀B₀ : ℝ) / K ^ 2 + eA₀B / K ^ 2 +
        eB₀A / K ^ 2 + eAB / K ^ 2 - 4 * (ε * M / K ^ 2) := by
      rw [he]; ring
    rw [hL]
    have := hle eAB hAB_le
    have := hle eA₀B hA₀B_le
    have := hle eB₀A hB₀A_le
    linarith
  · intro i i' v hv
    rcases mem_union.mp hv with hv | hv
    · constructor
      · rw [nIn_slice_eq (P := fun w => w ∈ Acl i ∧ D.ρA i (v, w) = i')
          (nbrs_slice_A_of_A₀ hP hA₀ hv i i'), hDA]
        exact abs_combine hKR (hA2 i v hv i') (hS.degA v i) htK |>.trans_eq (by ring)
      · rw [nIn_slice_eq (P := fun w => w ∈ Bcl i' ∧ D.ρAB i' (v, w) = i)
          (nbrs_slice_B_of_A₀ hP hA₀ hv i i'), hDAB]
        exact abs_combine hKR (hAB2 i' v hv i) (hS.degB v i') htK |>.trans_eq (by ring)
    · constructor
      · rw [nIn_slice_eq (P := fun w => w ∈ Acl i ∧ D.ρBA i (v, w) = i')
          (nbrs_slice_A_of_B₀ hP hv i i'), hDBA]
        exact abs_combine hKR (hBA2 i v hv i') (hS.degA v i) htK |>.trans_eq (by ring)
      · rw [nIn_slice_eq (P := fun w => w ∈ Bcl i' ∧ D.ρB i' (v, w) = i)
          (nbrs_slice_B_of_B₀ hP hv i i'), hDB]
        exact abs_combine hKR (hB2 i' v hv i) (hS.degB v i') htK |>.trans_eq (by ring)

end Lemma252

end CKLOT
