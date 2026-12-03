/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.Trichotomy

/-!
# Frameworks for the two cliques case (CKLOT, §2.2)

* `card_pairs_compl_ge` (Proposition 2.2.1(i)): if `δ(G) ≥ D` then
  `e(B, V ∖ B) ≥ (D + 1 - |B|) |B|`.
* `IsFramework` ((FR1)–(FR4)): `A, A₀, B, B₀` partition `V`, `e(A', B') ≤ ε₀ n²`,
  `|A| = |B|` is divisible by `K`, `|A₀| ≥ |B₀|`, `|A₀| + |B₀| ≤ ε₀ n`, and vertices of `A`
  (of `B`) have fewer than `ε₀ n` neighbours in `B' = B₀ ∪ B` (in `A' = A₀ ∪ A`).
* `exists_locally_optimal_cut`: a cut `X` with at most `c` crossing pairs, where `c` is below
  the bound of Proposition 2.2.1(i) at the side size `b`, can be improved to a cut with at most
  as many crossing pairs, both sides larger than `b`, and every vertex having at least as many
  neighbours on its own side as on the other one (the vertex-moving process of the proof of
  Proposition 2.2.5).
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem neighboursIn_le_card_sub_one {B : Finset V} {v : V} (hv : v ∈ B) :
    neighboursIn G B v ≤ #B - 1 := by
  unfold neighboursIn
  have h : (G.neighborFinset v).filter (fun y => y ∈ B) ⊆ B.erase v := by
    intro y hy
    simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hy
    exact mem_erase.mpr ⟨fun h => G.irrefl (h ▸ hy.1), hy.2⟩
  exact (card_le_card h).trans (by rw [card_erase_of_mem hv])

/-- **Proposition 2.2.1(i).** If every degree is at least `D`, a set `B` sends at least
`(D + 1 - |B|) |B|` adjacent pairs to its complement. -/
theorem card_pairs_compl_ge {D : ℕ} (hδ : ∀ v, D ≤ G.degree v) (B : Finset V) :
    (D + 1 - #B) * #B ≤ #(pairs G B Bᶜ) := by
  rw [card_pairs]
  calc (D + 1 - #B) * #B = ∑ _b ∈ B, (D + 1 - #B) := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ B, neighboursIn G Bᶜ b := by
        refine sum_le_sum fun b hb => ?_
        have h1 := degree_eq_add G B b
        have h2 := neighboursIn_le_card_sub_one G hb
        have h3 := hδ b
        have h4 : 1 ≤ #B := card_pos.mpr ⟨b, hb⟩
        omega

/-- An `(ε₀, K)`-framework `(G, A, A₀, B, B₀)` (CKLOT, §2.2.2). -/
structure IsFramework (ε₀ : ℝ) (K : ℕ) (A A₀ B B₀ : Finset V) : Prop where
  /-- (FR1) -/
  disjoint_A_A₀ : Disjoint A A₀
  disjoint_A_B : Disjoint A B
  disjoint_A_B₀ : Disjoint A B₀
  disjoint_A₀_B : Disjoint A₀ B
  disjoint_A₀_B₀ : Disjoint A₀ B₀
  disjoint_B_B₀ : Disjoint B B₀
  cover : ∀ v, v ∈ A ∨ v ∈ A₀ ∨ v ∈ B ∨ v ∈ B₀
  /-- (FR2) -/
  cross : (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) : ℝ) ≤ ε₀ * (Fintype.card V : ℝ) ^ 2
  /-- (FR3) -/
  card_eq : #A = #B
  dvd : K ∣ #A
  card_exceptional_le : #B₀ ≤ #A₀
  card_exceptional : ((#A₀ + #B₀ : ℕ) : ℝ) ≤ ε₀ * Fintype.card V
  /-- (FR4) -/
  few_A : ∀ v ∈ A, (neighboursIn G (B₀ ∪ B) v : ℝ) < ε₀ * Fintype.card V
  few_B : ∀ v ∈ B, (neighboursIn G (A₀ ∪ A) v : ℝ) < ε₀ * Fintype.card V

theorem neighboursIn_insert {T : Finset V} {v : V} (hv : v ∉ T) (a : V) :
    neighboursIn G (insert v T) a = neighboursIn G T a + if G.Adj a v then 1 else 0 := by
  unfold neighboursIn
  split_ifs with h
  · have he : (G.neighborFinset a).filter (fun y => y ∈ insert v T) =
        insert v ((G.neighborFinset a).filter (fun y => y ∈ T)) := by
      ext y
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert]
      constructor
      · rintro ⟨h1, rfl | h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨h, .inl rfl⟩
        · exact ⟨h1, .inr h2⟩
    rw [he, card_insert_of_notMem (by simp [hv])]
  · rw [add_zero]
    congr 1
    ext y
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_insert]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact absurd h1 h
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, .inr h2⟩

/-- Moving a vertex `v` from `X` to its complement: the crossing pairs change from
`e(X, Xᶜ)` to `e(X, Xᶜ) + deg_{X∖v}(v) - deg_{Xᶜ}(v)`. -/
theorem card_pairs_erase (X : Finset V) {v : V} (hv : v ∈ X) :
    #(pairs G (X.erase v) (X.erase v)ᶜ) + neighboursIn G Xᶜ v =
      #(pairs G X Xᶜ) + neighboursIn G (X.erase v) v := by
  have hc : (X.erase v)ᶜ = insert v Xᶜ := by
    ext y; simp only [mem_compl, mem_erase, mem_insert]; tauto
  have hvc : v ∉ Xᶜ := by simpa using hv
  rw [card_pairs, card_pairs, hc, ← add_sum_erase X _ hv]
  have hsum : ∑ a ∈ X.erase v, neighboursIn G (insert v Xᶜ) a =
      ∑ a ∈ X.erase v, neighboursIn G Xᶜ a +
        ∑ a ∈ X.erase v, (if G.Adj a v then 1 else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => neighboursIn_insert G hvc a
  have hadj : ∑ a ∈ X.erase v, (if G.Adj a v then 1 else 0) = neighboursIn G (X.erase v) v := by
    unfold neighboursIn
    rw [← card_filter]
    congr 1
    ext a
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
  rw [hsum, hadj]
  ring

theorem neighboursIn_erase_self (X : Finset V) (v : V) :
    neighboursIn G (X.erase v) v = neighboursIn G X v := by
  unfold neighboursIn
  congr 1
  ext y
  simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_erase]
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => G.irrefl (h ▸ h1), h2⟩

theorem card_pairs_compl_comm (X : Finset V) : #(pairs G Xᶜ Xᶜᶜ) = #(pairs G X Xᶜ) := by
  rw [compl_compl, card_pairs_comm]

/-- One improving move: if `v ∈ X` has more neighbours outside `X` than inside, moving it
gives strictly fewer crossing pairs. -/
theorem card_pairs_erase_lt (X : Finset V) {v : V} (hv : v ∈ X)
    (h : neighboursIn G X v < neighboursIn G Xᶜ v) :
    #(pairs G (X.erase v) (X.erase v)ᶜ) < #(pairs G X Xᶜ) := by
  have := card_pairs_erase G X hv
  rw [neighboursIn_erase_self] at this
  omega

/-- The vertex-moving process of Proposition 2.2.5, as a minimality argument: a cut with at
most `c` crossing pairs, both sides of size greater than `b`, where `c` is below the bound
`(D + 1 - b) b` of Proposition 2.2.1(i), can be replaced by one with no more crossing pairs,
both sides still of size greater than `b`, in which every vertex has at least as many
neighbours on its own side as on the other side. -/
theorem exists_locally_optimal_cut {D b c : ℕ} (hδ : ∀ v, D ≤ G.degree v)
    (hc : c < (D + 1 - b) * b) (X₀ : Finset V) (hX₀ : #(pairs G X₀ X₀ᶜ) ≤ c)
    (hb₁ : b < #X₀) (hb₂ : b < #X₀ᶜ) :
    ∃ X : Finset V, #(pairs G X Xᶜ) ≤ #(pairs G X₀ X₀ᶜ) ∧ b < #X ∧ b < #Xᶜ ∧
      (∀ v ∈ X, neighboursIn G Xᶜ v ≤ neighboursIn G X v) ∧
      (∀ v ∈ Xᶜ, neighboursIn G X v ≤ neighboursIn G Xᶜ v) := by
  classical
  let S : Finset (Finset V) := (univ : Finset (Finset V)).filter fun X =>
    #(pairs G X Xᶜ) ≤ #(pairs G X₀ X₀ᶜ) ∧ b < #X ∧ b < #Xᶜ
  have hS : X₀ ∈ S := by simp [S, hb₁, hb₂]
  obtain ⟨X, hXS, hmin⟩ := S.exists_min_image (fun X => #(pairs G X Xᶜ)) ⟨X₀, hS⟩
  simp only [S, mem_filter, mem_univ, true_and] at hXS
  obtain ⟨hXe, hXb, hXcb⟩ := hXS
  -- moving a vertex out of a side `Y` (`Y = X` or `Y = Xᶜ`) cannot help
  have key : ∀ Y : Finset V, #(pairs G Y Yᶜ) = #(pairs G X Xᶜ) → b < #Y → b < #Yᶜ →
      ∀ v ∈ Y, neighboursIn G Yᶜ v ≤ neighboursIn G Y v := by
    intro Y hY hYb hYcb v hv
    by_contra hlt
    rw [not_le] at hlt
    have hlt' := card_pairs_erase_lt G Y hv hlt
    have hcard : #(Y.erase v) = #Y - 1 := card_erase_of_mem hv
    -- the smaller side cannot reach size `b`
    have hne : #(Y.erase v) ≠ b := by
      intro hEq
      have h1 := card_pairs_compl_ge G hδ (Y.erase v)
      rw [hEq] at h1
      omega
    have hYv : b < #(Y.erase v) := by omega
    have hYvc : b < #(Y.erase v)ᶜ := by
      have : Yᶜ ⊆ (Y.erase v)ᶜ := compl_subset_compl.mpr (erase_subset v Y)
      exact lt_of_lt_of_le hYcb (card_le_card this)
    have hmem : Y.erase v ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      exact ⟨by omega, hYv, hYvc⟩
    have := hmin _ hmem
    omega
  refine ⟨X, hXe, hXb, hXcb, key X rfl hXb hXcb, ?_⟩
  intro v hv
  have h := key Xᶜ (card_pairs_compl_comm G X) hXcb (by rwa [compl_compl]) v hv
  rwa [compl_compl] at h

/-- Few vertices of `A` have many neighbours in `S`. -/
theorem card_filter_mul_le (A S : Finset V) (t : ℝ) :
    (#(A.filter fun v => t ≤ (neighboursIn G S v : ℝ)) : ℝ) * t ≤ #(pairs G A S) := by
  rw [card_pairs]
  push_cast
  calc (#(A.filter fun v => t ≤ (neighboursIn G S v : ℝ)) : ℝ) * t
        = ∑ _v ∈ A.filter (fun v => t ≤ (neighboursIn G S v : ℝ)), t := by
          rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ A.filter (fun v => t ≤ (neighboursIn G S v : ℝ)), (neighboursIn G S v : ℝ) :=
          sum_le_sum fun v hv => (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ A, (neighboursIn G S v : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _

/-- If `s n > 0` and the pairs from `A` to `S` are at most `s² n²`, at most `s n` vertices of
`A` have at least `s n` neighbours in `S`. -/
theorem card_filter_le_of_pairs {A S : Finset V} {s n : ℝ} (hsn : 0 < s * n)
    (h : (#(pairs G A S) : ℝ) ≤ s ^ 2 * n ^ 2) :
    (#(A.filter fun v => s * n ≤ (neighboursIn G S v : ℝ)) : ℝ) ≤ s * n := by
  have h1 := card_filter_mul_le G A S (s * n)
  have h2 : (#(A.filter fun v => s * n ≤ (neighboursIn G S v : ℝ)) : ℝ) * (s * n) ≤
      (s * n) * (s * n) := by nlinarith
  exact le_of_mul_le_mul_right h2 hsn

/-- The construction at the end of the proof of Proposition 2.2.5: from a locally optimal cut
`A', B' = A'ᶜ` with `|B'| ≤ |A'|`, few crossing pairs and `|B'|` close to `n/2`, remove the
vertices with at least `s n` neighbours on the other side and trim to a multiple of `K`. -/
theorem exists_framework_of_cut (ε₀ s : ℝ) (hs : 0 < s) (hsε : s ≤ ε₀) (hsε₀ : s ^ 2 ≤ ε₀)
    (K : ℕ) (hK : 0 < K) (hn : 0 < Fintype.card V)
    (A' : Finset V) (hcard : #A'ᶜ ≤ #A')
    (hcross : (#(pairs G A' A'ᶜ) : ℝ) ≤ s ^ 2 * (Fintype.card V : ℝ) ^ 2)
    (hsize : (Fintype.card V : ℝ) - 2 * #A'ᶜ + 2 * s * Fintype.card V + 2 * K ≤
      ε₀ * Fintype.card V) :
    ∃ A A₀ B B₀ : Finset V, IsFramework G ε₀ K A A₀ B B₀ ∧ A₀ ∪ A = A' ∧ B₀ ∪ B = A'ᶜ := by
  classical
  set n := Fintype.card V with hn'
  set B' := A'ᶜ with hB'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < s * n := mul_pos hs hn0
  -- exceptional vertices
  set A'₀ := A'.filter fun v => s * n ≤ (neighboursIn G B' v : ℝ) with hA'₀
  set B'₀ := B'.filter fun v => s * n ≤ (neighboursIn G A' v : ℝ) with hB'₀
  have hA'₀card : (#A'₀ : ℝ) ≤ s * n := card_filter_le_of_pairs G hsn hcross
  have hB'₀card : (#B'₀ : ℝ) ≤ s * n :=
    card_filter_le_of_pairs G hsn (by rw [card_pairs_comm]; exact hcross)
  -- trimmed clusters
  set M := min #(A' \ A'₀) #(B' \ B'₀) with hM
  set m := M / K with hm
  have hKm : K * m ≤ M := Nat.mul_div_le _ _
  have hKm' : M < K * m + K := by
    have h1 := Nat.div_add_mod M K
    have h2 := Nat.mod_lt M hK
    rw [hm]; linarith
  obtain ⟨A, hAsub, hAcard⟩ := exists_subset_card_eq (s := A' \ A'₀) (n := K * m)
    (hKm.trans (min_le_left _ _))
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq (s := B' \ B'₀) (n := K * m)
    (hKm.trans (min_le_right _ _))
  have hAA' : A ⊆ A' := hAsub.trans sdiff_subset
  have hBB' : B ⊆ B' := hBsub.trans sdiff_subset
  refine ⟨A, A' \ A, B, B' \ B, ?_, sdiff_union_of_subset hAA', sdiff_union_of_subset hBB'⟩
  have hdisAB' : Disjoint A' B' := disjoint_compl_right
  have hU : A' \ A ∪ A = A' := sdiff_union_of_subset hAA'
  have hUB : B' \ B ∪ B = B' := sdiff_union_of_subset hBB'
  have hcardA₀ : #(A' \ A) = #A' - K * m := by rw [card_sdiff_of_subset hAA', hAcard]
  have hcardB₀ : #(B' \ B) = #B' - K * m := by rw [card_sdiff_of_subset hBB', hBcard]
  have hKmB : K * m ≤ #B' := by rw [← hBcard]; exact card_le_card hBB'
  have hKmA : K * m ≤ #A' := by rw [← hAcard]; exact card_le_card hAA'
  have hnAB : #A' + #B' = n := by rw [hB', card_add_card_compl]
  have hminA : (#B' : ℝ) - s * n ≤ #(A' \ A'₀) := by
    have h' : #A'₀ ≤ #A' := card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub h']
    have : (#B' : ℝ) ≤ #A' := by exact_mod_cast hcard
    linarith
  have hminB : (#B' : ℝ) - s * n ≤ #(B' \ B'₀) := by
    have h' : #B'₀ ≤ #B' := card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub h']
    linarith
  have hmin : (#B' : ℝ) - s * n ≤ (M : ℝ) := by
    rw [hM, Nat.cast_min]; exact le_min hminA hminB
  have hKm'' : (M : ℝ) < (K * m : ℕ) + K := by exact_mod_cast hKm'
  refine
    { disjoint_A_A₀ := disjoint_sdiff
      disjoint_A_B := disjoint_of_subset_left hAA' (disjoint_of_subset_right hBB' hdisAB')
      disjoint_A_B₀ := disjoint_of_subset_left hAA'
        (disjoint_of_subset_right sdiff_subset hdisAB')
      disjoint_A₀_B := disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right hBB' hdisAB')
      disjoint_A₀_B₀ := disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right sdiff_subset hdisAB')
      disjoint_B_B₀ := disjoint_sdiff
      cover := ?_
      cross := ?_
      card_eq := by rw [hAcard, hBcard]
      dvd := by rw [hAcard]; exact dvd_mul_right K m
      card_exceptional_le := by rw [hcardA₀, hcardB₀]; omega
      card_exceptional := ?_
      few_A := ?_
      few_B := ?_ }
  · intro v
    by_cases hv : v ∈ A'
    · by_cases hvA : v ∈ A
      · exact .inl hvA
      · exact .inr (.inl (mem_sdiff.mpr ⟨hv, hvA⟩))
    · have hvB : v ∈ B' := by simpa [hB'] using hv
      by_cases hvB' : v ∈ B
      · exact .inr (.inr (.inl hvB'))
      · exact .inr (.inr (.inr (mem_sdiff.mpr ⟨hvB, hvB'⟩)))
  · rw [hU, hUB]
    calc (#(pairs G A' B') : ℝ) ≤ s ^ 2 * n ^ 2 := hcross
      _ ≤ ε₀ * n ^ 2 := mul_le_mul_of_nonneg_right hsε₀ (by positivity)
  · rw [hcardA₀, hcardB₀]
    have h1 : #A' - K * m + (#B' - K * m) = n - 2 * (K * m) := by omega
    rw [h1, Nat.cast_sub (by omega)]
    have hnB : (n : ℝ) = #A' + #B' := by exact_mod_cast hnAB.symm
    push_cast at hKm'' ⊢
    linarith
  · intro v hv
    have hv' := (mem_sdiff.mp (hAsub hv)).2
    simp only [hA'₀, mem_filter, not_and, not_le] at hv'
    have := hv' (hAA' hv)
    rw [hUB]
    calc (neighboursIn G B' v : ℝ) < s * n := this
      _ ≤ ε₀ * n := mul_le_mul_of_nonneg_right hsε hn0.le
  · intro v hv
    have hv' := (mem_sdiff.mp (hBsub hv)).2
    simp only [hB'₀, mem_filter, not_and, not_le] at hv'
    have := hv' (hBB' hv)
    rw [hU]
    calc (neighboursIn G A' v : ℝ) < s * n := this
      _ ≤ ε₀ * n := mul_le_mul_of_nonneg_right hsε hn0.le

/-- The arithmetic of Proposition 2.2.5: with `s ≤ 1/100`, `n ≥ 40` and `s² n ≥ 1`, a side of
size `b = ⌊(1 - 5s²) n / 2⌋` already forces more than `s² n²` crossing pairs. -/
theorem arith_framework_cut {s n D b : ℝ} (hs : 0 < s) (hs1 : s ≤ 1 / 100) (hn : 40 ≤ n)
    (hD : n / 2 ≤ D + 1) (hb₁ : b ≤ (1 - 5 * s ^ 2) * n / 2) (hb₂ : (1 - 5 * s ^ 2) * n / 2 - 1 < b) :
    s ^ 2 * n ^ 2 < (D + 1 - b) * b := by
  have hs2 : s ^ 2 ≤ 1 / 10000 := by nlinarith
  have hs2' : 0 < s ^ 2 := by positivity
  have h1 : 5 * s ^ 2 * n / 2 ≤ D + 1 - b := by nlinarith
  have h2 : 0 ≤ (1 - 5 * s ^ 2) * n / 2 - 1 := by nlinarith
  have h3 : 5 * s ^ 2 * n / 2 * ((1 - 5 * s ^ 2) * n / 2 - 1) ≤ (D + 1 - b) * b := by
    apply mul_le_mul h1 hb₂.le h2
    nlinarith
  have hnpos : 0 < n := by linarith
  have key : 0 < n * ((1 - 25 * s ^ 2) / 4) - 5 / 2 := by nlinarith
  have hP : 5 * s ^ 2 * n / 2 * ((1 - 5 * s ^ 2) * n / 2 - 1) - s ^ 2 * n ^ 2 =
      s ^ 2 * n * (n * ((1 - 25 * s ^ 2) / 4) - 5 / 2) := by ring
  have h4 : 0 < s ^ 2 * n * (n * ((1 - 25 * s ^ 2) / 4) - 5 / 2) :=
    mul_pos (mul_pos hs2' hnpos) key
  linarith

universe u

/-- **Proposition 2.2.5.** For `ε₀ ≤ 1` and `K ≥ 1` there are `ε_ex > 0` and `N` such that every
graph on `n ≥ N` vertices with minimum degree at least `n - 2⌊n/4⌋ - 1` which is `ε_ex`-close to
two disjoint copies of `K_{n/2}` has an `(ε₀, K)`-framework `(G, A, A₀, B, B₀)` in which every
vertex of `A' = A₀ ∪ A` has at least half of its neighbours in `A'` and every vertex of
`B' = B₀ ∪ B` at least half of its neighbours in `B'`. -/
theorem exists_framework (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (K : ℕ) (hK : 0 < K) :
    ∃ εex : ℝ, 0 < εex ∧ ∃ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj], N ≤ Fintype.card W →
      (∀ v, Fintype.card W - 2 * (Fintype.card W / 4) - 1 ≤ G.degree v) →
      IsCloseTwoCliques G εex →
      ∃ A A₀ B B₀ : Finset W, IsFramework G ε₀ K A A₀ B B₀ ∧
        (∀ v ∈ A₀ ∪ A, neighboursIn G (B₀ ∪ B) v ≤ neighboursIn G (A₀ ∪ A) v) ∧
        (∀ v ∈ B₀ ∪ B, neighboursIn G (A₀ ∪ A) v ≤ neighboursIn G (B₀ ∪ B) v) := by
  set s := ε₀ / 100 with hs_def
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 / 100 := by rw [hs_def]; linarith
  have hsε : s ≤ ε₀ := by rw [hs_def]; linarith
  have hs2 : s ^ 2 ≤ ε₀ := by nlinarith
  refine ⟨s ^ 2, by positivity, ⌈(4 * K + 4) / ε₀ + 1 / s ^ 2 + 40⌉₊, ?_⟩
  intro W _ _ G _ hN hδ hclose
  obtain ⟨A'', hA''card, hA''⟩ := hclose
  set n := Fintype.card W with hn_def
  have hnR : (4 * K + 4) / ε₀ + 1 / s ^ 2 + 40 ≤ (n : ℝ) := Nat.ceil_le.mp hN
  have hpos : 0 < (4 * K + 4) / ε₀ := by positivity
  have hpos' : 0 < 1 / s ^ 2 := by positivity
  have hn40 : (40 : ℝ) ≤ n := by linarith
  have hnK : (4 * K + 4 : ℝ) ≤ ε₀ * n := by
    have : (4 * K + 4) / ε₀ ≤ n := by linarith
    rw [div_le_iff₀ hε₀] at this; linarith
  have hns : 1 ≤ s ^ 2 * n := by
    have : 1 / s ^ 2 ≤ n := by linarith
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  set D := n - 2 * (n / 4) - 1 with hD_def
  have hD1 : D + 1 = n - 2 * (n / 4) := by omega
  have hDR : (n : ℝ) / 2 ≤ (D : ℝ) + 1 := by
    have h1 : 2 * (n / 4) ≤ n / 2 := by omega
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    have h3 : ((D + 1 : ℕ) : ℝ) = (n : ℝ) - ((2 * (n / 4) : ℕ) : ℝ) := by
      rw [hD1, Nat.cast_sub (by omega)]
    have h4 : ((2 * (n / 4) : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3 h4
    linarith
  set b := ⌊(1 - 5 * s ^ 2) * n / 2⌋₊ with hb_def
  have h5s : 5 * s ^ 2 ≤ 1 := by nlinarith
  have hb0 : 0 ≤ (1 - 5 * s ^ 2) * (n : ℝ) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by norm_num)
  have hb₁ : (b : ℝ) ≤ (1 - 5 * s ^ 2) * n / 2 := Nat.floor_le hb0
  have hb₂ : (1 - 5 * s ^ 2) * (n : ℝ) / 2 - 1 < b := by
    have := Nat.lt_floor_add_one ((1 - 5 * s ^ 2) * (n : ℝ) / 2); linarith
  set c := ⌊s ^ 2 * (n : ℝ) ^ 2⌋₊ with hc_def
  have hcR : (c : ℝ) ≤ s ^ 2 * n ^ 2 := Nat.floor_le (by positivity)
  have hX₀ : #(pairs G A'' A''ᶜ) ≤ c := Nat.le_floor hA''
  have hbD : b ≤ D + 1 := by
    have : (b : ℝ) ≤ (D : ℝ) + 1 := by nlinarith
    exact_mod_cast this
  have hc : c < (D + 1 - b) * b := by
    have h := arith_framework_cut hs hs1 hn40 hDR hb₁ hb₂
    have : ((D + 1 - b : ℕ) : ℝ) = (D : ℝ) + 1 - b := by
      rw [Nat.cast_sub hbD]; push_cast; ring
    have h' : (c : ℝ) < ((D + 1 - b) * b : ℕ) := by push_cast [this]; linarith
    exact_mod_cast h'
  have hhalf : (b : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have h1 : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod n 2
      have h2 := Nat.mod_lt n (show 0 < 2 by norm_num)
      have h3 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have h4 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show n % 2 ≤ 1 by omega)
      linarith
    nlinarith
  have hb₁' : b < #A'' := by rw [hA''card]; exact_mod_cast hhalf
  have hb₂' : b < #A''ᶜ := by
    rw [card_compl, hA''card]
    have : n / 2 ≤ n - n / 2 := by omega
    have h : b < n / 2 := by exact_mod_cast hhalf
    omega
  obtain ⟨X, hXe, hXb, hXcb, hXA, hXB⟩ :=
    exists_locally_optimal_cut G (fun v => hδ v) hc A'' hX₀ hb₁' hb₂'
  have hcross : (#(pairs G X Xᶜ) : ℝ) ≤ s ^ 2 * (n : ℝ) ^ 2 := by
    have : #(pairs G X Xᶜ) ≤ c := hXe.trans hX₀
    calc (#(pairs G X Xᶜ) : ℝ) ≤ c := by exact_mod_cast this
      _ ≤ _ := hcR
  -- the size condition for either labelling
  have hsize : ∀ Y : Finset W, b < #Y →
      (n : ℝ) - 2 * #Y + 2 * s * n + 2 * K ≤ ε₀ * n := by
    intro Y hY
    have hY' : (b : ℝ) + 1 ≤ #Y := by exact_mod_cast hY
    nlinarith
  by_cases hcmp : #Xᶜ ≤ #X
  · obtain ⟨A, A₀, B, B₀, hF, hA, hB⟩ :=
      exists_framework_of_cut G ε₀ s hs hsε hs2 K hK (by omega) X hcmp hcross (hsize _ hXcb)
    refine ⟨A, A₀, B, B₀, hF, ?_, ?_⟩
    · rw [hA, hB]; exact hXA
    · rw [hA, hB]; exact hXB
  · have hcmp' : #Xᶜᶜ ≤ #Xᶜ := by rw [compl_compl]; omega
    have hcross' : (#(pairs G Xᶜ Xᶜᶜ) : ℝ) ≤ s ^ 2 * (n : ℝ) ^ 2 := by
      rw [card_pairs_compl_comm]; exact hcross
    have hsz := hsize X hXb
    rw [← compl_compl X] at hsz
    obtain ⟨A, A₀, B, B₀, hF, hA, hB⟩ :=
      exists_framework_of_cut G ε₀ s hs hsε hs2 K hK (by omega) Xᶜ hcmp' hcross' hsz
    refine ⟨A, A₀, B, B₀, hF, ?_, ?_⟩
    · rw [hA, hB, compl_compl]; exact hXB
    · rw [hA, hB, compl_compl]; exact hXA

end CKLOT
