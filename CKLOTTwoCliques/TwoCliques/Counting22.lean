/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Framework

/-!
# Edges between partition classes (CKLOT, §2.2.1)

Counting statements for a vertex partition `S, Sᶜ` of a graph `G` on `n` vertices, with
`e(S, Sᶜ) = |pairs G S Sᶜ|` and `2 e(S) = |pairs G S S|`.

* `card_pairs_add_self`: in a `D`-regular graph, `e(S, Sᶜ) + 2 e(S) = |S| D`;
* `even_card_pairs_self`: `|pairs G S S|` is even;
* `odd_card_pairs_compl_iff` (Proposition 2.2.2(i));
* `four_mul_card_pairs_compl` (Proposition 2.2.2(ii), multiplied by `4`; `|S| (|S| - 1) -
  |pairs G S S|` is twice the number of non-edges inside `S`);
* `le_card_pairs_compl` (Proposition 2.2.1(ii));
* `card_pairs_sdiff_cases`, `le_card_pairs_sdiff_add`, `le_two_mul_card_pairs_sdiff_add`
  (Proposition 2.2.3);
* `card_pairs_le_card_pairs_sdiff_add`, `two_mul_neighboursIn_le_card_pairs`
  (Proposition 2.2.4).
-/

@[expose] public section

namespace CKLOT

open OverfullWork.PrunedCore Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### Regular graphs: pairs leaving and staying in a set -/

theorem card_pairs_add_compl {D : ℕ} (hreg : ∀ v, G.degree v = D) (X S : Finset V) :
    #(pairs G X Sᶜ) + #(pairs G X S) = #X * D := by
  rw [card_pairs, card_pairs, ← sum_add_distrib]
  calc ∑ a ∈ X, (neighboursIn G Sᶜ a + neighboursIn G S a) = ∑ _a ∈ X, D :=
        sum_congr rfl fun a _ => by rw [← hreg a, degree_eq_add G S a, add_comm]
    _ = #X * D := by rw [sum_const, smul_eq_mul]

theorem card_pairs_add_self {D : ℕ} (hreg : ∀ v, G.degree v = D) (S : Finset V) :
    #(pairs G S Sᶜ) + #(pairs G S S) = #S * D :=
  card_pairs_add_compl G hreg S S

/-- The number of ordered adjacent pairs inside a set is even (twice the number of edges of
the induced graph). -/
theorem even_card_pairs_self (S : Finset V) : Even #(pairs G S S) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x ∈ S ∧ y ∈ S
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have h := H.two_mul_card_edgeFinset
  have he : #(pairs G S S) = 2 * #H.edgeFinset := by
    rw [h]
    congr 1
    ext p
    simp only [pairs, mem_filter, mem_univ, true_and, H]
    tauto
  rw [he]
  exact even_two_mul _

/-- **Proposition 2.2.2(i).** In a `D`-regular graph, `e(S, Sᶜ)` is odd iff `|S|` and `D`
are both odd. -/
theorem odd_card_pairs_compl_iff {D : ℕ} (hreg : ∀ v, G.degree v = D) (S : Finset V) :
    Odd #(pairs G S Sᶜ) ↔ Odd #S ∧ Odd D := by
  rw [← Nat.odd_mul, ← card_pairs_add_self G hreg S, Nat.odd_add]
  have := even_card_pairs_self G S
  tauto

/-- **Proposition 2.2.2(ii)**, multiplied by `4`: in a `D`-regular graph on `n` vertices,
`4 e(S, Sᶜ) = 4 ē(S) + 4 ē(Sᶜ) + (2D + 2 - n) n - (|S| - |Sᶜ|)²`, where
`2 ē(S) = |S| (|S| - 1) - |pairs G S S|` counts the ordered non-adjacent pairs inside `S`. -/
theorem four_mul_card_pairs_compl {D : ℕ} (hreg : ∀ v, G.degree v = D) (S : Finset V) :
    (4 * #(pairs G S Sᶜ) : ℤ) =
      2 * ((#S : ℤ) * (#S - 1) - #(pairs G S S)) +
        2 * ((#Sᶜ : ℤ) * (#Sᶜ - 1) - #(pairs G Sᶜ Sᶜ)) +
        (2 * (D : ℤ) + 2 - Fintype.card V) * Fintype.card V - ((#S : ℤ) - #Sᶜ) ^ 2 := by
  have h1 := card_pairs_add_self G hreg S
  have h2 := card_pairs_add_self G hreg Sᶜ
  rw [card_pairs_compl_comm] at h2
  have h1' : (#(pairs G S Sᶜ) : ℤ) + #(pairs G S S) = #S * D := by exact_mod_cast h1
  have h2' : (#(pairs G S Sᶜ) : ℤ) + #(pairs G Sᶜ Sᶜ) = #Sᶜ * D := by exact_mod_cast h2
  rw [← card_add_card_compl S]
  push_cast
  linear_combination 2 * h1' + 2 * h2'

/-! ### Proposition 2.2.1(ii) -/

theorem le_sub_mul_of_le {b D : ℕ} (hb : 1 ≤ b) (hbD : b ≤ D) : D ≤ (D + 1 - b) * b := by
  obtain ⟨k, rfl⟩ : ∃ k, D = b + k := ⟨D - b, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  rw [show j + 1 + k + 1 - (j + 1) = k + 1 by omega]
  nlinarith [Nat.zero_le (k * j)]

/-- **Proposition 2.2.1(ii).** If `δ(G) ≥ D ≥ n - 2⌊n/4⌋ - 1` then `e(S, Sᶜ) ≥ D` for every
partition into two non-empty sets, unless `n ≡ 0 (mod 4)`, `D = n/2 - 1` and
`|S| = |Sᶜ| = n/2`. (For `S = ∅` or `S = V` the bound fails, hence the non-emptiness
hypotheses.) -/
theorem le_card_pairs_compl {D : ℕ} (hδ : ∀ v, D ≤ G.degree v)
    (hD : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D) (S : Finset V)
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    D ≤ #(pairs G S Sᶜ) ∨
      (Fintype.card V % 4 = 0 ∧ D = Fintype.card V / 2 - 1 ∧ #S = Fintype.card V / 2) := by
  have h1 := card_pairs_compl_ge G hδ S
  have h2 := card_pairs_compl_ge G hδ Sᶜ
  rw [card_pairs_compl_comm] at h2
  have hn := card_add_card_compl S
  have ha := hS.card_pos
  have hb := hSc.card_pos
  rcases le_total #S #Sᶜ with hab | hab
  · by_cases hbD : #S ≤ D
    · exact .inl ((le_sub_mul_of_le ha hbD).trans h1)
    · right; omega
  · by_cases hbD : #Sᶜ ≤ D
    · exact .inl ((le_sub_mul_of_le hb hbD).trans h2)
    · right; omega

/-! ### Proposition 2.2.3 -/

theorem card_pairs_self_le_int (T : Finset V) : (#(pairs G T T) : ℤ) ≤ #T * (#T - 1) := by
  rw [card_pairs]
  push_cast
  calc ∑ a ∈ T, (neighboursIn G T a : ℤ) ≤ ∑ _a ∈ T, ((#T : ℤ) - 1) :=
        sum_le_sum fun a ha => by
          have := neighboursIn_le_card_sub_one G ha
          have h1 : 1 ≤ #T := card_pos.mpr ⟨a, ha⟩
          omega
    _ = #T * (#T - 1) := by rw [sum_const, nsmul_eq_mul]

/-- Counting non-adjacent ordered pairs: for `X ⊆ A`, the ordered non-adjacent pairs starting
in `X` are at most half of those inside `A` plus `|X| (|X| - 1) / 2`. -/
theorem two_mul_nonadj_le (A X : Finset V) (hX : X ⊆ A) :
    2 * ((#X : ℤ) * (#A - 1) - #(pairs G X A)) ≤
      ((#A : ℤ) * (#A - 1) - #(pairs G A A)) + #X * (#X - 1) := by
  have hd : Disjoint X (A \ X) := disjoint_sdiff
  have h1 := pairs_union_right G (A := X) hd
  rw [union_sdiff_of_subset hX] at h1
  have h2 := pairs_union_left G (A := A) hd
  rw [union_sdiff_of_subset hX] at h2
  have h3 := pairs_union_right G (A := A \ X) hd
  rw [union_sdiff_of_subset hX] at h3
  have h4 := card_pairs_comm G (A \ X) X
  have h5 := card_pairs_self_le_int G (A \ X)
  have h6 := card_sdiff_add_card_eq_card hX
  have h6' : (#A : ℤ) = #(A \ X) + #X := by exact_mod_cast h6.symm
  have h1' : (#(pairs G X A) : ℤ) = #(pairs G X X) + #(pairs G X (A \ X)) := by
    exact_mod_cast h1
  have h2' : (#(pairs G A A) : ℤ) = #(pairs G X A) + #(pairs G (A \ X) A) := by
    exact_mod_cast h2
  have h3' : (#(pairs G (A \ X) A) : ℤ) = #(pairs G (A \ X) X) + #(pairs G (A \ X) (A \ X)) := by
    exact_mod_cast h3
  have h4' : (#(pairs G (A \ X) X) : ℤ) = #(pairs G X (A \ X)) := by exact_mod_cast h4
  have h7 : (0 : ℤ) ≤ #(pairs G X X) := Nat.cast_nonneg _
  rw [h6']
  linarith

/-- If every vertex of `A` has at most `D / 2` neighbours in `T`, then `2 e(A, T) ≤ |A| D`. -/
theorem two_mul_card_pairs_le {A T : Finset V} {D : ℕ}
    (h : ∀ v ∈ A, 2 * neighboursIn G T v ≤ D) : 2 * #(pairs G A T) ≤ #A * D := by
  rw [card_pairs, mul_sum]
  calc ∑ a ∈ A, 2 * neighboursIn G T a ≤ ∑ _a ∈ A, D := sum_le_sum h
    _ = #A * D := by rw [sum_const, smul_eq_mul]

/-- Removing `U` from both sides loses only the pairs at `U ∩ S` and `U \ S`. -/
theorem card_pairs_le_sdiff (S U : Finset V) :
    #(pairs G S Sᶜ) ≤
      #(pairs G (S \ U) (Sᶜ \ U)) + #(pairs G (U ∩ S) Sᶜ) + #(pairs G (U \ S) S) := by
  have h : pairs G S Sᶜ ⊆ pairs G (S \ U) (Sᶜ \ U) ∪ pairs G (U ∩ S) Sᶜ ∪ pairs G S (U \ S) := by
    intro p hp
    simp only [pairs, mem_filter, mem_univ, true_and, mem_compl, mem_union, mem_sdiff,
      mem_inter] at hp ⊢
    by_cases h1 : p.1 ∈ U <;> by_cases h2 : p.2 ∈ U <;> tauto
  rw [← card_pairs_comm G S (U \ S)]
  exact (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem cast_mul_pred (m : ℕ) : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * (m - 1) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · push_cast [Nat.cast_sub h]
    ring

/-- Proposition 2.2.3 for `|Sᶜ| ≤ |S|`. -/
theorem card_pairs_sdiff_cases_of_le {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hn : Fintype.card V ≤ 2 * D + 1) (S : Finset V) (hSc : D ≤ 2 * #Sᶜ) (hle : #Sᶜ ≤ #S)
    (hA : ∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ D) (hB : ∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ D)
    (U : Finset V) (hU : #U ≤ 3) :
    D ≤ #(pairs G (S \ U) (Sᶜ \ U)) ∨
      (2 * D ≤ Fintype.card V + 6 ∧
        (2 * (D : ℤ) + 2 - Fintype.card V) * Fintype.card V ≤
          4 * #(pairs G (S \ U) (Sᶜ \ U)) + 112) := by
  have hcov := card_pairs_le_sdiff G S U
  have hXY := card_inter_add_card_sdiff U S
  have hXS : U ∩ S ⊆ S := inter_subset_right
  have hYS : U \ S ⊆ Sᶜ := fun v hv => mem_compl.mpr (mem_sdiff.mp hv).2
  have hn' := card_add_card_compl S
  by_cases hcase : #Sᶜ + 4 ≤ D
  · -- `|B| ≤ D - 4`: Proposition 2.2.1(i)
    left
    have h1 := card_pairs_compl_ge G (fun v => (hreg v).ge) Sᶜ
    rw [card_pairs_compl_comm] at h1
    have h5 : 5 * #Sᶜ ≤ (D + 1 - #Sᶜ) * #Sᶜ := Nat.mul_le_mul_right _ (by omega)
    have hX := two_mul_card_pairs_le G (fun v hv => hA v (hXS hv))
    have hY := two_mul_card_pairs_le G (fun v hv => hB v (hYS hv))
    have h3 : #(U ∩ S) * D + #(U \ S) * D ≤ 3 * D := by
      rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · -- `|B| ≥ D - 3`: the degree comparison and Proposition 2.2.2(ii)
    right
    refine ⟨by omega, ?_⟩
    have hE := four_mul_card_pairs_compl G hreg S
    have hpX := card_pairs_add_compl G hreg (U ∩ S) S
    have hpY := card_pairs_add_compl G hreg (U \ S) Sᶜ
    rw [compl_compl] at hpY
    have hNA := two_mul_nonadj_le G S (U ∩ S) hXS
    have hNB := two_mul_nonadj_le G Sᶜ (U \ S) hYS
    set a := #S with ha
    set b := #Sᶜ with hb
    set x := #(U ∩ S) with hx
    set y := #(U \ S) with hy
    have hcov' : (#(pairs G S Sᶜ) : ℤ) ≤ #(pairs G (S \ U) (Sᶜ \ U)) +
        #(pairs G (U ∩ S) Sᶜ) + #(pairs G (U \ S) S) := by exact_mod_cast hcov
    have hpX' : (#(pairs G (U ∩ S) Sᶜ) : ℤ) + #(pairs G (U ∩ S) S) = x * D := by
      exact_mod_cast hpX
    have hpY' : (#(pairs G (U \ S) S) : ℤ) + #(pairs G (U \ S) Sᶜ) = y * D := by
      exact_mod_cast hpY
    have hx0 : (0 : ℤ) ≤ x := Nat.cast_nonneg _
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg _
    have hxy : (x : ℤ) + y ≤ 3 := by exact_mod_cast (show x + y ≤ 3 by omega)
    have hDa : (D : ℤ) ≤ a + 3 := by exact_mod_cast (show D ≤ a + 3 by omega)
    have hDb : (D : ℤ) ≤ b + 3 := by exact_mod_cast (show D ≤ b + 3 by omega)
    have hxD : (x : ℤ) * D ≤ x * (a + 3) := mul_le_mul_of_nonneg_left hDa hx0
    have hyD : (y : ℤ) * D ≤ y * (b + 3) := mul_le_mul_of_nonneg_left hDb hy0
    have hxx : (x : ℤ) * (x - 1) ≤ x * 2 := mul_le_mul_of_nonneg_left (by linarith) hx0
    have hyy : (y : ℤ) * (y - 1) ≤ y * 2 := mul_le_mul_of_nonneg_left (by linarith) hy0
    have hab0 : (0 : ℤ) ≤ (a : ℤ) - b := by
      have : (b : ℤ) ≤ a := by exact_mod_cast hle
      linarith
    have hab7 : (a : ℤ) - b ≤ 7 := by
      have : a ≤ b + 7 := by omega
      have : (a : ℤ) ≤ b + 7 := by exact_mod_cast this
      linarith
    have hsq : ((a : ℤ) - b) ^ 2 ≤ 49 := by
      have := mul_le_mul hab7 hab7 hab0 (by norm_num)
      nlinarith
    linarith

/-- **Proposition 2.2.3.** Let `G` be `D`-regular on `n ≤ 2D + 1` vertices, `S, Sᶜ` a
partition with `|S|, |Sᶜ| ≥ D/2` and `Δ(G[S, Sᶜ]) ≤ D/2`, and `|U| ≤ 3`. Then either
`e_{G-U}(S, Sᶜ) ≥ D`, or `2D ≤ n + 6` and `4 e_{G-U}(S, Sᶜ) ≥ (2D + 2 - n) n - 112`.
(The bound `4 e_{G-U} ≥ (2D + 2 - n) n - 112` alone fails when `n` is much smaller than `2D`:
two copies of `K_{100}` joined by a `99`-regular bipartite graph, `D = 198`, `|U| = 3`.) -/
theorem card_pairs_sdiff_cases {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hn : Fintype.card V ≤ 2 * D + 1) (S : Finset V) (hS : D ≤ 2 * #S) (hSc : D ≤ 2 * #Sᶜ)
    (hA : ∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ D) (hB : ∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ D)
    (U : Finset V) (hU : #U ≤ 3) :
    D ≤ #(pairs G (S \ U) (Sᶜ \ U)) ∨
      (2 * D ≤ Fintype.card V + 6 ∧
        (2 * (D : ℤ) + 2 - Fintype.card V) * Fintype.card V ≤
          4 * #(pairs G (S \ U) (Sᶜ \ U)) + 112) := by
  rcases le_total #Sᶜ #S with h | h
  · exact card_pairs_sdiff_cases_of_le G hreg hn S hSc h hA hB U hU
  · have := card_pairs_sdiff_cases_of_le G hreg hn Sᶜ (by rwa [compl_compl])
      (by rwa [compl_compl]) (by simpa only [compl_compl] using hB)
      (by simpa only [compl_compl] using hA) U hU
    rwa [compl_compl, card_pairs_comm G (Sᶜ \ U) (S \ U)] at this

/-- **Proposition 2.2.3**, case `D ≥ n/2`: `e_{G-U}(S, Sᶜ) ≥ D - 28`. -/
theorem le_card_pairs_sdiff_add {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hn : Fintype.card V ≤ 2 * D) (S : Finset V) (hS : D ≤ 2 * #S) (hSc : D ≤ 2 * #Sᶜ)
    (hA : ∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ D) (hB : ∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ D)
    (U : Finset V) (hU : #U ≤ 3) :
    D ≤ #(pairs G (S \ U) (Sᶜ \ U)) + 28 := by
  rcases card_pairs_sdiff_cases G hreg (by omega) S hS hSc hA hB U hU with h | ⟨h1, h2⟩
  · omega
  · by_contra hc
    have hD4 : 4 ≤ D := by omega
    have key : (2 * (D : ℤ) + 2 - Fintype.card V) * Fintype.card V - 4 * D =
        (2 * D - Fintype.card V) * (Fintype.card V - 2) := by ring
    have ht : (0 : ℤ) ≤ 2 * D - Fintype.card V := by
      have : (Fintype.card V : ℤ) ≤ 2 * D := by exact_mod_cast hn
      linarith
    have hn2 : (0 : ℤ) ≤ Fintype.card V - 2 := by
      have : 2 ≤ Fintype.card V := by omega
      have : (2 : ℤ) ≤ Fintype.card V := by exact_mod_cast this
      linarith
    have := mul_nonneg ht hn2
    have hc' : (#(pairs G (S \ U) (Sᶜ \ U)) : ℤ) + 28 < D := by
      exact_mod_cast (not_le.mp hc)
    linarith

/-- **Proposition 2.2.3**, case `D = (n - 1)/2`: `e_{G-U}(S, Sᶜ) ≥ D/2 - 28`. -/
theorem le_two_mul_card_pairs_sdiff_add {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (hn : 2 * D + 1 = Fintype.card V) (S : Finset V) (hS : D ≤ 2 * #S) (hSc : D ≤ 2 * #Sᶜ)
    (hA : ∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ D) (hB : ∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ D)
    (U : Finset V) (hU : #U ≤ 3) :
    D ≤ 2 * #(pairs G (S \ U) (Sᶜ \ U)) + 56 := by
  rcases card_pairs_sdiff_cases G hreg hn.ge S hS hSc hA hB U hU with h | ⟨-, h2⟩
  · omega
  · have hf : (2 * (D : ℤ) + 2 - Fintype.card V) * Fintype.card V = 2 * D + 1 := by
      rw [← hn]; push_cast; ring
    rw [hf] at h2
    omega

/-! ### Proposition 2.2.4 -/

/-- Proposition 2.2.4 for `|S| = D + 1`. -/
theorem card_pairs_le_card_pairs_sdiff_add_of_card {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (S : Finset V) (hS : #S = D + 1) (X : Finset V) (hX : X ⊆ S) :
    #(pairs G X Sᶜ) ≤ #(pairs G (S \ X) Sᶜ) + #X * (#X - 1) := by
  have h1 := card_pairs_add_compl G hreg X S
  have h2 := card_pairs_add_self G hreg S
  have h3 := two_mul_nonadj_le G S X hX
  have h4 := pairs_union_left G (A := Sᶜ) (disjoint_sdiff : Disjoint X (S \ X))
  rw [union_sdiff_of_subset hX] at h4
  have hD : (D : ℤ) = #S - 1 := by rw [hS]; push_cast; ring
  have h1' : (#(pairs G X Sᶜ) : ℤ) + #(pairs G X S) = #X * (#S - 1) := by
    rw [← hD]; exact_mod_cast h1
  have h2' : (#(pairs G S Sᶜ) : ℤ) + #(pairs G S S) = #S * (#S - 1) := by
    rw [← hD]; exact_mod_cast h2
  have h4' : (#(pairs G S Sᶜ) : ℤ) = #(pairs G X Sᶜ) + #(pairs G (S \ X) Sᶜ) := by
    exact_mod_cast h4
  have key : (#(pairs G X Sᶜ) : ℤ) ≤ #(pairs G (S \ X) Sᶜ) + ((#X * (#X - 1) : ℕ) : ℤ) := by
    rw [cast_mul_pred]
    linarith
  exact_mod_cast key

/-- **Proposition 2.2.4.** Let `G` be `(n/2 - 1)`-regular with `n ≡ 0 (mod 4)` and
`|S| = n/2`. Then `e(X, Sᶜ) ≤ e(S ∖ X, Sᶜ) + |X| (|X| - 1)` for every `X ⊆ S`. -/
theorem card_pairs_le_card_pairs_sdiff_add {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (h4 : Fintype.card V % 4 = 0) (hD : D = Fintype.card V / 2 - 1) (S : Finset V)
    (hS : #S = Fintype.card V / 2) (X : Finset V) (hX : X ⊆ S) :
    #(pairs G X Sᶜ) ≤ #(pairs G (S \ X) Sᶜ) + #X * (#X - 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hS0 : S = ∅ := card_eq_zero.mp (by omega)
    have hX0 : X = ∅ := subset_empty.mp (hS0 ▸ hX)
    subst hX0
    rw [card_pairs, sum_empty]
    exact Nat.zero_le _
  · exact card_pairs_le_card_pairs_sdiff_add_of_card G hreg S (by omega) X hX

theorem two_mul_neighboursIn_le_of_card {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (S : Finset V) (hS : #S = D + 1) {v : V} (hv : v ∈ S) :
    2 * neighboursIn G Sᶜ v ≤ #(pairs G S Sᶜ) := by
  have hvS : {v} ⊆ S := singleton_subset_iff.mpr hv
  have h := card_pairs_le_card_pairs_sdiff_add_of_card G hreg S hS {v} hvS
  have h1 : #(pairs G {v} Sᶜ) = neighboursIn G Sᶜ v := by rw [card_pairs, sum_singleton]
  have h2 := pairs_union_left G (A := Sᶜ) (disjoint_sdiff : Disjoint {v} (S \ {v}))
  rw [union_sdiff_of_subset hvS] at h2
  rw [card_singleton] at h
  omega

/-- **Proposition 2.2.4**, second part: `Δ(G[S, Sᶜ]) ≤ e(S, Sᶜ)/2`. -/
theorem two_mul_neighboursIn_le_card_pairs {D : ℕ} (hreg : ∀ v, G.degree v = D)
    (h4 : Fintype.card V % 4 = 0) (hD : D = Fintype.card V / 2 - 1) (S : Finset V)
    (hS : #S = Fintype.card V / 2) :
    (∀ v ∈ S, 2 * neighboursIn G Sᶜ v ≤ #(pairs G S Sᶜ)) ∧
      (∀ v ∈ Sᶜ, 2 * neighboursIn G S v ≤ #(pairs G S Sᶜ)) := by
  have hn := card_add_card_compl S
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    exact two_mul_neighboursIn_le_of_card G hreg S (by omega) hv
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have := two_mul_neighboursIn_le_of_card G hreg Sᶜ (by omega) hv
    rwa [compl_compl, card_pairs_comm G Sᶜ S] at this

end CKLOT
