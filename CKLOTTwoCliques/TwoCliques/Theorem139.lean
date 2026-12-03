/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ApproxDecomp
public import CKLOTTwoCliques.TwoCliques.Scheme
public import CKLOTTwoCliques.Trichotomy

/-!
# Many edge-disjoint Hamilton cycles in graphs close to two cliques (CKLOT, Theorem 1.3.9)

`exists_hamilton_cycles_two_cliques`: for every `η > 0` there are `ε_ex > 0` and `n₀` such that
every graph `G` on `n ≥ n₀` vertices with `δ(G) ≥ n/2` which is `ε_ex`-close to the union of two
disjoint copies of `K_{n/2}` contains at least `(1/4 - η) n` edge-disjoint Hamilton cycles.

Proof (as in the memoir): a framework (Proposition 2.2.5), a `(K, m, ε₀)`-partition with a scheme
and an exceptional scheme (Lemma 2.4.2), localized Hamilton exceptional systems with `ℓ = 1`
(Lemma 2.5.3), and Lemma 2.5.4.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

variable {V : Type*}

/-- The number of `AA`-paths of an exceptional cover is at most `|A₀ ∪ B₀|`. -/
theorem ExcSys.na_le [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : J.na ≤ #(A₀ ∪ B₀) := by
  have h' := hJ.nodup
  unfold ExcSys.verts at h'
  obtain ⟨-, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hD : ∀ k k', k ≠ k' → (J.aa k).toList.Disjoint (J.aa k').toList := by
    intro k k' hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact hpw.1.2.1 h1
    · exact (hpw.1.2.1 h1).symm
  have hne : ∀ k, (J.aa k).inner ≠ [] := hJ.aa_inner
  let f : Fin J.na → V := fun k => (J.aa k).inner.head (hne k)
  have hfmem : ∀ k, f k ∈ (J.aa k).inner := fun k => List.head_mem _
  have hfin : ∀ k, f k ∈ (J.aa k).toList := fun k =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (hfmem k))
  have hinj : Function.Injective f := by
    intro k k' h
    by_contra hk
    exact hD k k' hk (hfin k) (h ▸ hfin k')
  calc J.na = #(univ.image f) := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ #(A₀ ∪ B₀) := card_le_card fun v hv => by
        obtain ⟨k, -, rfl⟩ := mem_image.mp hv
        exact hJ.inner_mem _ (J.mem_paths_aa k) _ (hfmem k)

/-- The number of `BB`-paths of an exceptional cover is at most `|A₀ ∪ B₀|`. -/
theorem ExcSys.nb_le [DecidableEq V] {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) : J.nb ≤ #(A₀ ∪ B₀) := by
  have h' := hJ.nodup
  unfold ExcSys.verts at h'
  obtain ⟨-, hpw⟩ := List.nodup_flatten.mp h'
  simp only [ExcSys.paths, List.map_append, List.map_ofFn, List.pairwise_append,
    List.pairwise_ofFn, List.mem_append, List.mem_ofFn, Function.comp_apply] at hpw
  have hD : ∀ k k', k ≠ k' → (J.bb k).toList.Disjoint (J.bb k').toList := by
    intro k k' hk
    rcases lt_or_gt_of_ne hk with h1 | h1
    · exact hpw.2.1 h1
    · exact (hpw.2.1 h1).symm
  have hne : ∀ k, (J.bb k).inner ≠ [] := hJ.bb_inner
  let f : Fin J.nb → V := fun k => (J.bb k).inner.head (hne k)
  have hfmem : ∀ k, f k ∈ (J.bb k).inner := fun k => List.head_mem _
  have hfin : ∀ k, f k ∈ (J.bb k).toList := fun k =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (hfmem k))
  have hinj : Function.Injective f := by
    intro k k' h
    by_contra hk
    exact hD k k' hk (hfin k) (h ▸ hfin k')
  calc J.nb = #(univ.image f) := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ #(A₀ ∪ B₀) := card_le_card fun v hv => by
        obtain ⟨k, -, rfl⟩ := mem_image.mp hv
        exact hJ.inner_mem _ (J.mem_paths_bb k) _ (hfmem k)

set_option maxHeartbeats 4000000 in
/-- **Theorem 1.3.9.** For every `η > 0` there are `ε_ex > 0` and `n₀` such that every graph on
`n ≥ n₀` vertices with `δ(G) ≥ n/2` which is `ε_ex`-close to two disjoint cliques `K_{n/2}` has
at least `(1/4 - η) n` edge-disjoint Hamilton cycles `T s`. The edges of `T s` are recorded by
symmetric relations `E s ≤ G` (consecutive vertices of `T s`, cyclically, are `E s`-related),
which are pairwise disjoint. -/
theorem exists_hamilton_cycles_two_cliques (η : ℝ) (hη : 0 < η) :
    ∃ εex : ℝ, 0 < εex ∧ ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], n₀ ≤ Fintype.card V →
      (∀ v, Fintype.card V ≤ 2 * G.degree v) → IsCloseTwoCliques G εex →
      ∃ N : ℕ, (1 / 4 - η) * Fintype.card V ≤ N ∧
        ∃ T : Fin N → List V, ∃ E : Fin N → V → V → Prop,
          (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
          (∀ s u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
          (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) := by
  -- the constants
  set η' := min η (1 / 8) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hη'η : η' ≤ η := min_le_left _ _
  have hη'8 : η' ≤ 1 / 8 := min_le_right _ _
  set p : ℝ := η' / 256 with hp
  have hp0 : 0 < p := by positivity
  have hp16 : p ≤ 1 / 16 := by rw [hp]; linarith
  set c₀ : ℝ := (1 / 10240) ^ 2 / 4 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀1 : c₀ ≤ 1 / 1000000 := by rw [hc₀]; norm_num
  clear_value c₀
  obtain ⟨K', hK'2, hK'p, hK'η⟩ : ∃ K' : ℕ, 2 ≤ K' ∧ 1 / (c₀ * p) ≤ K' ∧ 256 / η' ≤ K' := by
    obtain ⟨k, hk⟩ := exists_nat_ge (1 / (c₀ * p) + 256 / η' + 2)
    have h1 : 0 ≤ 1 / (c₀ * p) := by positivity
    have h2 : 0 ≤ 256 / η' := by positivity
    refine ⟨k, ?_, by linarith, by linarith⟩
    have : (2 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set K := 2 * K' + 1 with hK
  have hK0 : 0 < K := by omega
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hK'R : (2 : ℝ) ≤ K' := by exact_mod_cast hK'2
  have hKK' : (K : ℝ) = 2 * K' + 1 := by rw [hK]; push_cast; ring
  set ε₁ : ℝ := η' / 24 with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set ε₀ : ℝ := c₀ * η' * ε₁ ^ 2 / (10000 * (K : ℝ) ^ 6) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set ε₂ : ℝ := 6 * ε₀ with hε₂
  set ε₁' : ℝ := (4 * ε₁ + ε₀) / (K : ℝ) ^ 2 + 7 * ε₀ with hε₁'
  set φ : ℝ := η' / 2 with hφ
  set ρ : ℝ := η' / 4 with hρ
  -- smallness of `ε₀`
  have hK6 : (K : ℝ) ≤ (K : ℝ) ^ 6 := by
    have := pow_le_pow_right₀ hKR (by norm_num : 1 ≤ 6)
    simpa using this
  have hK2 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 6 := pow_le_pow_right₀ hKR (by norm_num)
  have hK4 : (K : ℝ) ^ 4 ≤ (K : ℝ) ^ 6 := pow_le_pow_right₀ hKR (by norm_num)
  have hK5 : (K : ℝ) ^ 5 ≤ (K : ℝ) ^ 6 := pow_le_pow_right₀ hKR (by norm_num)
  have hε₁1 : ε₁ ≤ 1 / 192 := by rw [hε₁]; linarith
  have hε₀K : ε₀ * (10000 * (K : ℝ) ^ 6) = c₀ * η' * ε₁ ^ 2 := by
    rw [hε₀]; field_simp
  have hεsq : ε₁ ^ 2 ≤ 1 := by nlinarith
  have hcη : c₀ * η' * ε₁ ^ 2 ≤ c₀ * η' := by
    have := mul_le_mul_of_nonneg_left hεsq (by positivity : (0 : ℝ) ≤ c₀ * η')
    linarith
  clear_value ε₀
  have hε₀K' : (K : ℝ) ^ 6 * ε₀ * 10000 = c₀ * η' * ε₁ ^ 2 := by rw [← hε₀K]; ring
  have hmaster : (K : ℝ) ^ 6 * ε₀ ≤ c₀ * η' / 10000 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
    exact hε₀K'.trans_le hcη
  have hcη6 : c₀ * η' ≤ 1 / 1000000 * η' := mul_le_mul_of_nonneg_right hc₀1 hη'0.le
  have hcη8 : c₀ * η' ≤ c₀ * (1 / 8) := mul_le_mul_of_nonneg_left hη'8 hc₀0.le
  have hK6ε : (K : ℝ) ^ 6 * ε₀ ≤ η' / 10 ^ 10 := by linarith
  have hKε : (K : ℝ) * ε₀ ≤ (K : ℝ) ^ 6 * ε₀ := mul_le_mul_of_nonneg_right hK6 hε₀0.le
  have hK2ε : (K : ℝ) ^ 2 * ε₀ ≤ (K : ℝ) ^ 6 * ε₀ := mul_le_mul_of_nonneg_right hK2 hε₀0.le
  have hK4ε : (K : ℝ) ^ 4 * ε₀ ≤ (K : ℝ) ^ 6 * ε₀ := mul_le_mul_of_nonneg_right hK4 hε₀0.le
  have hK5ε : (K : ℝ) ^ 5 * ε₀ ≤ (K : ℝ) ^ 6 * ε₀ := mul_le_mul_of_nonneg_right hK5 hε₀0.le
  have hεK : 1 * ε₀ ≤ (K : ℝ) * ε₀ := mul_le_mul_of_nonneg_right hKR hε₀0.le
  have hε₀small : ε₀ ≤ η' / 10 ^ 10 := by linarith
  have hε₀ε₁ : ε₀ ≤ ε₁ := by rw [hε₁]; linarith
  -- the scheme hierarchy and the conditions of Lemma 2.5.3 on the constants
  have hε₁sq : (K : ℝ) ^ 6 * ε₀ ≤ ε₁ ^ 2 / 10 ^ 10 := by
    have h1 : c₀ * η' ≤ 1 / 10 ^ 6 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ε₁)
    have h3 : (K : ℝ) ^ 6 * ε₀ * 10000 ≤ 1 / 10 ^ 6 * ε₁ ^ 2 := hε₀K'.trans_le h2
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 10)]
    calc (K : ℝ) ^ 6 * ε₀ * 10 ^ 10 = (K : ℝ) ^ 6 * ε₀ * 10000 * 10 ^ 6 := by ring
      _ ≤ 1 / 10 ^ 6 * ε₁ ^ 2 * 10 ^ 6 :=
        mul_le_mul_of_nonneg_right h3 (by norm_num)
      _ = ε₁ ^ 2 := by ring
  have hsch : 4 * ((K : ℝ) + 2) * (K : ℝ) ^ 2 * ε₀ ≤ (ε₁ / (2 * K)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hK3 : (K : ℝ) + 2 ≤ 3 * K := by linarith
    have e1 : 4 * ((K : ℝ) + 2) * (K : ℝ) ^ 2 * ε₀ * (2 * K) ^ 2 =
        16 * (((K : ℝ) + 2) * ((K : ℝ) ^ 4 * ε₀)) := by ring
    have h3 := mul_le_mul_of_nonneg_right hK3 (by positivity : (0 : ℝ) ≤ (K : ℝ) ^ 4 * ε₀)
    have e2 : 3 * (K : ℝ) * ((K : ℝ) ^ 4 * ε₀) = 3 * ((K : ℝ) ^ 5 * ε₀) := by ring
    rw [e1]
    linarith
  have h253ε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε₁ ^ 2 := by
    have : 0 ≤ ε₁ ^ 2 := sq_nonneg _
    linarith
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hε₁'eq : 2 * (K : ℝ) ^ 2 * ε₁' = 2 * (4 * ε₁ + ε₀) + 14 * ((K : ℝ) ^ 2 * ε₀) := by
    rw [hε₁']; field_simp; ring
  have h253φ : 4 * ε₁ + ε₀ + 2 * (K : ℝ) ^ 2 * ε₁' ≤ 2 * φ := by
    rw [hε₁'eq, hφ, hε₁]; linarith
  have h253small : ε₀ + 6 * ε₁ + (K : ℝ) ^ 2 * ε₀ ≤ 1 / 8 := by rw [hε₁]; linarith
  have h253ε₁ : (4 * ε₁ + ε₀) / (K : ℝ) ^ 2 + ε₀ ≤ ε₁' := by rw [hε₁']; linarith
  have hε₁'7 : 7 * ε₀ ≤ ε₁' := by
    have : 0 ≤ (4 * ε₁ + ε₀) / (K : ℝ) ^ 2 := by positivity
    rw [hε₁']; linarith
  -- the other results
  obtain ⟨εex, hεex, Nfw, hNfw⟩ := exists_framework.{u} ε₀ hε₀0 (by linarith) K hK0
  obtain ⟨Nsc, hNsc⟩ := exists_scheme.{u} K hK0 ε₀ hε₀0
  obtain ⟨N54, hN54⟩ := exists_approx_decomposition.{u} K' hK'2 p hp0 hp16
  set S : ℝ := N54 + 256 / p ^ 2 + 2 * (K' + 2) / c₀ + 64 * (K' + 2) / η' + 64 + 512 / η'
    with hS
  set Big : ℝ := 4 * K * S + 2 * (K : ℝ) ^ 2 * K' / η' + 4 * (K : ℝ) ^ 2 / ε₁ + 16 / ε₀ + 8
    with hBig
  obtain ⟨n₀', hn₀'⟩ := exists_nat_ge Big
  refine ⟨εex, hεex, max Nfw (max Nsc n₀'), ?_⟩
  intro V _ _ G _ hn hδ hclose
  set n := Fintype.card V with hn_def
  have hn₀n : n₀' ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnBig : Big ≤ n := hn₀'.trans (by exact_mod_cast hn₀n)
  have hnR0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  -- the parts of `Big`
  have hS0 : 0 ≤ S := by positivity
  have hBigS : 4 * K * S ≤ (n : ℝ) := by
    have : 0 ≤ 2 * (K : ℝ) ^ 2 * K' / η' + 4 * (K : ℝ) ^ 2 / ε₁ + 16 / ε₀ + 8 := by positivity
    linarith
  have hnK2K' : 2 * (K : ℝ) ^ 2 * K' / η' ≤ n := by
    have : 0 ≤ 4 * K * S + 4 * (K : ℝ) ^ 2 / ε₁ + 16 / ε₀ + 8 := by positivity
    linarith
  have hnε₁ : 4 * (K : ℝ) ^ 2 / ε₁ ≤ n := by
    have : 0 ≤ 4 * K * S + 2 * (K : ℝ) ^ 2 * K' / η' + 16 / ε₀ + 8 := by positivity
    linarith
  have hnε₀ : 16 / ε₀ ≤ n := by
    have : 0 ≤ 4 * K * S + 2 * (K : ℝ) ^ 2 * K' / η' + 4 * (K : ℝ) ^ 2 / ε₁ + 8 := by positivity
    linarith
  have hn8 : (8 : ℝ) ≤ n := by
    have : 0 ≤ 4 * K * S + 2 * (K : ℝ) ^ 2 * K' / η' + 4 * (K : ℝ) ^ 2 / ε₁ + 16 / ε₀ := by
      positivity
    linarith
  have hε₀n : 16 ≤ ε₀ * n := by
    rw [div_le_iff₀ hε₀0] at hnε₀; linarith
  -- the framework
  obtain ⟨A, A₀, B, B₀, hF, hsplitA, hsplitB⟩ := hNfw G (le_max_left _ _ |>.trans hn)
    (fun v => by have := hδ v; omega) hclose
  set m := #A / K with hm
  have hAm : #A = K * m := (Nat.mul_div_cancel' hF.dvd).symm
  -- the partition
  obtain ⟨Acl, Bcl, hAcl, hBcl, hKM, hSch, hExc, -, -⟩ := hNsc G A A₀ B B₀ m 0 ε₁ ε₂
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) (by linarith) hε₁0 hε₀ε₁ hsch
    (by rw [hε₂]; linarith) (fun v => by
      have := hδ v
      have h : (n : ℝ) ≤ 2 * G.degree v := by exact_mod_cast this
      linarith) hF hAm
  -- sizes: `n = 2 K m + |A₀ ∪ B₀|`
  have hcount : n = 2 * (K * m) + #(A₀ ∪ B₀) := by
    have hu : (univ : Finset V) = A ∪ B ∪ (A₀ ∪ B₀) := by
      ext v
      simp only [mem_univ, mem_union, true_iff]
      rcases hF.cover v with h | h | h | h <;> tauto
    have hd1 : Disjoint A B := hF.disjoint_A_B
    have hd2 : Disjoint (A ∪ B) (A₀ ∪ B₀) := by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩, ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩⟩
    rw [hn_def, ← card_univ, hu, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      ← hF.card_eq, hAm]
    ring
  set v0 := #(A₀ ∪ B₀) with hv0
  have hv0n : (v0 : ℝ) ≤ ε₀ * n := by
    have h1 := hF.card_exceptional
    have h2 : v0 ≤ #A₀ + #B₀ := card_union_le _ _
    have h3 : (v0 : ℝ) ≤ ((#A₀ + #B₀ : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hcountR : (n : ℝ) = 2 * K * m + v0 := by
    rw [hcount]; push_cast; ring
  have hmR0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn4Km : (n : ℝ) ≤ 4 * K * m := by
    have : ε₀ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right (by linarith) hnR0
    linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hmS : ∀ X : ℝ, X ≤ S → X ≤ m := by
    intro X hX
    have h1 : 4 * K * X ≤ 4 * K * S := mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : 4 * K * X ≤ 4 * K * m := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  -- numeric consequences for `m`
  have hmN : (N54 : ℝ) ≤ m := hmS _ (by
    have : 0 ≤ 256 / p ^ 2 + 2 * (K' + 2) / c₀ + 64 * (K' + 2) / η' + 64 + 512 / η' := by
      positivity
    linarith)
  have hmp : 256 / p ^ 2 ≤ m := hmS _ (by
    have : 0 ≤ (N54 : ℝ) + 2 * (K' + 2) / c₀ + 64 * (K' + 2) / η' + 64 + 512 / η' := by
      positivity
    linarith)
  have hmc : 2 * (K' + 2) / c₀ ≤ m := hmS _ (by
    have : 0 ≤ (N54 : ℝ) + 256 / p ^ 2 + 64 * (K' + 2) / η' + 64 + 512 / η' := by positivity
    linarith)
  have hmη : 64 * (K' + 2) / η' ≤ m := hmS _ (by
    have : 0 ≤ (N54 : ℝ) + 256 / p ^ 2 + 2 * (K' + 2) / c₀ + 64 + 512 / η' := by positivity
    linarith)
  have hm64 : (64 : ℝ) ≤ m := hmS _ (by
    have : 0 ≤ (N54 : ℝ) + 256 / p ^ 2 + 2 * (K' + 2) / c₀ + 64 * (K' + 2) / η' + 512 / η' := by
      positivity
    linarith)
  have hm512 : 512 / η' ≤ m := hmS _ (by
    have : 0 ≤ (N54 : ℝ) + 256 / p ^ 2 + 2 * (K' + 2) / c₀ + 64 * (K' + 2) / η' + 64 := by
      positivity
    linarith)
  have hmpos : (0 : ℝ) < m := by linarith
  have hmc' : (K' + 2 : ℝ) ≤ c₀ / 2 * m := by
    have h := (div_le_iff₀ hc₀0).mp hmc
    linarith [h, show (m : ℝ) * c₀ = 2 * (c₀ / 2 * m) by ring]
  have hmη' : (K' + 2 : ℝ) ≤ η' / 64 * m := by
    have h := (div_le_iff₀ hη'0).mp hmη
    linarith [h, show (m : ℝ) * η' = 64 * (η' / 64 * m) by ring]
  have hm512' : 2 ≤ η' / 256 * m := by
    have h := (div_le_iff₀ hη'0).mp hm512
    linarith [h, show (m : ℝ) * η' = 256 * (η' / 256 * m) by ring]
  -- Lemma 2.5.3
  have hφ16 : φ ≤ 1 / 16 := by rw [hφ]; linarith
  have hq0 : 0 ≤ (1 / 4 - φ) * (n : ℝ) / ((K : ℝ) ^ 2 * K') := by
    have : 0 ≤ 1 / 4 - φ := by linarith
    positivity
  set M₀ := ⌊(1 / 4 - φ) * (n : ℝ) / ((K : ℝ) ^ 2 * K')⌋₊ with hM₀
  have hM₀le : (M₀ : ℝ) * ((K : ℝ) ^ 2 * K') ≤ (1 / 4 - φ) * n := by
    have h := Nat.floor_le hq0
    rw [← hM₀, le_div_iff₀ (by positivity)] at h
    exact h
  have hM₀gt : (1 / 4 - φ) * n - (K : ℝ) ^ 2 * K' < (M₀ : ℝ) * ((K : ℝ) ^ 2 * K') := by
    have h := Nat.lt_floor_add_one ((1 / 4 - φ) * (n : ℝ) / ((K : ℝ) ^ 2 * K'))
    rw [← hM₀] at h
    have hpos : (0 : ℝ) < (K : ℝ) ^ 2 * K' := by positivity
    have h2 : (1 / 4 - φ) * (n : ℝ) / ((K : ℝ) ^ 2 * K') * ((K : ℝ) ^ 2 * K') =
        (1 / 4 - φ) * n := div_mul_cancel₀ _ hpos.ne'
    have h3 := mul_lt_mul_of_pos_right h hpos
    rw [h2, add_mul, one_mul] at h3
    linarith
  set N₀ := K' * M₀ with hN₀def
  have hN₀ : (N₀ : ℝ) ≤ (1 / 4 - φ) * n / (K : ℝ) ^ 2 := by
    rw [le_div_iff₀ hK2pos, hN₀def]
    push_cast
    calc (K' : ℝ) * M₀ * (K : ℝ) ^ 2 = M₀ * ((K : ℝ) ^ 2 * K') := by ring
      _ ≤ _ := hM₀le
  have hA' : ∀ v ∈ A₀ ∪ A, G.degree v ≤ 2 * neighboursIn G (A₀ ∪ A) v := by
    intro v hv
    have h := degree_eq_add G (A₀ ∪ A) v
    rw [compl_A'_eq G hF] at h
    have := hsplitA v hv
    omega
  have hcB : (B₀ ∪ B)ᶜ = A₀ ∪ A := by rw [← compl_A'_eq G hF, compl_compl]
  have hB' : ∀ v ∈ B₀ ∪ B, G.degree v ≤ 2 * neighboursIn G (B₀ ∪ B) v := by
    intro v hv
    have h := degree_eq_add G (B₀ ∪ B) v
    rw [hcB] at h
    have := hsplitB v hv
    omega
  have hεn : 4 * (K : ℝ) ^ 2 ≤ ε₁ * n := by
    rw [div_le_iff₀ hε₁0] at hnε₁; linarith
  have hsqrt : ε₀ ≤ √ε₀ := by
    have h1 : ε₀ ^ 2 ≤ ε₀ := by
      have := mul_le_mul_of_nonneg_left (show ε₀ ≤ 1 by linarith) hε₀0.le
      rw [sq]; linarith
    calc ε₀ = √(ε₀ ^ 2) := (Real.sqrt_sq hε₀0.le).symm
      _ ≤ √ε₀ := Real.sqrt_le_sqrt h1
  have hsq : (2 : ℝ) ≤ √ε₀ * n := by
    have := mul_le_mul_of_nonneg_right hsqrt hnR0
    linarith
  have hε₁n : 6 * ε₀ * n + 12 ≤ ε₁' * n := by
    have := mul_le_mul_of_nonneg_right hε₁'7 hnR0
    linarith
  obtain ⟨J, hJ1, hJ2, hJ3⟩ := exists_localized_hes (N₀ := N₀) G hK0 hF hδ hA' hB' hAcl hBcl
    hExc hεn h253ε₀ h253ε₁ hε₁n hsq h253φ h253small hn8 (by rw [hφ]; linarith) hN₀
  -- Lemma 2.5.4: index set, `L`, `P`, `r`
  set Ix := Fin K × Fin K × Fin K' × Fin M₀ with hIx
  set Nq := Fintype.card Ix with hNq
  have hNqv : Nq = K * (K * (K' * M₀)) := by
    show Fintype.card (Fin K × Fin K × Fin K' × Fin M₀) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
  set e : Fin Nq ≃ Ix := (Fintype.equivFin Ix).symm with he
  set J' : Fin Nq → ExcSys V := fun s =>
    J (e s).1 (e s).2.1 (finProdFinEquiv ((e s).2.2.1, (e s).2.2.2)) with hJ'
  set L := v0 + 1 with hL
  set P := K * M₀ with hP
  set d := m / L with hd
  set r := P / d + 1 with hr
  have hLpos : 0 < L := by omega
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hK'0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
  have hKε1000 : 4 * (K : ℝ) * ε₀ ≤ 1 / 1000 := by linarith
  have hLR : (L : ℝ) ≤ 4 * K * ε₀ * m + 1 := by
    have h1 := mul_le_mul_of_nonneg_left hn4Km hε₀0.le
    have h2 : ε₀ * (4 * K * m) = 4 * K * ε₀ * m := by ring
    rw [hL]; push_cast; linarith
  have hKεm : 4 * (K : ℝ) * ε₀ * m ≤ 1 / 1000 * m := mul_le_mul_of_nonneg_right hKε1000 hmR0
  have hL32 : (L : ℝ) ≤ m / 32 := by linarith
  have hdL : (m : ℝ) / 2 ≤ d * L := by
    have h := Nat.lt_div_mul_add (a := m) hLpos
    have h' : (m : ℝ) < d * L + L := by exact_mod_cast h
    linarith
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hdL; simp at hdL; linarith
    · exact h
  have hK'P : (K' : ℝ) * P ≤ m := by
    have h1 : (K' : ℝ) * P * K = M₀ * ((K : ℝ) ^ 2 * K') := by rw [hP]; push_cast; ring
    have h2 : (1 / 4 - φ) * (n : ℝ) ≤ m * K := by
      have : 0 ≤ φ * n := by rw [hφ]; positivity
      have h3 : (1 / 4 - φ) * (n : ℝ) = n / 4 - φ * n := by ring
      linarith
    have h3 : (K' : ℝ) * P * K ≤ m * K := by rw [h1]; linarith
    exact le_of_mul_le_mul_right h3 hKpos
  have hPr : P ≤ r * (m / L) := by
    have h := Nat.lt_div_mul_add (a := P) hdpos
    rw [hr, ← hd, add_mul, one_mul]
    exact h.le
  have hK'r : (K' : ℝ) * r ≤ 2 * L + K' := by
    set q : ℝ := ((P / d : ℕ) : ℝ) with hq
    have hq0 : 0 ≤ q := Nat.cast_nonneg _
    have h1 : q * d ≤ P := by rw [hq]; exact_mod_cast Nat.div_mul_le_self P d
    have hc : (K' : ℝ) * q * (m / 2) ≤ m * L := by
      calc (K' : ℝ) * q * (m / 2) ≤ K' * q * (d * L) :=
            mul_le_mul_of_nonneg_left hdL (mul_nonneg hK'0 hq0)
        _ = K' * (q * d) * L := by ring
        _ ≤ K' * P * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hK'0) hL0
        _ ≤ m * L := mul_le_mul_of_nonneg_right hK'P hL0
    have hc' : (K' * q) * m ≤ (2 * L) * m := by
      have e1 : (K' : ℝ) * q * (m / 2) = (K' * q) * m / 2 := by ring
      have e2 : (m : ℝ) * L = (2 * L) * m / 2 := by ring
      linarith
    have hc'' := le_of_mul_le_mul_right hc' hmpos
    have hrq : (r : ℝ) = q + 1 := by rw [hr, hq]; push_cast; ring
    rw [hrq, mul_add, mul_one]
    linarith
  -- the numerical conditions of Lemma 2.5.4
  have hKε14 : 14 * ((K : ℝ) * ε₀) ≤ c₀ / 2 := by linarith
  have hK'rm : (K' : ℝ) * r ≤ 8 * (K * ε₀ * m) + c₀ / 2 * m := by
    have e : 4 * (K : ℝ) * ε₀ * m = 4 * (K * ε₀ * m) := by ring
    linarith
  have hθr : ε₂ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 := by
    rw [← hc₀]
    have h1 : ((K' * r : ℕ) : ℝ) / m ≤ 8 * (K * ε₀) + c₀ / 2 := by
      rw [div_le_iff₀ hmpos]
      push_cast
      have e : (8 * ((K : ℝ) * ε₀) + c₀ / 2) * m = 8 * (K * ε₀ * m) + c₀ / 2 * m := by ring
      rw [e]; exact hK'rm
    rw [hε₂]
    linarith
  have hPε : (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 := by
    have e : (1 / 10240 : ℝ) ^ 2 * p * m / 4 = c₀ * p * m := by rw [hc₀]; ring
    rw [e]
    have h1 : 1 ≤ c₀ * p * K' := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < c₀ * p)).mp hK'p
      calc (1 : ℝ) ≤ K' * (c₀ * p) := h
        _ = c₀ * p * K' := by ring
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    calc (P : ℝ) = 1 * P := by ring
      _ ≤ c₀ * p * K' * P := mul_le_mul_of_nonneg_right h1 hP0
      _ = c₀ * p * (K' * P) := by ring
      _ ≤ c₀ * p * m := mul_le_mul_of_nonneg_left hK'P (by positivity)
  have hLm16 : ((2 * L : ℕ) : ℝ) ≤ m / 16 := by push_cast; linarith
  have hηK : 256 ≤ η' * K' := by
    have h := (div_le_iff₀ hη'0).mp hK'η
    calc (256 : ℝ) ≤ K' * η' := h
      _ = η' * K' := by ring
  have hρc : ε₂ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 := by
    have hK'pos : (0 : ℝ) < K' := by linarith
    have h1 : 2 * (P : ℝ) / m ≤ 2 / K' := by
      rw [div_le_div_iff₀ hmpos hK'pos]
      calc 2 * (P : ℝ) * K' = 2 * (K' * P) := by ring
        _ ≤ 2 * m := by linarith
    have h2 : 2 / (K' : ℝ) ≤ η' / 128 := by
      rw [div_le_iff₀ hK'pos]
      calc (2 : ℝ) = 256 / 128 := by norm_num
        _ ≤ η' * K' / 128 := by linarith
        _ = η' / 128 * K' := by ring
    have h3 : 2 / (m : ℝ) ≤ η' / 256 := by
      rw [div_le_iff₀ hmpos]; linarith
    have e : (2 * (P : ℝ) + 2) / m = 2 * P / m + 2 / m := by ring
    rw [e, hε₂, hp, hρ]
    linarith
  -- counting the systems
  have hcardA : ∀ j i, #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j ∧ (e s).1 = i) ≤ P := by
    intro j i
    calc #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j ∧ (e s).1 = i)
        ≤ #(univ : Finset (Fin K × Fin M₀)) := by
          refine card_le_card_of_injOn (fun s => ((e s).2.1, (e s).2.2.2))
            (fun s _ => mem_coe.mpr (mem_univ _)) (fun s hs t ht h => ?_)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          simp only [Prod.mk.injEq] at h
          apply e.injective
          exact Prod.ext (hs.2.trans ht.2.symm) (Prod.ext h.1 (Prod.ext (hs.1.trans ht.1.symm) h.2))
      _ = P := by simp [hP]
  have hcardB : ∀ j i, #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j ∧ (e s).2.1 = i) ≤ P := by
    intro j i
    calc #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j ∧ (e s).2.1 = i)
        ≤ #(univ : Finset (Fin K × Fin M₀)) := by
          refine card_le_card_of_injOn (fun s => ((e s).1, (e s).2.2.2))
            (fun s _ => mem_coe.mpr (mem_univ _)) (fun s hs t ht h => ?_)
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
          simp only [Prod.mk.injEq] at h
          apply e.injective
          exact Prod.ext h.1 (Prod.ext (hs.2.trans ht.2.symm) (Prod.ext (hs.1.trans ht.1.symm) h.2))
      _ = P := by simp [hP]
  have hgrp : ∀ j, (#(univ.filter fun s : Fin Nq => (e s).2.2.1 = j) : ℝ) ≤
      (1 - ((K' * r : ℕ) : ℝ) / m - ρ) * m := by
    intro j
    have hc : #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j) ≤ K * (K * M₀) := by
      calc #(univ.filter fun s : Fin Nq => (e s).2.2.1 = j)
          ≤ #(univ : Finset (Fin K × Fin K × Fin M₀)) := by
            refine card_le_card_of_injOn (fun s => ((e s).1, (e s).2.1, (e s).2.2.2))
              (fun s _ => mem_coe.mpr (mem_univ _)) (fun s hs t ht h => ?_)
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
            simp only [Prod.mk.injEq] at h
            apply e.injective
            exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext (hs.trans ht.symm) h.2.2))
        _ = K * (K * M₀) := by simp
    have hcR : (#(univ.filter fun s : Fin Nq => (e s).2.2.1 = j) : ℝ) ≤ K * (K * M₀) := by
      exact_mod_cast hc
    -- `K' (K² M₀) ≤ (1/4 - φ) n ≤ K' m (1 - 9η'/32)`
    have hv0' : (v0 : ℝ) ≤ 4 * K * ε₀ * m := by
      have h1 := mul_le_mul_of_nonneg_left hn4Km hε₀0.le
      have h2 : ε₀ * (4 * K * m) = 4 * K * ε₀ * m := by ring
      linarith
    have hA1 : (1 / 4 - φ) * (n : ℝ) ≤ (1 / 4 - φ) * (2 * K * m + 4 * K * ε₀ * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hA2 : (1 / 4 - φ) * (2 * K * m + 4 * K * ε₀ * m) =
        (1 - 2 * η') * (K' * m) + (1 / 2 - η') * m + (1 - 2 * η') * (K * ε₀ * m) := by
      rw [hφ, hKK']; ring
    have hKεm0 : 0 ≤ (K : ℝ) * ε₀ * m := by positivity
    have hA3 : (1 - 2 * η') * ((K : ℝ) * ε₀ * m) ≤ K * ε₀ * m := by
      have := mul_le_mul_of_nonneg_right (show 1 - 2 * η' ≤ 1 by linarith) hKεm0
      linarith
    have hA4 : 256 * (m : ℝ) ≤ η' * K' * m := mul_le_mul_of_nonneg_right hηK hmR0
    have hA5 : (K' : ℝ) * (K * (K * M₀)) ≤ (1 / 4 - φ) * n := by
      calc (K' : ℝ) * (K * (K * M₀)) = M₀ * ((K : ℝ) ^ 2 * K') := by ring
        _ ≤ _ := hM₀le
    have hA6 : (K' : ℝ) * ((K' * r : ℕ) : ℝ) ≤ K' * (η' / 32 * m) := by
      refine mul_le_mul_of_nonneg_left ?_ hK'0
      push_cast
      have h8 : 8 * ((K : ℝ) * ε₀ * m) ≤ η' / 64 * m := by
        have : 8 * ((K : ℝ) * ε₀) ≤ η' / 64 := by linarith
        have := mul_le_mul_of_nonneg_right this hmR0
        linarith
      have e : 4 * (K : ℝ) * ε₀ * m = 4 * (K * ε₀ * m) := by ring
      linarith
    have hrhs : (1 - ((K' * r : ℕ) : ℝ) / m - ρ) * m = m - ((K' * r : ℕ) : ℝ) - ρ * m := by
      rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hmpos.ne']
    rw [hrhs]
    -- multiply the target by `K'`
    have hK'pos : (0 : ℝ) < K' := by linarith
    have key : (K' : ℝ) * (K * (K * M₀)) ≤ K' * (m - ((K' * r : ℕ) : ℝ) - ρ * m) := by
      have e1 : (K' : ℝ) * (m - ((K' * r : ℕ) : ℝ) - ρ * m) =
          K' * m - K' * ((K' * r : ℕ) : ℝ) - η' / 4 * (K' * m) := by rw [hρ]; ring
      rw [e1]
      have e2 : (1 - 2 * η') * ((K' : ℝ) * m) = K' * m - 2 * (η' * K' * m) / 1 := by ring
      have e3 : K' * (η' / 32 * (m : ℝ)) = (η' * K' * m) / 32 := by ring
      have e4 : η' / 4 * ((K' : ℝ) * m) = (η' * K' * m) / 4 := by ring
      have h1 : (1 / 2 - η') * (m : ℝ) ≤ m / 2 := by
        have := mul_nonneg hη'0.le hmR0
        linarith
      have h2 : (K : ℝ) * ε₀ * m ≤ m / 4000 := by
        have := mul_le_mul_of_nonneg_right hKε1000 hmR0
        linarith
      linarith
    exact hcR.trans (le_of_mul_le_mul_left key hK'pos)
  -- the exceptional systems
  have hJ1' : ∀ s, IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J' s) ∧
      (J' s).IsLocalized A₀ B₀ (Acl (e s).1) (Bcl (e s).2.1) ∧ (J' s).ℓ = 1 := by
    intro s
    obtain ⟨h1, h2, h3⟩ := hJ1 (e s).1 (e s).2.1 (finProdFinEquiv ((e s).2.2.1, (e s).2.2.2))
    rw [hAcl, hBcl]
    exact ⟨h1.toIsExcCover, h2, h3⟩
  have hJdisj' : ∀ s t, ∀ x ∈ (J' s).edges, x ∈ (J' t).edges → s = t := by
    intro s t x hx hx'
    obtain ⟨h1, h2, h3⟩ := hJ3 _ _ _ _ _ _ x hx hx'
    have h3' := finProdFinEquiv.injective h3
    simp only [Prod.mk.injEq] at h3'
    exact e.injective (Prod.ext h1 (Prod.ext h2 (Prod.ext h3'.1 h3'.2)))
  have hLs : ∀ s, (J' s).ℓ + (J' s).na ≤ L ∧ (J' s).ℓ + (J' s).nb ≤ L := by
    intro s
    have hc := (hJ1' s).1
    have h1 := ExcSys.na_le hc
    have h2 := ExcSys.nb_le hc
    have h3 := (hJ1' s).2.2
    omega
  have hdegA : ∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - ε₂) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ) := by
    intro a b _ v hv
    have h1 := hSch.degA b v (mem_biUnion.mpr ⟨a, mem_univ _, hv⟩)
    have h2 := neighboursIn_le_of_le G (H := sideGraph G A B) (fun _ _ h => h.1) (Acl b) v
    rw [neighboursIn_eq_card_filter G] at h2
    have h3 : (neighboursIn (sideGraph G A B) (Acl b) v : ℝ) ≤ #((Acl b).filter (G.Adj v ·)) := by
      exact_mod_cast h2
    linarith
  have hdegB : ∀ a b, a ≠ b → ∀ v ∈ Bcl a, (1 - ε₂) * m ≤ (#((Bcl b).filter (G.Adj v ·)) : ℝ) := by
    intro a b _ v hv
    have h1 := hSch.degB b v (mem_biUnion.mpr ⟨a, mem_univ _, hv⟩)
    have h2 := neighboursIn_le_of_le G (H := sideGraph G A B) (fun _ _ h => h.1) (Bcl b) v
    rw [neighboursIn_eq_card_filter G] at h2
    have h3 : (neighboursIn (sideGraph G A B) (Bcl b) v : ℝ) ≤ #((Bcl b).filter (G.Adj v ·)) := by
      exact_mod_cast h2
    linarith
  obtain ⟨T, E, hT1, hT2, hT3, hT4⟩ := hN54 G m Nq P L r ε₀ ε₂ ρ A₀ B₀ Acl Bcl J'
    (fun s => (e s).1) (fun s => (e s).2.1) (fun s => (e s).2.2.1)
    (by exact_mod_cast hmN) hKM hdegA hdegB hJ1' (fun s q hq => hJ2 _ _ _ q hq) hJdisj' hLs
    hcardA hcardB hPr (by rw [hε₂]; positivity) hθr hPε hLm16 hρc (by rw [hρ]; linarith) hgrp hmp
  refine ⟨Nq, ?_, T, E, hT1, hT2, hT3, hT4⟩
  -- `K² K' M₀ ≥ (1/4 - η) n`
  have hNqR : (Nq : ℝ) = M₀ * ((K : ℝ) ^ 2 * K') := by rw [hNqv]; push_cast; ring
  rw [hNqR]
  have h1 : (K : ℝ) ^ 2 * K' ≤ η' / 2 * n := by
    have h := (div_le_iff₀ hη'0).mp hnK2K'
    linarith
  have h2 : (1 / 4 - η) * (n : ℝ) ≤ (1 / 4 - φ) * n - η' / 2 * n := by
    have : (η' : ℝ) * n ≤ η * n := mul_le_mul_of_nonneg_right hη'η hnR0
    rw [hφ]; linarith
  linarith

end CKLOT
