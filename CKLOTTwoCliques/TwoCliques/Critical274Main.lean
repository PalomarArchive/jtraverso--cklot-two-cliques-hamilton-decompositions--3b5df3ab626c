/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Critical274
public import CKLOTTwoCliques.TwoCliques.NonCritical273

/-!
# Lemma 2.7.4 in the form of the memoir

`lemma_2_7_4`: `G` is `D`-regular and critical, `D ≤ e_G(A', B')`, `Δ(G[A', B']) ≤ D/2`,
`G₀ ⊆ G` contains `G[A₀] + G[B₀]`, has at most `p` `A'B'`-edges and degree `p` on `V₀`
(`p = φn` of the memoir), `G* = G - G[A] - G[B] - G₀` (given by its adjacency `Gs`) is an
exceptional scheme with `e_{G*}(A', B')` even, and `w₁, w₂` are the two vertices of largest degree
in `G[A', B']`, with `d_{G*[A',B']}(w₁), d_{G*[A',B']}(w₂) ≤ (D - p)/2` ((2.7.1)).
Then `G*` decomposes into `K² L = (D - p)/2` edge-disjoint Hamilton exceptional
systems with `ℓ = 1` ((b1)), the first `L₁` of every `(i, i')` localized, and the first `t` of
every `(i, i')` with exactly one `A'B'`-edge at each `w ∈ {w₁, w₂}` with
`d_{G[A',B']}(w) ≥ 11D/40` ((b2)).

The conditions of Lemma 3.3.3 on the high-degree vertices (`CritCaseOne` / `CritCaseTwo`) are
derived from Lemma 3.1.1 (`IsCritical.lemma_3_1_1`): (i) `1 ≤ |W| ≤ 3`, (iii) `e(A', B') < n`,
`10 e(A', B') ≤ 17D + 50`, (iv) the bounds on `e(G - W)`; the case is chosen according to the
degree of `w₂` in `G*`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore Crit

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degrees in `F` of the vertices of `Q` add up to at most `#F + #Q²`. -/
theorem sum_edgeDeg_le_card_add (F : Finset (V × V)) (Q : Finset V) :
    ∑ v ∈ Q, edgeDeg F v ≤ #F + #Q * #Q := by
  have h1 : ∀ v, edgeDeg F v ≤ #(F.filter fun p => p.1 = v) + #(F.filter fun p => p.2 = v) := by
    intro v
    unfold edgeDeg
    rw [filter_or]
    exact card_union_le _ _
  have h2 : ∑ v ∈ Q, #(F.filter fun p => p.1 = v) = #(F.filter fun p => p.1 ∈ Q) := by
    rw [card_eq_sum_card_fiberwise (s := F.filter fun p => p.1 ∈ Q) (f := Prod.fst) (t := Q)
      (fun p hp => (mem_filter.mp (mem_coe.mp hp)).2)]
    refine sum_congr rfl fun v hv => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun p _ => ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
  have h3 : ∑ v ∈ Q, #(F.filter fun p => p.2 = v) = #(F.filter fun p => p.2 ∈ Q) := by
    rw [card_eq_sum_card_fiberwise (s := F.filter fun p => p.2 ∈ Q) (f := Prod.snd) (t := Q)
      (fun p hp => (mem_filter.mp (mem_coe.mp hp)).2)]
    refine sum_congr rfl fun v hv => ?_
    rw [filter_filter]
    congr 1
    refine filter_congr fun p _ => ⟨fun h => ⟨h ▸ hv, h⟩, fun h => h.2⟩
  have h4 : #(F.filter fun p => p.1 ∈ Q ∨ p.2 ∈ Q) + #(F.filter fun p => p.1 ∈ Q ∧ p.2 ∈ Q) =
      #(F.filter fun p => p.1 ∈ Q) + #(F.filter fun p => p.2 ∈ Q) := by
    rw [filter_or, filter_and]
    exact card_union_add_card_inter _ _
  have h5 : #(F.filter fun p => p.1 ∈ Q ∧ p.2 ∈ Q) ≤ #Q * #Q := by
    rw [← card_product]
    exact card_le_card fun p hp => mem_product.mpr (mem_filter.mp hp).2
  have h6 := card_filter_le F fun p => p.1 ∈ Q ∨ p.2 ∈ Q
  calc ∑ v ∈ Q, edgeDeg F v
      ≤ ∑ v ∈ Q, (#(F.filter fun p => p.1 = v) + #(F.filter fun p => p.2 = v)) :=
        sum_le_sum fun v _ => h1 v
    _ = #(F.filter fun p => p.1 ∈ Q) + #(F.filter fun p => p.2 ∈ Q) := by
        rw [sum_add_distrib, h2, h3]
    _ ≤ #F + #Q * #Q := by omega

/-- Crossing pairs avoiding `w₁, w₂` avoid `W` or meet `W \ {w₁, w₂}`. -/
theorem card_avoid_le (G : SimpleGraph V) [DecidableRel G.Adj] (S W : Finset V) (w₁ w₂ : V)
    {F : Finset (V × V)} (hF : F ⊆ pairs G S Sᶜ) :
    #(F.filter fun p => p.1 ≠ w₁ ∧ p.1 ≠ w₂ ∧ p.2 ≠ w₁ ∧ p.2 ≠ w₂) ≤
      #(pairs G (S \ W) (Sᶜ \ W)) + ∑ u ∈ W \ {w₁, w₂}, crossDeg G S u := by
  refine (card_le_card (t := pairs G (S \ W) (Sᶜ \ W) ∪
    (W \ {w₁, w₂}).biUnion fun u => (pairs G S Sᶜ).filter fun p => p.1 = u ∨ p.2 = u)
    fun p hp => ?_).trans ((card_union_le _ _).trans (add_le_add le_rfl card_biUnion_le))
  obtain ⟨hpF, a1, a2, a3, a4⟩ := mem_filter.mp hp
  have hpP := hF hpF
  have hp' := hpP
  simp only [pairs, mem_filter, mem_univ, true_and] at hp'
  by_cases h1 : p.1 ∈ W
  · refine mem_union_right _ (mem_biUnion.mpr ⟨p.1, ?_, mem_filter.mpr ⟨hpP, Or.inl rfl⟩⟩)
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨h1, by tauto⟩
  by_cases h2 : p.2 ∈ W
  · refine mem_union_right _ (mem_biUnion.mpr ⟨p.2, ?_, mem_filter.mpr ⟨hpP, Or.inr rfl⟩⟩)
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨h2, by tauto⟩
  refine mem_union_left _ ?_
  simp only [pairs, mem_filter, mem_univ, true_and, mem_sdiff]
  exact ⟨⟨hp'.1, h1⟩, ⟨hp'.2.1, h2⟩, hp'.2.2⟩

/-! ### Arithmetic of the numerical slack (`k = K²`, `hs` is `hslack` of `lemma_2_7_4`) -/

section Arith

variable {k p L c₀ t r V ζu D : ℕ}

theorem ar_cl (hk : 1 ≤ k)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L) :
    c₀ + t + r + V + 2 ≤ L := by
  refine Nat.le_of_mul_le_mul_left (c := k) ?_ hk
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le p, Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_cluster (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L) :
    40 * (c₀ + p) < 11 * D := by
  have := Nat.le_mul_of_pos_left c₀ hk
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * t),
    Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_th_c₀ (hk : 1 ≤ k) : c₀ < k * (2 * c₀ + 2 * (t + r) + 3 * V + 13) := by
  have := Nat.le_mul_of_pos_left c₀ hk
  nlinarith [Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_W₃ (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {x : ℕ} (h : k * L < x + k * (ζu + t + r + V + 2)) : 11 * D ≤ 40 * x := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_load (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {x d : ℕ} (hd : 11 * D ≤ 40 * d) (hdx : d ≤ x + p) :
    k * (2 * c₀ + 2 * (t + r) + 3 * V + 13) ≤ x := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_load₃ (hk : 1 ≤ k)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {x : ℕ} (h : k * L < x + k * (ζu + t + r + V + 2)) :
    k * (2 * c₀ + 2 * (t + r) + 3 * V + 12 + k * ζu) ≤ x := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_nonW (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {P a x₁ x₂ : ℕ} (h1 : P ≤ a + x₁ + x₂) (h2 : 4 * a ≤ 3 * D + 20) :
    P + k * (2 * (t + r + V) + 12) ≤ 2 * k * L + x₁ + x₂ := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_exc₃ (hk : 1 ≤ k)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {P x : ℕ} (h3 : 3 * x ≤ P + 2 * p + 9) (h : k * L < x + k * (ζu + t + r + V + 2)) :
    2 * (x + k * (ζu + 2 * V + t + r + 3)) ≤ P ∧ 2 * k * (L + V + 2) ≤ P := by
  constructor <;>
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_size (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {P : ℕ} (h : 10 * P ≤ 17 * D + 50) : P + 2 * k + 2 * k * (t + r + V + 1) ≤ 4 * k * L := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_notW (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {x d : ℕ} (hx : x < k * (2 * c₀ + 2 * (t + r) + 3 * V + 13)) (hdx : d ≤ x + p) :
    40 * d < 11 * D := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_gap₁ (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {y x d : ℕ} (hy : y < k * (2 * c₀ + 2 * (t + r) + 3 * V + 13) + p)
    (hd : 11 * D ≤ 40 * d) (hdx : d ≤ x + p) : y + k * (ζu + t + r + 3) ≤ x := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_par₁ (hk : 1 ≤ k) (hD : D = p + 2 * k * L)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {P a x₁ x₂ : ℕ} (h1 : P ≤ a + x₁ + x₂) (hx₂ : x₂ < k * (2 * c₀ + 2 * (t + r) + 3 * V + 13))
    (h2 : 4 * a ≤ 3 * D + 20) : P + k * (t + r + 4) ≤ 2 * k * L + x₁ := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

theorem ar_partner (hk : 1 ≤ k)
    (hs : 100 * (p + k * (2 * c₀ + 3 * (t + r) + 6 * V + 3 * ζu + k * ζu + 40)) ≤ k * L)
    {y P : ℕ} (hy : y < k * (2 * c₀ + 2 * (t + r) + 3 * V + 13) + p) (hP : 2 * k * L ≤ P) :
    2 * y ≤ P := by
  nlinarith [Nat.zero_le (k * ζu), Nat.zero_le (k * (k * ζu)), Nat.zero_le (k * c₀),
    Nat.zero_le (k * t), Nat.zero_le (k * r), Nat.zero_le (k * V)]

end Arith

set_option maxHeartbeats 4000000 in
/-- **Lemma 2.7.4** (critical case, `e(A', B') ≥ D`). See the module docstring and
`lemma_2_7_4_core` for the numerical conditions (the memoir's `1/n ≪ ε₀ ≪ ε ≪ λ, 1/K ≪ 1`,
`0 ≤ φ ≪ 1`; `hslack` asks `p` and all the error terms to be at most `K² L / 100`). All
`K² L` systems have `ℓ = 1`; the `K² L₁` systems `J i i' s` with `s < L₁` are
`(i, i')`-localized, the remaining `K² r` need not be; the `K² t` systems with `s < t` have exactly
one `A'B'`-edge at every `w ∈ {w₁, w₂}` with `40 d_{G[A',B']}(w) ≥ 11 D`. -/
theorem lemma_2_7_4 {G G₀ Gs : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    [DecidableRel Gs.Adj]
    {K m D p L L₁ r t δ₁ η ζ₀ ζu c₀ c₂ : ℕ} {ε₀ ε : ℝ} {A₀ B₀ : Finset V}
    {Acl Bcl : Fin K → Finset V}
    (hK : 0 < K) (hreg : ∀ v, G.degree v = D) (hn : 2642 ≤ Fintype.card V)
    (hDn : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hSA : D ≤ 2 * #(A₀ ∪ clusterUnion Acl)) (hSB : D ≤ 2 * #(B₀ ∪ clusterUnion Bcl))
    (hDle : D ≤ #(pairs G (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hΔ : ∀ v, 2 * crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ D)
    (hc : IsCritical G (A₀ ∪ clusterUnion Acl) D)
    (hG₀ : G₀ ≤ G) (hG₀A₀ : ∀ u ∈ A₀, ∀ v ∈ A₀, G.Adj u v → G₀.Adj u v)
    (hG₀B₀ : ∀ u ∈ B₀, ∀ v ∈ B₀, G.Adj u v → G₀.Adj u v)
    (hG₀cross : #(pairs G₀ (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)) ≤ p)
    (hG₀deg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hGs : ∀ u v, Gs.Adj u v ↔ G.Adj u v ∧ ¬ (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∧
      ¬ (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∧ ¬ G₀.Adj u v)
    (hS : IsExcScheme Gs K m ε₀ ε A₀ B₀ Acl Bcl)
    (hev : Even #(pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)))
    (hDL : D = p + 2 * K ^ 2 * L)
    (w₁ w₂ : V) (hw₁₂ : w₁ ≠ w₂)
    (hw₁max : ∀ v, crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ crossDeg G (A₀ ∪ clusterUnion Acl) w₁)
    (hw₂max : ∀ v, v ≠ w₁ →
      crossDeg G (A₀ ∪ clusterUnion Acl) v ≤ crossDeg G (A₀ ∪ clusterUnion Acl) w₂)
    (h271₁ : 2 * crossDeg Gs (A₀ ∪ clusterUnion Acl) w₁ ≤ D - p)
    (h271₂ : 2 * crossDeg Gs (A₀ ∪ clusterUnion Acl) w₂ ≤ D - p)
    (hεn : 4 * (K : ℝ) ^ 2 ≤ ε * Fintype.card V) (hε₀ : 8 * (K : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε₀0 : 0 ≤ ε₀) (hε₀64 : ε₀ ≤ 1 / 64) (hsq : (8 : ℝ) ≤ √ε₀ * Fintype.card V)
    (hc₀ : ε₀ * Fintype.card V ≤ c₀)
    (hζ₀ : 4 * ε * Fintype.card V ≤ K ^ 2 * ζ₀)
    (hδ₁ : 2 * (#(A₀ ∪ B₀) + ζ₀ + c₀) + ζ₀ + 4 ≤ δ₁)
    (hζu : #(A₀ ∪ B₀) + ζ₀ + δ₁ ≤ ζu) (hη : ζ₀ + K ^ 2 * ζu ≤ η)
    (hL : L = L₁ + r) (htr : t + r ≤ L) (hδr : δ₁ ≤ r)
    (hr : √ε₀ * Fintype.card V + η + δ₁ ≤ r)
    (hc₂ : 4 * #(A₀ ∪ B₀) + √ε₀ * Fintype.card V ≤ c₂)
    (hm : 2 * (#(A₀ ∪ B₀) + c₀) + (c₂ + 2 * #(A₀ ∪ B₀)) + K * K * (r + δ₁) <
      2 * (K * K * r))
    (hV₀tr : #(A₀ ∪ B₀) ≤ t + r) (h2tr : 2 ≤ t + r)
    (hslack : 100 * (p + K ^ 2 * (2 * c₀ + 3 * (t + r) + 6 * #(A₀ ∪ B₀) + 3 * ζu +
      K ^ 2 * ζu + 40)) ≤ K ^ 2 * L) :
    ∃ J : Fin K → Fin K → ℕ → ExcSys V,
      (∀ i i', ∀ s < L, IsHES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ ε₀
          (Fintype.card V) (J i i' s) ∧
        ∀ q ∈ (J i i' s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
      (∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
        ∀ e ∈ (J i i' s).edges, e ∉ (J j j' s').edges) ∧
      (∀ u v, Gs.Adj u v → ∃ i i', ∃ s < L, s(u, v) ∈ (J i i' s).edges) ∧
      (∀ i i', ∀ s < L₁, (J i i' s).IsLocalized A₀ B₀ (Acl i) (Bcl i')) ∧
      (∀ i i', ∀ s < t, (J i i' s).ℓ = 1) ∧
      -- (b2)
      (∀ i i', ∀ s < t, ∀ w, (w = w₁ ∨ w = w₂) →
        11 * D ≤ 40 * crossDeg G (A₀ ∪ clusterUnion Acl) w →
        edgeDeg ((pairs Gs (A₀ ∪ clusterUnion Acl) (B₀ ∪ clusterUnion Bcl)).filter
          fun q => s(q.1, q.2) ∈ (J i i' s).edges) w = 1) ∧
      -- `ℓ = 1` for all systems
      (∀ i i', ∀ s < L, (J i i' s).ℓ = 1) ∧
      -- (b1): `e_J(A', B') = 2`
      (∀ i i', ∀ s < t,
        ∃ p q : V × V, p ≠ q ∧ p.1 ∈ A₀ ∪ clusterUnion Acl ∧ p.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          q.1 ∈ A₀ ∪ clusterUnion Acl ∧ q.2 ∈ B₀ ∪ clusterUnion Bcl ∧
          s(p.1, p.2) ∈ (J i i' s).edges ∧ s(q.1, q.2) ∈ (J i i' s).edges ∧
          ∀ a ∈ A₀ ∪ clusterUnion Acl, ∀ b ∈ B₀ ∪ clusterUnion Bcl,
            s(a, b) ∈ (J i i' s).edges → (a, b) = p ∨ (a, b) = q) := by
  classical
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  set V₀ := A₀ ∪ B₀ with hV₀def
  set P := pairs Gs (A₀ ∪ A) (B₀ ∪ B) with hPdef
  have hPart := hS.partition
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := partition_disjoint hPart
  have hcomp : (A₀ ∪ A)ᶜ = B₀ ∪ B := compl_side_eq hPart
  have hAA₀ : Disjoint A A₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_A_exc j) hj (mem_union_left _ h')
  have hBB₀ : Disjoint B B₀ := disjoint_left.mpr fun v h h' => by
    obtain ⟨j, hj⟩ := mem_clusterUnion.mp h
    exact disjoint_left.mp (hPart.disj_B_exc j) hj (mem_union_right _ h')
  have hA₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ A₀ ∧ v ∈ A₀) := fun u v h ⟨hu, hv⟩ =>
    ((hGs u v).mp h).2.2.2 (hG₀A₀ u hu v hv ((hGs u v).mp h).1)
  have hB₀ : ∀ u v, Gs.Adj u v → ¬ (u ∈ B₀ ∧ v ∈ B₀) := fun u v h ⟨hu, hv⟩ =>
    ((hGs u v).mp h).2.2.2 (hG₀B₀ u hu v hv ((hGs u v).mp h).1)
  have hGsG : ∀ u v, Gs.Adj u v → G.Adj u v := fun u v h => ((hGs u v).mp h).1
  have hcov : ∀ x, x ∈ V₀ ∨ x ∈ A ∪ B := by
    intro x
    rcases hPart.cover x with h | h | ⟨j, h | h⟩
    · exact Or.inl (mem_union_left _ h)
    · exact Or.inl (mem_union_right _ h)
    · exact Or.inr (mem_union_left _ (mem_clusterUnion.mpr ⟨j, h⟩))
    · exact Or.inr (mem_union_right _ (mem_clusterUnion.mpr ⟨j, h⟩))
  -- cross pairs of `G` and of `G*`
  have hGsplit : pairs G (A₀ ∪ A) (B₀ ∪ B) ⊆ P ∪ pairs G₀ (A₀ ∪ A) (B₀ ∪ B) := by
    intro q hq
    simp only [hPdef, pairs, mem_union, mem_filter, mem_univ, true_and] at hq ⊢
    by_cases h0 : G₀.Adj q.1 q.2
    · exact Or.inr ⟨hq.1, hq.2.1, h0⟩
    · refine Or.inl ⟨hq.1, hq.2.1, (hGs _ _).mpr ⟨hq.2.2, fun h => ?_, fun h => ?_, h0⟩⟩
      · exact disjoint_left.mp hST (mem_union_right _ h.2) (mem_union.mpr hq.2.1)
      · exact disjoint_left.mp hST (mem_union.mpr hq.1) (mem_union_right _ h.1)
  have hPG : P ⊆ pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ := by
    intro q hq
    rw [hcomp]
    simp only [hPdef, pairs, mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, hq.2.1, hGsG _ _ hq.2.2⟩
  have hdP : ∀ v, edgeDeg P v ≤ crossDeg G (A₀ ∪ A) v := fun v => edgeDeg_mono hPG v
  have hdG : ∀ v, crossDeg G (A₀ ∪ A) v ≤ edgeDeg P v + p := by
    intro v
    show edgeDeg (pairs G (A₀ ∪ A) (A₀ ∪ A)ᶜ) v ≤ _
    rw [hcomp]
    refine (edgeDeg_mono hGsplit v).trans ((edgeDeg_union_le _ _ v).trans ?_)
    exact add_le_add le_rfl ((edgeDeg_le_card _ v).trans hG₀cross)
  have hP2' : 2 * K ^ 2 * L ≤ #P := by
    have := (card_le_card hGsplit).trans (card_union_le _ _)
    omega
  -- degrees of the exceptional vertices in `G*`
  have hGsdeg : ∀ w ∈ A₀ ∪ B₀, Gs.degree w = 2 * K ^ 2 * L := by
    intro w hw
    have hwn : w ∉ A ∧ w ∉ B := by
      rcases mem_union.mp hw with h | h
      · exact ⟨fun h' => disjoint_left.mp hAA₀ h' h,
          fun h' => disjoint_left.mp hST (mem_union_left _ h) (mem_union_right _ h')⟩
      · exact ⟨fun h' => disjoint_left.mp hST (mem_union_right _ h') (mem_union_left _ h),
          fun h' => disjoint_left.mp hBB₀ h' h⟩
    have hsplit : G.neighborFinset w = Gs.neighborFinset w ∪ G₀.neighborFinset w := by
      ext x
      simp only [SimpleGraph.mem_neighborFinset, mem_union, hGs]
      constructor
      · intro h
        by_cases h0 : G₀.Adj w x
        · exact Or.inr h0
        · exact Or.inl ⟨h, fun h' => hwn.1 h'.1, fun h' => hwn.2 h'.1, h0⟩
      · rintro (h | h)
        · exact h.1
        · exact hG₀ h
    have hdisj : Disjoint (Gs.neighborFinset w) (G₀.neighborFinset w) :=
      disjoint_left.mpr fun x h1 h2 => by
        rw [SimpleGraph.mem_neighborFinset, hGs] at h1
        exact h1.2.2.2 ((SimpleGraph.mem_neighborFinset _ _ _).mp h2)
    have := congrArg card hsplit
    rw [card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hreg, hG₀deg w hw] at this
    omega
  have hGA : ∀ w ∈ A₀, neighboursIn Gs A w + edgeDeg (pairs Gs (A₀ ∪ A) (B₀ ∪ B)) w =
      2 * K ^ 2 * L := by
    intro w hw
    have h1 := degree_eq_add Gs (A₀ ∪ A) w
    rw [hcomp, neighboursIn_union_of_disjoint _ hAA₀.symm, hGsdeg w (mem_union_left _ hw)] at h1
    have h0 : neighboursIn Gs A₀ w = 0 := by
      unfold neighboursIn
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxA =>
        hA₀ w x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hw, hxA⟩)
    rw [edgeDeg_pairs_left _ hST (mem_union_left _ hw)]
    omega
  have hGB : ∀ w ∈ B₀, neighboursIn Gs B w + edgeDeg (pairs Gs (A₀ ∪ A) (B₀ ∪ B)) w =
      2 * K ^ 2 * L := by
    intro w hw
    have h1 := degree_eq_add Gs (A₀ ∪ A) w
    rw [hcomp, neighboursIn_union_of_disjoint _ hBB₀.symm, hGsdeg w (mem_union_right _ hw),
      neighboursIn_union_of_disjoint _ hAA₀.symm] at h1
    have h0 : neighboursIn Gs B₀ w = 0 := by
      unfold neighboursIn
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x hx hxB =>
        hB₀ w x ((SimpleGraph.mem_neighborFinset _ _ _).mp hx) ⟨hw, hxB⟩)
    rw [edgeDeg_pairs_right _ hST (mem_union_left _ hw), neighboursIn_union_of_disjoint _
      hAA₀.symm]
    omega
  -- cluster degrees in `P`
  have hPclu : ∀ x ∈ A ∪ B, edgeDeg P x ≤ c₀ := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rw [edgeDeg_pairs_left _ hST (mem_union_right _ h)]
      have := hS.fewA x h
      have h2 : ((neighboursIn Gs (B₀ ∪ B) x : ℕ) : ℝ) < c₀ := by linarith
      exact_mod_cast h2.le
    · rw [edgeDeg_pairs_right _ hST (mem_union_right _ h)]
      have := hS.fewB x h
      have h2 : ((neighboursIn Gs (A₀ ∪ A) x : ℕ) : ℝ) < c₀ := by linarith
      exact_mod_cast h2.le
  -- Lemma 3.1.1
  have hSc : D ≤ 2 * #(A₀ ∪ A)ᶜ := by rw [hcomp]; exact hSB
  obtain ⟨⟨hW1, hW3⟩, -, ⟨hiii, hPn⟩, ⟨hiv1, hiv2, hiv3⟩, -⟩ :=
    hc.lemma_3_1_1 hreg hDn hSA hSc hΔ hn
    (highSet G (A₀ ∪ A) D) (fun w => by simp [highSet])
  set W := highSet G (A₀ ∪ A) D with hWdef
  have hmemW : ∀ w, w ∈ W ↔ 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) w := fun w => by
    simp [hWdef, highSet]
  have hPn' : #P ≤ Fintype.card V := (card_le_card hPG).trans hPn.le
  have hPG10 : 10 * #P ≤ 17 * D + 50 := by have := card_le_card hPG; omega
  have hK1 : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ hK
  have hK2 : 0 < K ^ 2 := hK1
  have e2KL : 2 * K ^ 2 * L = 2 * (K ^ 2 * L) := by ring
  -- the order of the degrees
  have hle₁ := hw₁max
  have hwv : ∀ v, v ≠ w₁ → v ≠ w₂ → crossDeg G (A₀ ∪ A) v ≤ crossDeg G (A₀ ∪ A) w₂ :=
    fun v h1 _ => hw₂max v h1
  have hcGs : ∀ v, crossDeg Gs (A₀ ∪ A) v = edgeDeg P v := fun v => by
    unfold crossDeg; rw [hcomp]
  have ht₁ : edgeDeg P w₁ ≤ K ^ 2 * L := by
    have := h271₁; rw [hcGs] at this; omega
  have ht₂ : edgeDeg P w₂ ≤ K ^ 2 * L := by
    have := h271₂; rw [hcGs] at this; omega
  have hw₁W : w₁ ∈ W := by
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #W)
    exact (hmemW w₁).mpr (((hmemW u).mp hu).trans (Nat.mul_le_mul_left 40 (hle₁ u)))
  have hw₂W : ∀ u ∈ W, u ≠ w₁ → w₂ ∈ W := fun u hu hne =>
    (hmemW w₂).mpr (((hmemW u).mp hu).trans (Nat.mul_le_mul_left 40 (hw₂max u hne)))
  have hD1 : 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) w₁ := (hmemW w₁).mp hw₁W
  have hw₁V₀ : w₁ ∈ V₀ := by
    rcases hcov w₁ with h | h
    · exact h
    · have := hPclu w₁ h
      have := hdG w₁
      have := ar_cluster hK1 hDL hslack
      omega
  -- the pairs avoiding `w₁, w₂`
  have havoid : 4 * #(P.filter fun q => q.1 ≠ w₁ ∧ q.1 ≠ w₂ ∧ q.2 ≠ w₁ ∧ q.2 ≠ w₂) ≤
      3 * D + 20 := by
    have h1 := card_avoid_le G (A₀ ∪ A) W w₁ w₂ hPG
    set T := W \ {w₁, w₂} with hT
    have hT' : #T = 0 ∨ (1 ≤ #T ∧ #T + 2 ≤ #W) := by
      rcases T.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
      · left; rw [h0, card_empty]
      · right
        refine ⟨card_pos.mpr ⟨u, hu⟩, ?_⟩
        obtain ⟨huW, hu12⟩ := mem_sdiff.mp hu
        have hu1 : u ≠ w₁ := fun h => hu12 (by rw [h]; exact mem_insert_self _ _)
        have h2W := hw₂W u huW hu1
        have hsub : T ∪ {w₁, w₂} ⊆ W := union_subset sdiff_subset (by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact hw₁W
          · rw [mem_singleton.mp hx]; exact h2W)
        have := card_le_card hsub
        rw [card_union_of_disjoint sdiff_disjoint, card_pair hw₁₂] at this
        exact this
    have hsumT : 2 * ∑ u ∈ T, crossDeg G (A₀ ∪ A) u ≤ #T * D := by
      rw [mul_sum]
      have := sum_le_card_nsmul T (fun u => 2 * crossDeg G (A₀ ∪ A) u) D (fun u _ => hΔ u)
      simpa using this
    have hiv : 4 * #(pairs G ((A₀ ∪ A) \ W) ((A₀ ∪ A)ᶜ \ W)) +
        4 * ∑ u ∈ T, crossDeg G (A₀ ∪ A) u ≤ 3 * D + 20 := by
      rcases hT' with h0 | ⟨h1T, h2⟩
      · rw [card_eq_zero.mp h0, sum_empty]
        obtain h | h | h : #W = 1 ∨ #W = 2 ∨ #W = 3 := by omega
        · have := hiv1 h; omega
        · have := hiv2 h; omega
        · have := hiv3 h; omega
      · have hW : #W = 3 := by omega
        have := hiv3 hW
        have hT1 : #T * D ≤ 1 * D := Nat.mul_le_mul_right D (by omega)
        omega
    omega
  -- pairs at both `w₁` and `w₂`
  have hPmem2 : ∀ q ∈ P, q.1 ∈ A₀ ∪ A ∧ q.2 ∈ B₀ ∪ B := fun q hq => by
    simp only [hPdef, pairs, mem_filter, mem_univ, true_and] at hq
    exact ⟨hq.1, hq.2.1⟩
  have hbothP := card_both_le_one hST hPmem2 hw₁₂
  have hav2 := card_avoid_two P w₁ w₂
  have hPav : #P ≤ #(P.filter fun q => q.1 ≠ w₁ ∧ q.1 ≠ w₂ ∧ q.2 ≠ w₁ ∧ q.2 ≠ w₂) +
      edgeDeg P w₁ + edgeDeg P w₂ := by omega
  -- the case distinction
  by_cases hcase2 : K ^ 2 * (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 13) ≤ edgeDeg P w₂
  · -- two (or three) high-degree vertices
    have hw₂V₀ : w₂ ∈ V₀ := by
      rcases hcov w₂ with h | h
      · exact h
      · have := hPclu w₂ h
        have := ar_th_c₀ (k := K ^ 2) (c₀ := c₀) (t := t) (r := r) (V := #V₀) hK1
        omega
    set W₃ := V₀.filter fun v => v ≠ w₁ ∧ v ≠ w₂ ∧
      K ^ 2 * L < edgeDeg P v + K ^ 2 * (ζu + t + r + #V₀ + 2) with hW₃def
    have hW₃W : ∀ u ∈ W₃, u ∈ W \ {w₁, w₂} := by
      intro u hu
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.mp hu
      refine mem_sdiff.mpr ⟨(hmemW u).mpr ?_, by simp [h1, h2]⟩
      exact le_trans (ar_W₃ hK1 hDL hslack h3) (Nat.mul_le_mul_left 40 (hdP u))
    have hW₃card : #W₃ ≤ 1 := by
      rcases W₃.eq_empty_or_nonempty with h0 | ⟨u, hu⟩
      · rw [h0, card_empty]; omega
      · have hT := hW₃W u hu
        obtain ⟨huW, hu12⟩ := mem_sdiff.mp hT
        have hu1 : u ≠ w₁ := fun h => hu12 (by rw [h]; exact mem_insert_self _ _)
        have h2W := hw₂W u huW hu1
        have hsub : W₃ ∪ {w₁, w₂} ⊆ W := union_subset
          (fun x hx => (mem_sdiff.mp (hW₃W x hx)).1) (by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx
            · exact hw₁W
            · rw [mem_singleton.mp hx]; exact h2W)
        have hdisj : Disjoint W₃ {w₁, w₂} := disjoint_left.mpr fun x hx hx' =>
          (mem_sdiff.mp (hW₃W x hx)).2 hx'
        have := card_le_card hsub
        rw [card_union_of_disjoint hdisj, card_pair hw₁₂] at this
        omega
    -- a third high-degree vertex forces many pairs
    have hthird : ∀ u ∈ W₃, 3 * edgeDeg P u ≤ #P + 2 * p + 9 := by
      intro u hu
      obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hu
      have hs := sum_edgeDeg_le_card_add P {w₁, w₂, u}
      have hc3 : #({w₁, w₂, u} : Finset V) ≤ 3 := card_le_three
      rw [sum_insert (by simp [hw₁₂, Ne.symm h1]), sum_insert (by simp [Ne.symm h2]),
        sum_singleton] at hs
      have a1 := hdG u
      have a2 := hdG w₂
      have a3 := hdG w₁
      have b1 := hwv u h1 h2
      have b2 := hdP u
      have b3 := hle₁ w₂
      have hc9 : #({w₁, w₂, u} : Finset V) * #({w₁, w₂, u} : Finset V) ≤ 3 * 3 :=
        Nat.mul_le_mul hc3 hc3
      omega
    have hcaseT : CritCaseTwo V₀ (edgeDeg P) (K ^ 2) #P L t r c₀ ζu (K ^ 2 * ζu) w₁ w₂ W₃ := by
      refine ⟨hw₂V₀, hw₁₂, filter_subset _ _, fun h => (mem_filter.mp h).2.1 rfl,
        fun h => (mem_filter.mp h).2.2.1 rfl, hW₃card, h2tr, hV₀tr, ht₁, ht₂, ?_,
        ar_cl hK1 hslack, ar_load hK1 hDL hslack hD1 (hdG w₁), hcase2, ?_,
        ar_nonW hK1 hDL hslack hPav havoid, ?_, ?_, ar_size hK1 hDL hslack hPG10⟩
      · intro v hv h1 h2 h3
        by_contra hlt
        exact h3 (mem_filter.mpr ⟨hv, h1, h2, by omega⟩)
      · intro u hu
        obtain ⟨-, -, -, h3⟩ := mem_filter.mp hu
        exact ar_load₃ hK1 hslack h3
      · intro u hu
        obtain ⟨-, -, -, h4⟩ := mem_filter.mp hu
        exact (ar_exc₃ hK1 hslack (hthird u hu) h4).1
      · rintro ⟨u, hu⟩
        obtain ⟨-, -, -, h4⟩ := mem_filter.mp hu
        exact (ar_exc₃ hK1 hslack (hthird u hu) h4).2
    obtain ⟨J, h1, h2, h3, h4, h5, h6, h7⟩ := lemma_2_7_4_core hK hS hA₀ hB₀ hGA hGB hev hεn hε₀
      hε₀0 hε₀64 hsq hc₀ hPn' hP2' hζ₀ hδ₁ hζu hη hL htr hδr hr hc₂ hm w₁ w₂ hw₁V₀ hw₁₂
      (by show 2 * edgeDeg P w₂ ≤ #P; omega)
      (Or.inr (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hcase2)) {w₁, w₂} W₃
      (Or.inr ⟨rfl, hcaseT⟩)
    refine ⟨J, h1, h2, h3, h4, fun i i' s hs => h5 i i' s (by omega),
      fun i i' s hs w hw _ => h6 i i' s hs w ?_, h5, h7⟩
    rcases hw with rfl | rfl <;> simp
  · -- one high-degree vertex
    push Not at hcase2
    have hw₂W' : w₂ ∉ W := by
      intro h
      have := (hmemW w₂).mp h
      have := ar_notW hK1 hDL hslack hcase2 (hdG w₂)
      omega
    -- a partner of `w₁` on its own side
    obtain ⟨u, hu1, hfz⟩ : ∃ u, u ≠ w₁ ∧ ∀ q ∈ P, (q.1 = w₁ ∨ q.2 = w₁) →
        (q.1 = u ∨ q.2 = u) → False := by
      rcases mem_union.mp hw₁V₀ with h | h
      · obtain ⟨u, hu, hne⟩ := exists_mem_ne (s := A₀ ∪ A) (by omega) w₁
        refine ⟨u, hne, fun q hq h1 h2 => ?_⟩
        obtain ⟨a, b⟩ := hPmem2 q hq
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hne (h2.symm.trans h1)
        · exact disjoint_left.mp hST hu (h2 ▸ b)
        · exact disjoint_left.mp hST (mem_union_left _ h) (h1 ▸ b)
        · exact disjoint_left.mp hST (mem_union_left _ h) (h1 ▸ b)
      · have hB : 1 < #(B₀ ∪ B) := by omega
        obtain ⟨u, hu, hne⟩ := exists_mem_ne hB w₁
        refine ⟨u, hne, fun q hq h1 h2 => ?_⟩
        obtain ⟨a, b⟩ := hPmem2 q hq
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact disjoint_left.mp hST (h1 ▸ a) (mem_union_left _ h)
        · exact disjoint_left.mp hST (h1 ▸ a) (mem_union_left _ h)
        · exact disjoint_left.mp hST (h2 ▸ a) hu
        · exact hne (h2.symm.trans h1)
    have hlow : ∀ v, v ≠ w₁ → edgeDeg P v < K ^ 2 *
        (2 * c₀ + 2 * (t + r) + 3 * #V₀ + 13) + p := by
      intro v hv
      by_cases h2 : v = w₂
      · rw [h2]; omega
      · have := hwv v hv h2
        have := hdG w₂
        have := hdP v
        omega
    have hcaseO : CritCaseOne V₀ (edgeDeg P) (K ^ 2) #P L t r c₀ ζu w₁ := by
      have hl := ar_load hK1 hDL hslack hD1 (hdG w₁)
      have hm1 := Nat.mul_le_mul_left (K ^ 2)
        (show 2 * c₀ + t + r + 9 ≤ 2 * c₀ + 2 * (t + r) + 3 * #V₀ + 13 by omega)
      have hsz := ar_size hK1 hDL hslack hPG10
      have hm2 := Nat.mul_le_mul_left (2 * K ^ 2)
        (show t + r ≤ t + r + #V₀ + 1 by omega)
      have hcl := ar_cl hK1 hslack
      refine ⟨ar_par₁ hK1 hDL hslack hPav hcase2 havoid, ht₁,
        fun v hv hne => ar_gap₁ hK1 hDL hslack (hlow v hne) hD1 (hdG w₁), hV₀tr, by omega,
        by omega, by omega⟩
    obtain ⟨J, h1, h2, h3, h4, h5, h6, h7⟩ := lemma_2_7_4_core hK hS hA₀ hB₀ hGA hGB hev hεn hε₀
      hε₀0 hε₀64 hsq hc₀ hPn' hP2' hζ₀ hδ₁ hζu hη hL htr hδr hr hc₂ hm w₁ u hw₁V₀ hu1.symm
      (ar_partner hK1 hslack (hlow u hu1) hP2') (Or.inl hfz) {w₁} ∅ (Or.inl ⟨rfl, hcaseO⟩)
    refine ⟨J, h1, h2, h3, h4, fun i i' s hs => h5 i i' s (by omega),
      fun i i' s hs w hw hwD => ?_, h5, h7⟩
    rcases hw with rfl | rfl
    · exact h6 i i' s hs _ (mem_singleton_self _)
    · exact absurd ((hmemW _).mpr hwD) hw₂W'

end CKLOT
