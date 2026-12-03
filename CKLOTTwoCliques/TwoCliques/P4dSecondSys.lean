/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSecondV

@[expose] public section

/-!
# Theorem 1.3.3, Step 6: the second application of Lemmas 2.7.3–2.7.5

`exists_second_systems`: after the first application (`FullSysSpec` for `G₀`, `K₁` clusters,
`L₁` systems per pair) and the choice of the `P` systems `Jsys c = J₁ (idx c)` (`idx` injective,
`s < t`) of `J_rob`, and for any `G^rob ≤ G - G₀` inside the sides, the graph
`G₀' = G₀ ⊔ G^rob ⊔ ⋃ J_rob` satisfies the hypotheses of the lemmas with `p' = p + 2P`
(`second_inputs`, `second_input_v`; (2.7.1) in the critical case from (b2) of the first
application and `20 p' ≤ 9 D`), so a new exceptional scheme for `G \ G₀'` (`K₂` clusters) gives the
full decomposition of `crossGraph (G \ G₀') A B` into `K₂² L₂` systems (`t = 0`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

universe u

theorem p4d_degree_eq_card_filter {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (v : V) : H.degree v = #(univ.filter (H.Adj v)) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

set_option maxHeartbeats 2000000 in
/-- **The second application of Lemmas 2.7.3–2.7.5** (see the module docstring). -/
theorem exists_second_systems (hB1 : Lemma273B1.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι]
    {G G₀ Grob G₀' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    [DecidableRel G₀'.Adj]
    {D p K₁ L₁ r₁ t K₂ m₂ L₂ r₂ : ℕ} {ε₀ ε : ℝ} {A A₀ B B₀ : Finset V}
    {Acl₁ Bcl₁ : Fin K₁ → Finset V} {Acl₂ Bcl₂ : Fin K₂ → Finset V} {w₁ w₂ : V}
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (hcomp : (A₀ ∪ A)ᶜ = B₀ ∪ B)
    (hA0 : Disjoint A (A₀ ∪ B₀)) (hB0 : Disjoint B (A₀ ∪ B₀))
    (hreg : ∀ v, G.degree v = D) (hDn' : Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D)
    (hSA : D ≤ 2 * #(A₀ ∪ A)) (hSB : D ≤ 2 * #(B₀ ∪ B))
    (hΔ : ∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) (hw : w₁ ≠ w₂)
    (hw₁ : ∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁)
    (hw₂ : ∀ v, v ≠ w₁ →
      edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂)
    -- `G₀` (Lemma 2.6.3)
    (hG₀ : G₀ ≤ G) (hG₀reg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = p)
    (hi : ∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v)
    (hii1 : #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => G₀.Adj q.1 q.2) ≤ p)
    (hii2 : Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2))
    (hiv1 : edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₁ ≤
      (D - p) / 2)
    (hiv2 : D = Fintype.card V / 2 - 1 →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w₂ ≤ (D - p) / 2)
    -- the first application and `J_rob`
    {J₁ : Fin K₁ → Fin K₁ → ℕ → ExcSys V}
    (hJ₁ : FullSysSpec G G₀ D A A₀ B B₀ Acl₁ Bcl₁ ε₀ L₁ r₁ t w₁ w₂ J₁)
    (hDL₁ : D = p + 2 * K₁ ^ 2 * L₁)
    (Jsys : ι → ExcSys V) (idx : ι → Fin K₁ × Fin K₁ × ℕ) (hinj : Function.Injective idx)
    (hidx : ∀ c, (idx c).2.2 < t ∧ Jsys c = J₁ (idx c).1 (idx c).2.1 (idx c).2.2)
    -- `G^rob` and `G₀'`
    (hGrob : Grob ≤ G \ G₀)
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hG₀' : ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    -- the second scheme and the numbers
    (hAcl : clusterUnion Acl₂ = A) (hBcl : clusterUnion Bcl₂ = B)
    (hS : IsExcScheme (crossGraph (G \ G₀') A B) K₂ m₂ ε₀ ε A₀ B₀ Acl₂ Bcl₂)
    (hDL : D = p + 2 * Fintype.card ι + 2 * K₂ ^ 2 * L₂)
    (hpD : 20 * (p + 2 * Fintype.card ι) ≤ 9 * D)
    (hK : 2 ≤ K₂) (hε₀ : 0 < ε₀) (hε : 0 < ε) (hε₀ε : 8 * (K₂ : ℝ) ^ 4 * ε₀ ≤ ε ^ 2)
    (hε1 : 10 ^ 9 * (K₂ : ℝ) ^ 4 * ε ≤ 1) (hn : 10 ^ 6 * (K₂ : ℝ) ^ 4 ≤ ε₀ * Fintype.card V)
    (hDn : Fintype.card V ≤ 2 * D + 2) (hD5 : 5 * D ≤ 3 * Fintype.card V)
    (hp : 10 ^ 4 * (p + 2 * Fintype.card ι) ≤ Fintype.card V)
    (hX : (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) : ℝ) ≤ ε₀ * (Fintype.card V : ℝ) ^ 2)
    (hr : √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r₂)
    (htr : 10 ^ 4 * K₂ ^ 2 * (0 + r₂) ≤ Fintype.card V) :
    ∃ J₂, FullSysSpec G G₀' D A A₀ B B₀ Acl₂ Bcl₂ ε₀ L₂ r₂ 0 w₁ w₂ J₂ := by
  classical
  obtain ⟨htL₁, hJs, hloc₁, hdisj₁, hcov₁, hb2⟩ := hJ₁
  have hcov : ∀ v, v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B := by
    intro v
    by_cases h : v ∈ A₀ ∪ A
    · exact Or.inl h
    · exact Or.inr (hcomp ▸ mem_compl.mpr h)
  -- the systems of `J_rob`
  have hlab : ∀ c, IsExcCover A A₀ B B₀ (Jsys c) ∧
      ((Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B) ∨ (Jsys c).HasNoCross (A₀ ∪ A) (B₀ ∪ B)) ∧
      ∀ q ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt := by
    intro c
    obtain ⟨hlt, heq⟩ := hidx c
    have hs : (idx c).2.2 < L₁ := by omega
    rw [heq]
    obtain ⟨h1, h2⟩ := hJs _ _ _ hs
    refine ⟨?_, ?_, h2⟩
    · rcases h1 with ⟨hh, -, -⟩ | ⟨-, hm, -⟩
      · exact hh.toIsExcCover
      · exact hm.toIsExcCover
    · rcases h1 with ⟨-, hb, -⟩ | ⟨-, -, hn⟩
      · exact Or.inl (hb hlt).2
      · exact Or.inr hn
  have hdisjc : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c' := by
    intro c c' x hx hx'
    by_contra hne
    rw [(hidx c).2] at hx
    rw [(hidx c').2] at hx'
    have hne' : ((idx c).1, (idx c).2.1, (idx c).2.2) ≠ ((idx c').1, (idx c').2.1, (idx c').2.2) :=
      fun h => hne (hinj (by simpa using h))
    exact hdisj₁ _ _ _ _ _ (by have := (hidx c).1; omega) _ (by have := (hidx c').1; omega)
      hne' x hx hx'
  obtain ⟨hG₀'G, hdeg', hcr', hev', hed'⟩ := second_inputs Jsys hST hA0 hB0 hG₀ hGrob hGside
    hG₀' (fun c => (hlab c).1) (fun c => (hlab c).2.2) hdisjc (fun c => (hlab c).2.1)
  set P := Fintype.card ι with hP
  have hcrossG : ∀ v, crossDeg G (A₀ ∪ A) v = edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v := by
    intro v; unfold crossDeg; rw [hcomp]; rfl
  -- (2.7.1) in the critical case
  have h271 : ∀ w, (w = w₁ ∨ w = w₂) → D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) →
      IsCritical G (A₀ ∪ A) D →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀.Adj q.1 q.2) w ≤ (D - p) / 2 →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) w ≤
        (D - (p + 2 * P)) / 2 := by
    intro w hw hDle hc hold
    have hsum := hed' w
    by_cases hhigh : 11 * D ≤ 40 * crossDeg G (A₀ ∪ A) w
    · have hone : ∀ c, edgeDeg ((pairs (crossGraph (G \ G₀) A B) (A₀ ∪ A) (B₀ ∪ B)).filter
          fun q => s(q.1, q.2) ∈ (Jsys c).edges) w = 1 := by
        intro c
        rw [(hidx c).2]
        exact hb2 hDle hc _ _ _ (hidx c).1 w hw hhigh
      rw [sum_congr rfl fun c _ => hone c, sum_const, card_univ, smul_eq_mul, mul_one] at hsum
      omega
    · have hle : edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) w ≤
          crossDeg G (A₀ ∪ A) w := by
        rw [hcrossG, edeg_eq_edgeDeg, edeg_eq_edgeDeg]
        exact edgeDeg_mono (filter_subset _ _) w
      omega
  -- Lemma 2.7.5 (v)
  have hv' : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
      (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) v ≤
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2)) ∧
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) ≤
        D - (p + 2 * P) := by
    intro hlt
    obtain ⟨h1, h2⟩ := second_input_v J₁ Jsys idx hST hcov hGside hG₀'
      (fun c => ⟨by have := (hidx c).1; omega, (hidx c).2⟩) hinj
      (fun i i' s hs => by
        rcases (hJs i i' s hs).1 with ⟨hh, -, h2c⟩ | ⟨-, -, hn⟩
        · exact Or.inl ⟨hh.toIsExcCover, hh.pos, h2c hlt⟩
        · exact Or.inr hn)
      (fun i i' s hs => (hJs i i' s hs).2) hdisj₁ hcov₁
    refine ⟨h1, ?_⟩
    obtain ⟨M, hM⟩ : ∃ M, M = K₁ * K₁ * L₁ := ⟨_, rfl⟩
    have e : 2 * K₁ ^ 2 * L₁ = 2 * M := by rw [hM]; ring
    rw [e] at hDL₁
    rw [← hM] at h2
    omega
  refine exists_full_systems hB1 hreg hDn' hSA hSB hΔ hw hw₁ hw₂ hG₀'G ?_ ?_ ?_ (hev' hii2)
    (fun hDle hc => h271 w₁ (Or.inl rfl) hDle hc hiv1)
    (fun hDle hc hD2 => h271 w₂ (Or.inr rfl) hDle hc (hiv2 hD2)) hv' hAcl hBcl hS
    (by rw [hDL]) hK hε₀ hε hε₀ε hε1 hn hDn hD5 hp hX hr htr
  · intro v hv
    rw [p4d_degree_eq_card_filter, hdeg' v hv, ← p4d_degree_eq_card_filter, hG₀reg v hv]
  · intro u v h hc
    exact (hG₀' u v).mpr (Or.inl (hi u v h hc))
  · exact hcr'.trans (by omega)

end CKLOT
