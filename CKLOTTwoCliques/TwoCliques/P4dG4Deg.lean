/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSecondSys
public import CKLOTTwoCliques.TwoCliques.LocalizedHES

@[expose] public section

/-!
# Theorem 1.3.3, Step 5: the graph `G₄ = G \ G₀'`

* `IsFramework.of_dvd`: an `(ε₀, K)`-framework is an `(ε₀, K')`-framework for `K' ∣ K`
  (with `IsFramework.mono`, the framework of `G` gives one of `G₄` with `K₂` clusters).
* `g4_degree` (memoir (2.10.12)): if `G` is `D`-regular, `G₀` is `q`-regular, and
  `deg_{G^rob}(v) + deg_{⋃J}(v) + 2r = 2P` on `A ∪ B` (`grob_side_degree`), then
  `G₄ = G \ (G₀ ⊔ G^rob ⊔ ⋃J_rob)` has degree `D - q - 2P + 2r` on `A ∪ B` and `D - q - 2P`
  on `V₀`.
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A framework for `K` clusters is one for any divisor `K'` of `K`. -/
theorem IsFramework.of_dvd {G : SimpleGraph V} [DecidableRel G.Adj] {ε₀ : ℝ} {K K' : ℕ}
    {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀) (hK : K' ∣ K) :
    IsFramework G ε₀ K' A A₀ B B₀ :=
  { hF with dvd := hK.trans hF.dvd }

set_option maxHeartbeats 1000000 in
/-- **The degrees of `G₄`** (memoir (2.10.12)). -/
theorem g4_degree {ι : Type*} [Fintype ι] {G G₀ Grob G₀' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₀.Adj] [DecidableRel Grob.Adj] [DecidableRel G₀'.Adj]
    {A A₀ B B₀ : Finset V} (Jsys : ι → ExcSys V) {D q r : ℕ}
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (hA0 : Disjoint A (A₀ ∪ B₀))
    (hB0 : Disjoint B (A₀ ∪ B₀))
    (hreg : ∀ v, G.degree v = D) (hG₀q : ∀ v, #(univ.filter (G₀.Adj v)) = q)
    (hG₀ : G₀ ≤ G) (hGrob : Grob ≤ G \ G₀)
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hG₀' : ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    (hJ : ∀ c, IsExcCover A A₀ B B₀ (Jsys c))
    (hlink : ∀ c, ∀ q ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)
    (hdisj : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c')
    (hcr : ∀ c, (Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B) ∨
      (Jsys c).HasNoCross (A₀ ∪ A) (B₀ ∪ B))
    (hside : ∀ v ∈ A ∪ B, #(univ.filter (Grob.Adj v)) +
      #(univ.filter fun u => (G \ G₀).Adj v u ∧ ∃ c, s(v, u) ∈ (Jsys c).edges) + 2 * r =
        2 * Fintype.card ι) :
    (∀ v ∈ A ∪ B, #(univ.filter ((G \ G₀').Adj v)) + q + 2 * Fintype.card ι = D + 2 * r) ∧
    (∀ v ∈ A₀ ∪ B₀, #(univ.filter ((G \ G₀').Adj v)) + q + 2 * Fintype.card ι = D) := by
  classical
  obtain ⟨hle, hV0, -⟩ := second_inputs Jsys hST hA0 hB0 hG₀ hGrob hGside hG₀' hJ hlink hdisj hcr
  -- `deg_{G \ G₀'} = D - deg_{G₀'}`
  have hsub : ∀ v, #(univ.filter ((G \ G₀').Adj v)) + #(univ.filter (G₀'.Adj v)) = D := by
    intro v
    have h1 : univ.filter (G₀'.Adj v) ⊆ univ.filter (G.Adj v) := by
      intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hle hu
    have h2 : univ.filter ((G \ G₀').Adj v) = univ.filter (G.Adj v) \ univ.filter (G₀'.Adj v) := by
      ext u; simp [SimpleGraph.sdiff_adj]
    rw [h2, card_sdiff_of_subset h1, Nat.sub_add_cancel (card_le_card h1), ← hreg v,
      p4d_degree_eq_card_filter]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · -- side vertices
    have hK1 : ∀ c a b, s(a, b) ∈ (Jsys c).edges → (crossGraph (G \ G₀) A B).Adj a b :=
      fun c a b he => p4d_adj_of_mem_edges (hlink c) he
    have h5 := hside v hv
    set X := univ.filter fun u => (G \ G₀).Adj v u ∧ ∃ c, s(v, u) ∈ (Jsys c).edges with hX
    have hsplit : univ.filter (G₀'.Adj v) =
        (univ.filter (G₀.Adj v) ∪ univ.filter (Grob.Adj v)) ∪ X := by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_union, hX]; rw [hG₀']; tauto
    have hd1 : Disjoint (univ.filter (G₀.Adj v)) (univ.filter (Grob.Adj v)) := by
      rw [disjoint_left]; intro u h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact (hGrob h2).2 h1
    have hd2 : Disjoint (univ.filter (G₀.Adj v) ∪ univ.filter (Grob.Adj v)) X := by
      rw [disjoint_left]; intro u h1 h2
      simp only [mem_filter, mem_univ, true_and, mem_union, hX] at h1 h2
      obtain ⟨-, c, hc⟩ := h2
      have hcr' := hK1 c _ _ hc
      rcases h1 with h1 | h1
      · exact hcr'.1.2 h1
      · exact hcr'.2 (hGside _ _ h1)
    have := hsub v
    rw [hsplit, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hG₀q v] at this
    omega
  · have := hsub v
    rw [hV0 v hv, hG₀q v] at this
    omega

end CKLOT
