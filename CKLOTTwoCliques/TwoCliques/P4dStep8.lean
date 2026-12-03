/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dStep8a
public import CKLOTTwoCliques.TwoCliques.P4dFamily

@[expose] public section

/-!
# P4d, Step 8: the leftover and the final union

`p4d_step8`: let `G₁ = G − G₀`, `G₀' = G₀ + G^rob + ⋃ J_rob` and `G₄ = G − G₀'`. Suppose the
pieces `c : ι₂` (the cycles of Lemmas 2.6.2 and 2.5.4 in the second application: Hamilton cycles
or pairs of cycles on `A ∪ A₀`, `B ∪ B₀`) are edge-disjoint subgraphs of `G₄` containing every
edge of `G₄` that is not inside `A` or inside `B`, and `G₄` has degree `2·#ι₂ + 2r` on `A ∪ B`.
Then the leftover `H = G₄[A] + G₄[B] − ⋃ pieces` is `2r`-regular on `A ∪ B` and avoids `G^rob`,
so the `∀ H` part of Corollary 2.9.5 (`exists_grob`) decomposes `H + G^rob + ⋃ J_rob` into the
label cycles `c : ι₁`. Together with the pieces this is the decomposition of `G − G₀` required by
`Steps2to8` (re-indexed by `p4d_pieces_of_family`): no pairs of cycles if `e(A', B') ≥ D`, and
at most two `A'B'`-edges per Hamilton cycle if `e(A', B') < D`.
-/

namespace CKLOT

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A cycle (nodup list) whose vertex set is `S` has length `#S`. -/
theorem p4d_length_eq_card {L : List V} {S : Finset V} (hnd : L.Nodup)
    (hmem : ∀ v, v ∈ L ↔ v ∈ S) : L.length = #S := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  rw [List.mem_toFinset]
  exact hmem v

set_option maxHeartbeats 4000000 in
/-- **Step 8** (see the module docstring). -/
theorem p4d_step8 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (G : SimpleGraph V) [DecidableRel G.Adj] (G₀ G₁ Grob G₀' G₄ : SimpleGraph V)
    {A A₀ B B₀ : Finset V} (Jsys : ι₁ → ExcSys V) {D r : ℕ}
    (hAB : Disjoint A B) (hA0 : Disjoint A (A₀ ∪ B₀)) (hB0 : Disjoint B (A₀ ∪ B₀))
    (h0 : Disjoint A₀ B₀) (hcov : ∀ v, v ∈ A ∨ v ∈ A₀ ∨ v ∈ B ∨ v ∈ B₀)
    (hA3 : 3 ≤ #A) (hB3 : 3 ≤ #B)
    (hG₁ : ∀ u v, G₁.Adj u v ↔ G.Adj u v ∧ ¬ G₀.Adj u v)
    (hG₀' : ∀ u v, G₀'.Adj u v ↔ G₀.Adj u v ∨ Grob.Adj u v ∨
      (G₁.Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    (hG₄ : ∀ u v, G₄.Adj u v ↔ G.Adj u v ∧ ¬ G₀'.Adj u v)
    (hGrob : ∀ u v, Grob.Adj u v → G₁.Adj u v)
    (hG₄deg : ∀ v ∈ A ∪ B, #(univ.filter (G₄.Adj v)) = 2 * Fintype.card ι₂ + 2 * r)
    (hH : ∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
      (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
      (∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2 * r) →
      ∃ (Tc TA TB : ι₁ → List V) (E : ι₁ → V → V → Prop),
        (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧
          (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧ CycChain (E c) (Tc c)) ∧
        (∀ c, (Jsys c).ℓ = 0 →
          (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧ CycChain (E c) (TA c) ∧
          (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀) ∧ CycChain (E c) (TB c)) ∧
        (∀ c u v, E c u v → E c v u) ∧
        (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
        (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨
          (G₁.Adj u v ∧ s(u, v) ∈ (Jsys c).edges)) ∧
        (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
        (∀ c u v, G₁.Adj u v → s(u, v) ∈ (Jsys c).edges → E c u v) ∧
        (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
        (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v))
    (hℓ₁ : ∀ c, (Jsys c).ℓ = 1 ∨ (Jsys c).ℓ = 0)
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (ham : ι₂ → Prop) (T₂ TA₂ TB₂ : ι₂ → List V) (E₂ : ι₂ → V → V → Prop)
    (hT₂ : ∀ c, ham c → (T₂ c).Nodup ∧ ∀ v, v ∈ T₂ c)
    (hTAB₂ : ∀ c, ¬ ham c → (TA₂ c).Nodup ∧ (∀ v, v ∈ TA₂ c ↔ v ∈ A ∪ A₀) ∧
      (TB₂ c).Nodup ∧ (∀ v, v ∈ TB₂ c ↔ v ∈ B ∪ B₀))
    (hEh₂ : ∀ c, ham c → ∀ u v, E₂ c u v ↔ CycAdj (T₂ c) u v)
    (hEm₂ : ∀ c, ¬ ham c → ∀ u v, E₂ c u v ↔ CycAdj (TA₂ c) u v ∨ CycAdj (TB₂ c) u v)
    (hE₂symm : ∀ c u v, E₂ c u v → E₂ c v u)
    (hE₂G : ∀ c u v, E₂ c u v → G₄.Adj u v)
    (hE₂disj : ∀ c c' u v, c ≠ c' → E₂ c u v → ¬ E₂ c' u v)
    (hE₂cov : ∀ u v, G₄.Adj u v → ¬ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) → ∃ c, E₂ c u v)
    (hmes₁ : ∀ c, (Jsys c).ℓ = 0 → #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D)
    (hmes₂ : ∀ c, ¬ ham c → #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D)
    (heven : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → Even #(A₀ ∪ A) ∧ Even #(B₀ ∪ B))
    (hcr₁ : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → ∀ c, (Jsys c).ℓ = 1 →
      (Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B))
    (hcr₂ : #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → ∀ c, ham c →
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => E₂ c p.1 p.2) ≤ 2) :
    ∃ (a b : ℕ) (T : Fin a → List V) (TA TB : Fin b → List V),
      (∀ i, (T i).Nodup ∧ (∀ v, v ∈ T i) ∧ 3 ≤ (T i).length) ∧
      (∀ i, (TA i).Nodup ∧ (∀ v, v ∈ TA i ↔ v ∈ A₀ ∪ A) ∧ 3 ≤ (TA i).length ∧
        Even (TA i).length) ∧
      (∀ i, (TB i).Nodup ∧ (∀ v, v ∈ TB i ↔ v ∉ A₀ ∪ A) ∧ 3 ≤ (TB i).length ∧
        Even (TB i).length) ∧
      (∀ u v, (G.Adj u v ∧ ¬ G₀.Adj u v) ↔
        ∃ c, pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c u v) ∧
      (∀ c c' u v, c ≠ c' → pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c u v →
        ¬ pieceRel T TA TB (Fin.elim0 : Fin 0 → V → V) c' u v) ∧
      (D ≤ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) → b = 0) ∧
      (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D → ∀ i,
        #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => CycAdj (T i) p.1 p.2) ≤ 2) := by
  -- the partition
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by
    rw [disjoint_left]
    intro v hv hv'
    simp only [mem_union] at hv hv'
    rcases hv with h | h <;> rcases hv' with h' | h'
    · exact disjoint_left.mp h0 h h'
    · exact disjoint_left.mp hB0 h' (mem_union_left _ h)
    · exact disjoint_left.mp hA0 h (mem_union_right _ h')
    · exact disjoint_left.mp hAB h h'
  have hBcompl : ∀ v, v ∈ B ∪ B₀ ↔ v ∉ A₀ ∪ A := by
    intro v
    constructor
    · intro hv hv'
      exact disjoint_left.mp hST hv' (by rw [mem_union] at hv ⊢; tauto)
    · intro hv
      simp only [mem_union, not_or] at hv ⊢
      rcases hcov v with h | h | h | h
      · exact absurd h hv.2
      · exact absurd h hv.1
      · exact Or.inl h
      · exact Or.inr h
  have hall : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro v
    simp only [mem_union]
    rcases hcov v with h | h | h | h <;> tauto
  -- the leftover `H`
  obtain ⟨H, hHadj⟩ : ∃ H : SimpleGraph V, ∀ u v, H.Adj u v ↔
      G₄.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) ∧ ∀ c, ¬ E₂ c u v :=
    ⟨{ Adj := fun u v => G₄.Adj u v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) ∧ ∀ c, ¬ E₂ c u v
       symm := ⟨fun u v h => ⟨h.1.symm,
         h.2.1.elim (fun h => Or.inl ⟨h.2, h.1⟩) (fun h => Or.inr ⟨h.2, h.1⟩),
         fun c hc => h.2.2 c (hE₂symm c v u hc)⟩⟩
       loopless := ⟨fun u h => G₄.loopless.irrefl u h.1⟩ }, fun u v => Iff.rfl⟩
  have hHside : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) :=
    fun u v h => ((hHadj u v).mp h).2.1
  have hG₀'G₄ : ∀ u v, G₄.Adj u v → ¬ G₀'.Adj u v := fun u v h => ((hG₄ u v).mp h).2
  have hHG : ∀ u v, H.Adj u v → ¬ Grob.Adj u v := fun u v h hg =>
    hG₀'G₄ u v ((hHadj u v).mp h).1 ((hG₀' u v).mpr (Or.inr (Or.inl hg)))
  have hHdeg : ∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2 * r := by
    intro v hv
    have hN : ∀ c, #(univ.filter (E₂ c v)) = 2 := fun c =>
      p4d_two_nbrs hAB hA0 hB0 hA3 hB3 (hT₂ c) (hTAB₂ c) (hEh₂ c) (hEm₂ c) hv
    have h := p4d_leftover_degree E₂ G₄.Adj H.Adj v hN (fun c c' u hne => hE₂disj c c' v u hne)
      (fun u => by
        constructor
        · intro hG
          by_cases hE : ∃ c, E₂ c v u
          · exact Or.inr hE
          · left
            push Not at hE
            refine (hHadj v u).mpr ⟨hG, ?_, hE⟩
            by_contra hs
            obtain ⟨c, hc⟩ := hE₂cov v u hG hs
            exact hE c hc
        · rintro (h | ⟨c, hc⟩)
          · exact ((hHadj v u).mp h).1
          · exact hE₂G c v u hc)
      (fun u h c hc => ((hHadj v u).mp h).2.2 c hc)
    have h2 := hG₄deg v hv
    omega
  obtain ⟨Tc, TA, TB, E₁, hTc, hTAB, -, hE₁disj, hE₁sub, hE₁cov, hE₁J, hE₁h, hE₁m⟩ :=
    hH H hHside hHG hHdeg
  -- the combined family
  have hℓ0 : ∀ c, ¬ (Jsys c).ℓ = 1 → (Jsys c).ℓ = 0 := fun c h => (hℓ₁ c).resolve_left h
  obtain ⟨a, b, T', TA', TB', hT', hTA', hTB', hcov', hdisj', hb0, hTT⟩ :=
    p4d_pieces_of_family (fun u v => G.Adj u v ∧ ¬ G₀.Adj u v) (A₀ ∪ A)
      (Sum.elim (fun c => (Jsys c).ℓ = 1) ham) (Sum.elim Tc T₂) (Sum.elim TA TA₂)
      (Sum.elim TB TB₂) (Sum.elim E₁ E₂)
      (fun c hc => by
        rcases c with c | c
        · obtain ⟨hnd, hmem, -⟩ := hTc c hc
          refine ⟨hnd, fun v => (hmem v).mpr (hall v), ?_⟩
          exact p4d_three_le_length hA3 fun x _ => (hmem x).mpr (hall x)
        · obtain ⟨hnd, hmem⟩ := hT₂ c hc
          exact ⟨hnd, hmem, p4d_three_le_length hA3 fun x _ => hmem x⟩)
      (fun c hc => by
        rcases c with c | c
        · obtain ⟨hnd, hmem, -, -, -, -⟩ := hTAB c (hℓ0 c hc)
          have hmem' : ∀ v, v ∈ TA c ↔ v ∈ A₀ ∪ A := fun v => by rw [hmem v, union_comm]
          refine ⟨hnd, hmem', p4d_three_le_length hA3 fun x hx => (hmem x).mpr
            (mem_union_left _ hx), ?_⟩
          rw [Sum.elim_inl, p4d_length_eq_card hnd hmem']
          exact (heven (hmes₁ c (hℓ0 c hc))).1
        · obtain ⟨hnd, hmem, -, -⟩ := hTAB₂ c hc
          have hmem' : ∀ v, v ∈ TA₂ c ↔ v ∈ A₀ ∪ A := fun v => by rw [hmem v, union_comm]
          refine ⟨hnd, hmem', p4d_three_le_length hA3 fun x hx => (hmem x).mpr
            (mem_union_left _ hx), ?_⟩
          rw [Sum.elim_inr, p4d_length_eq_card hnd hmem']
          exact (heven (hmes₂ c hc)).1)
      (fun c hc => by
        rcases c with c | c
        · obtain ⟨-, -, -, hnd, hmem, -⟩ := hTAB c (hℓ0 c hc)
          have hmem' : ∀ v, v ∈ TB c ↔ v ∉ A₀ ∪ A := fun v => by rw [hmem v, hBcompl]
          refine ⟨hnd, hmem', p4d_three_le_length hB3 fun x hx => (hmem x).mpr
            (mem_union_left _ hx), ?_⟩
          rw [Sum.elim_inl, p4d_length_eq_card hnd hmem, union_comm]
          exact (heven (hmes₁ c (hℓ0 c hc))).2
        · obtain ⟨-, -, hnd, hmem⟩ := hTAB₂ c hc
          have hmem' : ∀ v, v ∈ TB₂ c ↔ v ∉ A₀ ∪ A := fun v => by rw [hmem v, hBcompl]
          refine ⟨hnd, hmem', p4d_three_le_length hB3 fun x hx => (hmem x).mpr
            (mem_union_left _ hx), ?_⟩
          rw [Sum.elim_inr, p4d_length_eq_card hnd hmem, union_comm]
          exact (heven (hmes₂ c hc)).2)
      (fun c hc => by
        rcases c with c | c
        · exact hE₁h c hc
        · exact hEh₂ c hc)
      (fun c hc => by
        rcases c with c | c
        · exact hE₁m c (hℓ0 c hc)
        · exact hEm₂ c hc)
      (fun u v => by
        constructor
        · rintro ⟨hG, hG0⟩
          have hG1 : G₁.Adj u v := (hG₁ u v).mpr ⟨hG, hG0⟩
          by_cases h' : G₀'.Adj u v
          · rcases (hG₀' u v).mp h' with h | h | ⟨-, c, hc⟩
            · exact absurd h hG0
            · obtain ⟨c, hc⟩ := hE₁cov u v (Or.inr h)
              exact ⟨Sum.inl c, hc⟩
            · exact ⟨Sum.inl c, hE₁J c u v hG1 hc⟩
          · have h4 : G₄.Adj u v := (hG₄ u v).mpr ⟨hG, h'⟩
            by_cases hE : ∃ c, E₂ c u v
            · obtain ⟨c, hc⟩ := hE
              exact ⟨Sum.inr c, hc⟩
            · push Not at hE
              by_cases hs : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)
              · obtain ⟨c, hc⟩ := hE₁cov u v (Or.inl ((hHadj u v).mpr ⟨h4, hs, hE⟩))
                exact ⟨Sum.inl c, hc⟩
              · obtain ⟨c, hc⟩ := hE₂cov u v h4 hs
                exact absurd hc (hE c)
        · rintro ⟨c, hc⟩
          rcases c with c | c
          · rcases hE₁sub c u v hc with h | h | ⟨h, -⟩
            · have h4 := ((hHadj u v).mp h).1
              obtain ⟨hG, hG0'⟩ := (hG₄ u v).mp h4
              exact ⟨hG, fun h0' => hG0' ((hG₀' u v).mpr (Or.inl h0'))⟩
            · exact (hG₁ u v).mp (hGrob u v h)
            · exact (hG₁ u v).mp h
          · obtain ⟨hG, hG0'⟩ := (hG₄ u v).mp (hE₂G c u v hc)
            exact ⟨hG, fun h0' => hG0' ((hG₀' u v).mpr (Or.inl h0'))⟩)
      (fun c c' u v hne h1 h2 => by
        rcases c with c | c <;> rcases c' with c' | c'
        · exact hE₁disj c c' u v (fun h => hne (congrArg Sum.inl h)) h1 h2
        · have h4 := hE₂G c' u v h2
          rcases hE₁sub c u v h1 with h | h | ⟨h, he⟩
          · exact ((hHadj u v).mp h).2.2 c' h2
          · exact hG₀'G₄ u v h4 ((hG₀' u v).mpr (Or.inr (Or.inl h)))
          · exact hG₀'G₄ u v h4 ((hG₀' u v).mpr (Or.inr (Or.inr ⟨h, c, he⟩)))
        · have h4 := hE₂G c u v h1
          rcases hE₁sub c' u v h2 with h | h | ⟨h, he⟩
          · exact ((hHadj u v).mp h).2.2 c h1
          · exact hG₀'G₄ u v h4 ((hG₀' u v).mpr (Or.inr (Or.inl h)))
          · exact hG₀'G₄ u v h4 ((hG₀' u v).mpr (Or.inr (Or.inr ⟨h, c', he⟩)))
        · exact hE₂disj c c' u v (fun h => hne (congrArg Sum.inr h)) h1 h2)
  refine ⟨a, b, T', TA', TB', hT', hTA', hTB', hcov', hdisj', fun hD => hb0 fun c => ?_,
    fun hD i => ?_⟩
  · rcases c with c | c
    · rcases hℓ₁ c with h | h
      · exact h
      · exact absurd (hmes₁ c h) (not_lt.mpr hD)
    · by_contra h
      exact absurd (hmes₂ c h) (not_lt.mpr hD)
  · obtain ⟨c, hc, hTi⟩ := hTT i
    rw [hTi]
    rcases c with c | c
    · refine p4d_cross_le_two G hST subset_union_right subset_union_right (hcr₁ hD c hc)
        (fun u v h => ?_)
      rcases hE₁sub c u v ((hE₁h c hc u v).mpr h) with h' | h' | ⟨-, he⟩
      · exact (hHside u v h').elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact (hGside u v h').elim Or.inl (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr he)
    · have := hcr₂ hD c hc
      refine le_of_eq_of_le ?_ this
      congr 1
      exact filter_congr fun p _ => ((hEh₂ c hc p.1 p.2).symm)

end CKLOT
