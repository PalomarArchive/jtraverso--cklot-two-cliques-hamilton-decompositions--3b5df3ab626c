/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSecondPieces
public import CKLOTTwoCliques.TwoCliques.P4dSecondSys
public import CKLOTTwoCliques.TwoCliques.P4dG4Deg
public import CKLOTTwoCliques.TwoCliques.P4dStep8
public import CKLOTTwoCliques.TwoCliques.P4dEven
public import CKLOTTwoCliques.TwoCliques.Thm133Main

@[expose] public section

/-!
# P4d, Steps 5–8: from `G^rob` to the decomposition of `G − G₀`

`p4d_second_half`: given Lemma 2.6.3's `G₀` (`q`-regular, (i), (ii), (iv)), the full output of
the first application of Lemmas 2.7.3–2.7.5 (`D = q + 2K₁²L₁`), the systems `J_rob`
(`Jsys c = J₁ (idx c)`, `idx` injective, `s < t`) and `G^rob ≤ G − G₀` inside the sides with
the `∀ H` property of Corollary 2.9.5 (`exists_grob`) and the degree identity of
`grob_side_degree`, the graph `G − G₀` decomposes as `Steps2to8` requires. The proof is
Step 5 (`G₀' = G₀ + G^rob + ⋃ J_rob`, `G₄ = G − G₀'`, degrees `g4_degree`, `exists_scheme K₂`),
Step 6 (`exists_second_systems`), Steps 6–7 (`exists_second_pieces`) and Step 8 (`p4d_step8`).
The numerical hypotheses are left explicit (`X₄ = D + 2r − q − 2P` is the degree of `G₄` on
the sides, `P = #ι`).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

universe u

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbours of a side vertex inside its side: at least `deg − 2ε₀n`. -/
theorem p4d_nb_side_bounds {G G₄ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G₄.Adj]
    {ε₀ : ℝ} {K : ℕ} {A A₀ B B₀ : Finset V} (hF : IsFramework G ε₀ K A A₀ B B₀) (hle : G₄ ≤ G) :
    (∀ v ∈ A, (G₄.degree v : ℝ) - 2 * (ε₀ * Fintype.card V) ≤ neighboursIn G₄ A v ∧
      neighboursIn G₄ A v ≤ G₄.degree v) ∧
    (∀ v ∈ B, (G₄.degree v : ℝ) - 2 * (ε₀ * Fintype.card V) ≤ neighboursIn G₄ B v ∧
      neighboursIn G₄ B v ≤ G₄.degree v) := by
  have hF4 := hF.mono hle
  have hexc := hF.card_exceptional
  push_cast at hexc
  have hA₀ : (#A₀ : ℝ) ≤ ε₀ * Fintype.card V := by
    linarith [(Nat.cast_nonneg #B₀ : (0:ℝ) ≤ _)]
  have hB₀ : (#B₀ : ℝ) ≤ ε₀ * Fintype.card V := by
    linarith [(Nat.cast_nonneg #A₀ : (0:ℝ) ≤ _)]
  constructor
  · intro v hv
    have hd := degree_eq_add G₄ A v
    have hsub : Aᶜ ⊆ A₀ ∪ (B₀ ∪ B) := by
      intro x hx
      rw [mem_compl] at hx
      simp only [mem_union]
      rcases hF.cover x with h | h | h | h
      · exact absurd h hx
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have h1 := neighboursIn_mono G₄ hsub v
    have h2 := neighboursIn_union_le G₄ A₀ (B₀ ∪ B) v
    have h3 := DenseHamDecomp.neighboursIn_le_card G₄ A₀ v
    have h4 := hF4.few_A v hv
    have h5 : (neighboursIn G₄ Aᶜ v : ℝ) ≤ neighboursIn G₄ A₀ v + neighboursIn G₄ (B₀ ∪ B) v := by
      exact_mod_cast h1.trans h2
    have h6 : (neighboursIn G₄ A₀ v : ℝ) ≤ #A₀ := by exact_mod_cast h3
    have hd' : (G₄.degree v : ℝ) = neighboursIn G₄ A v + neighboursIn G₄ Aᶜ v := by
      exact_mod_cast hd
    constructor
    · linarith
    · have : (0 : ℝ) ≤ neighboursIn G₄ Aᶜ v := Nat.cast_nonneg _
      exact_mod_cast (by linarith : (neighboursIn G₄ A v : ℝ) ≤ G₄.degree v)
  · intro v hv
    have hd := degree_eq_add G₄ B v
    have hsub : Bᶜ ⊆ B₀ ∪ (A₀ ∪ A) := by
      intro x hx
      rw [mem_compl] at hx
      simp only [mem_union]
      rcases hF.cover x with h | h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact absurd h hx
      · exact Or.inl h
    have h1 := neighboursIn_mono G₄ hsub v
    have h2 := neighboursIn_union_le G₄ B₀ (A₀ ∪ A) v
    have h3 := DenseHamDecomp.neighboursIn_le_card G₄ B₀ v
    have h4 := hF4.few_B v hv
    have h5 : (neighboursIn G₄ Bᶜ v : ℝ) ≤ neighboursIn G₄ B₀ v + neighboursIn G₄ (A₀ ∪ A) v := by
      exact_mod_cast h1.trans h2
    have h6 : (neighboursIn G₄ B₀ v : ℝ) ≤ #B₀ := by exact_mod_cast h3
    have hd' : (G₄.degree v : ℝ) = neighboursIn G₄ B v + neighboursIn G₄ Bᶜ v := by
      exact_mod_cast hd
    constructor
    · linarith
    · have : (0 : ℝ) ≤ neighboursIn G₄ Bᶜ v := Nat.cast_nonneg _
      exact_mod_cast (by linarith : (neighboursIn G₄ B v : ℝ) ≤ G₄.degree v)

end Helpers

set_option maxHeartbeats 16000000 in
/-- **Steps 5–8** (see the module docstring). -/
theorem p4d_second_half (hB1 : Lemma273B1.{u}) (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {ι : Type} [Fintype ι] (G₀ Grob : SimpleGraph V)
      (D q K K₁ L₁ r₁ t m₂ L₂ r₂ r Lℓ r' : ℕ) (ε ε₂ μ θ ρ μ₀ : ℝ) (A A₀ B B₀ : Finset V)
      (Acl₁ Bcl₁ : Fin K₁ → Finset V) (w₁ w₂ : V) (J₁ : Fin K₁ → Fin K₁ → ℕ → ExcSys V)
      (Jsys : ι → ExcSys V) (idx : ι → Fin K₁ × Fin K₁ × ℕ),
      N ≤ Fintype.card V → N ≤ m₂ → (∀ v, G.degree v = D) →
      Fintype.card V - 2 * (Fintype.card V / 4) - 1 ≤ D →
      IsFramework G ε₀ K A A₀ B B₀ → (2 * K' + 1) ∣ K → #A = (2 * K' + 1) * m₂ →
      (∀ v, 2 * edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ D) → w₁ ≠ w₂ →
      (∀ v, edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₁) →
      (∀ v, v ≠ w₁ →
        edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) v ≤ edeg (pairs G (A₀ ∪ A) (B₀ ∪ B)) w₂) →
      -- `G₀` (Lemma 2.6.3)
      G₀ ≤ G → (∀ v, #(univ.filter (G₀.Adj v ·)) = q) →
      (∀ u v, G.Adj u v → ((u ∈ A₀ ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B₀)) → G₀.Adj u v) →
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => G₀.Adj p.1 p.2) ≤ q →
      Even #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) →
      edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₁ ≤ (D - q) / 2 →
      (D = Fintype.card V / 2 - 1 →
        edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun p => ¬ G₀.Adj p.1 p.2) w₂ ≤
          (D - q) / 2) →
      -- the first application and `J_rob`
      FullSysSpec G G₀ D A A₀ B B₀ Acl₁ Bcl₁ ε₀ L₁ r₁ t w₁ w₂ J₁ →
      D = q + 2 * K₁ ^ 2 * L₁ → Function.Injective idx →
      (∀ c, (idx c).2.2 < t ∧ Jsys c = J₁ (idx c).1 (idx c).2.1 (idx c).2.2) →
      -- `G^rob`
      Grob ≤ G \ G₀ → (∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
      (∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
        (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
        (∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2 * r) →
        ∃ (Tc TA TB : ι → List V) (E : ι → V → V → Prop),
          (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧
            (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧ CycChain (E c) (Tc c)) ∧
          (∀ c, (Jsys c).ℓ = 0 →
            (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧ CycChain (E c) (TA c) ∧
            (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀) ∧ CycChain (E c) (TB c)) ∧
          (∀ c u v, E c u v → E c v u) ∧
          (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
          (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨
            ((G \ G₀).Adj u v ∧ s(u, v) ∈ (Jsys c).edges)) ∧
          (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
          (∀ c u v, (G \ G₀).Adj u v → s(u, v) ∈ (Jsys c).edges → E c u v) ∧
          (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
          (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v)) →
      (∀ v ∈ A ∪ B, #(univ.filter (Grob.Adj v)) +
        #(univ.filter fun u => (G \ G₀).Adj v u ∧ ∃ c, s(v, u) ∈ (Jsys c).edges) + 2 * r =
          2 * Fintype.card ι) →
      -- numbers: the second scheme (Lemma 2.4.2)
      ε₀ ≤ 1 / 2 → 0 < ε → ε₀ ≤ ε →
      4 * (((2 * K' + 1 : ℕ) : ℝ) + 2) * ((2 * K' + 1 : ℕ) : ℝ) ^ 2 * ε₀ ≤
        (ε / (2 * ((2 * K' + 1 : ℕ) : ℝ))) ^ 2 →
      μ / 2 + 3 * ε₀ ≤ ε₂ / 2 →
      (1 - μ) * Fintype.card V / 2 + q + 2 * Fintype.card ι ≤ D →
      -- the second application (Lemmas 2.7.3–2.7.5)
      D = q + 2 * Fintype.card ι + 2 * (2 * K' + 1) ^ 2 * L₂ →
      20 * (q + 2 * Fintype.card ι) ≤ 9 * D →
      8 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * ε₀ ≤ ε ^ 2 →
      10 ^ 9 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 * ε ≤ 1 →
      10 ^ 6 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 ≤ ε₀ * Fintype.card V →
      Fintype.card V ≤ 2 * D + 2 → 5 * D ≤ 3 * Fintype.card V →
      10 ^ 4 * (q + 2 * Fintype.card ι) ≤ Fintype.card V →
      √ε₀ * Fintype.card V + 100 * (ε * Fintype.card V) ≤ r₂ →
      10 ^ 4 * (2 * K' + 1) ^ 2 * (0 + r₂) ≤ Fintype.card V →
      D ≤ 2 * #(A₀ ∪ A) → D ≤ 2 * #(B₀ ∪ B) → r₂ ≤ L₂ →
      -- Lemma 2.6.2
      (4/5 : ℝ) * #A + 2 * (ε₀ * Fintype.card V) + q + 2 * Fintype.card ι ≤ D + 2 * r →
      40 * ((2 * K' + 1) * ((2 * K' + 1) * r₂)) ≤ #A →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ (1/4000 : ℝ)^4 * #A →
      -- Lemma 2.5.4
      (1 - μ₀ - θ) * m₂ + 2 * ((2 * K' + 1) * ((2 * K' + 1) * r₂)) ≤
        ((D : ℝ) + 2 * r - q - 2 * Fintype.card ι - 3 * (ε₀ * Fintype.card V)) /
          ((2 * K' + 1 : ℕ) : ℝ) →
      ((D : ℝ) + 2 * r - q - 2 * Fintype.card ι + ε₀ * Fintype.card V) /
          ((2 * K' + 1 : ℕ) : ℝ) ≤ (1 - μ₀ + θ) * m₂ →
      √ε₀ * Fintype.card V / 2 + #(A₀ ∪ B₀) ≤ Lℓ →
      (2 * K' + 1) * (L₂ - r₂) / K' + 2 * (2 * K' + 1) ≤ r' * (m₂ / Lℓ) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r' : ℕ) : ℝ) / m₂ ≤ (1 / 10240) ^ 2 / 4 →
      (((2 * K' + 1) * (L₂ - r₂) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) ≤
        (1 / 10240) ^ 2 * p * m₂ / 4 →
      ((2 * Lℓ : ℕ) : ℝ) ≤ m₂ / 16 →
      θ + 2 * p + (2 * (((2 * K' + 1) * (L₂ - r₂) / K' + 2 * (2 * K' + 1) : ℕ) : ℝ) + 2) / m₂ ≤
        ρ / 8 →
      ρ ≤ 1 / 8 →
      (((2 * K' + 1) * ((2 * K' + 1) * (L₂ - r₂) / K' + 2) : ℕ) : ℝ) ≤
        (1 - μ₀ - ((K' * r' : ℕ) : ℝ) / m₂ - ρ) * m₂ →
      256 / p ^ 2 ≤ m₂ →
      √ε₀ * Fintype.card V / 2 ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m₂ →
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
  obtain ⟨Ns, hNs⟩ := exists_scheme.{u} (2 * K' + 1) (by omega) ε₀ hε₀
  obtain ⟨Np, hNp⟩ := exists_second_pieces.{u} K' hK' p hp hp1
  refine ⟨max Ns Np, ?_⟩
  intro V _ _ G _ ι _ G₀ Grob D q K K₁ L₁ r₁ t m₂ L₂ r₂ r Lℓ r' ε ε₂ μ θ ρ μ₀ A A₀ B B₀ Acl₁ Bcl₁
    w₁ w₂ J₁ Jsys idx hNn hNm hreg hDn' hF hdvd hAm hΔ hw hw₁ hw₂ hG₀ hG₀q hi hii1 hii2 hiv1
    hiv2 hJ₁ hDL₁ hinj hidx hGrob hGside hH hside hε₀2 hε hε₀ε₁ hhier hμ hμn hDL hpD hε₀ε hε1
    hn hDn hD5 hpn hr₂ htr hSA hSB hrL hdens hqA hsA hlo hhi hLℓ hPr hθ hμ₀ hθr hPε hLm hρ hρ8
    hq hm hlen
  set n := Fintype.card V with hn_def
  set P := Fintype.card ι with hP
  -- the partition
  have hcomp := hF.compl_side
  have hAB := hF.disjoint_A_B
  have hA0 : Disjoint A (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A_A₀, hF.disjoint_A_B₀⟩
  have hB0 : Disjoint B (A₀ ∪ B₀) :=
    disjoint_union_right.mpr ⟨hF.disjoint_A₀_B.symm, hF.disjoint_B_B₀⟩
  have h0 := hF.disjoint_A₀_B₀
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) := by rw [← hcomp]; exact disjoint_compl_right
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ √ε₀ * n := by positivity
    have : (0 : ℝ) < 10 ^ 6 * ((2 * K' + 1 : ℕ) : ℝ) ^ 4 := by positivity
    by_contra h
    push Not at h
    have : ε₀ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε₀.le h
    linarith
  have hr2 : 1 ≤ r₂ := by
    have h1 : (0 : ℝ) < √ε₀ * n := by positivity
    have h2 : (0 : ℝ) ≤ 100 * (ε * n) := by positivity
    have : (0 : ℝ) < r₂ := by linarith
    exact_mod_cast this
  have hA3 : 3 ≤ #A := by
    have : 1 ≤ (2 * K' + 1) * ((2 * K' + 1) * r₂) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hr2)
    omega
  have hB3 : 3 ≤ #B := hF.card_eq ▸ hA3
  -- the systems of `J_rob`
  obtain ⟨htL₁, hJs₁, hloc₁, hdisj₁, hcov₁, hb2₁⟩ := hJ₁
  have hlt₁ : ∀ c, (idx c).2.2 < L₁ := fun c => by have := (hidx c).1; omega
  have hlab : ∀ c, IsExcCover A A₀ B B₀ (Jsys c) ∧
      ((Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B) ∨ (Jsys c).HasNoCross (A₀ ∪ A) (B₀ ∪ B)) ∧
      ∀ q ∈ (Jsys c).paths, Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt := by
    intro c
    rw [(hidx c).2]
    obtain ⟨h1, h2⟩ := hJs₁ _ _ _ (hlt₁ c)
    refine ⟨?_, ?_, h2⟩
    · rcases h1 with ⟨hh, -, -⟩ | ⟨-, hm, -⟩
      · exact hh.toIsExcCover
      · exact hm.toIsExcCover
    · rcases h1 with ⟨-, hb, -⟩ | ⟨-, -, hn'⟩
      · exact Or.inl (hb (hidx c).1).2
      · exact Or.inr hn'
  have hdisjc : ∀ c c', ∀ x ∈ (Jsys c).edges, x ∈ (Jsys c').edges → c = c' := by
    intro c c' x hx hx'
    by_contra hne
    rw [(hidx c).2] at hx
    rw [(hidx c').2] at hx'
    have hne' : ((idx c).1, (idx c).2.1, (idx c).2.2) ≠
        ((idx c').1, (idx c').2.1, (idx c').2.2) :=
      fun h => hne (hinj (by simpa using h))
    exact hdisj₁ _ _ _ _ _ (hlt₁ c) _ (hlt₁ c') hne' x hx hx'
  -- `G₀' = G₀ + G^rob + ⋃ J_rob` and `G₄ = G - G₀'`
  let JG : SimpleGraph V :=
    { Adj := fun u v => (G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges
      symm := ⟨fun u v ⟨h, c, hc⟩ => ⟨h.symm, c, by rw [Sym2.eq_swap]; exact hc⟩⟩
      loopless := ⟨fun u h => (G \ G₀).loopless.irrefl u h.1⟩ }
  obtain ⟨G₀', hG₀'⟩ : ∃ G₀' : SimpleGraph V, ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges) :=
    ⟨G₀ ⊔ Grob ⊔ JG, fun u v => by simp only [SimpleGraph.sup_adj]; exact or_assoc⟩
  have hG₄le : G \ G₀' ≤ G := sdiff_le
  -- degrees of `G₄` (memoir (2.10.12))
  obtain ⟨hdS, hdV⟩ := g4_degree Jsys hST hA0 hB0 hreg hG₀q hG₀ hGrob hGside hG₀'
    (fun c => (hlab c).1) (fun c => (hlab c).2.2) hdisjc (fun c => (hlab c).2.1) hside
  have hdeg4 : ∀ v, (D : ℝ) ≤ ((G \ G₀').degree v : ℝ) + q + 2 * P := by
    intro v
    rw [p4d_degree_eq_card_filter]
    by_cases hv : v ∈ A ∪ B
    · have := hdS v hv
      have h' : (#(univ.filter ((G \ G₀').Adj v)) : ℝ) + q + 2 * P = D + 2 * r := by
        exact_mod_cast this
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    · have hv0 : v ∈ A₀ ∪ B₀ := by
        simp only [mem_union, not_or] at hv ⊢
        rcases hF.cover v with h | h | h | h
        · exact absurd h hv.1
        · exact Or.inl h
        · exact absurd h hv.2
        · exact Or.inr h
      have := hdV v hv0
      have h' : (#(univ.filter ((G \ G₀').Adj v)) : ℝ) + q + 2 * P = D := by
        exact_mod_cast this
      linarith
  have hdegS : ∀ v ∈ A ∪ B, ((G \ G₀').degree v : ℝ) = D + 2 * r - q - 2 * P := by
    intro v hv
    rw [p4d_degree_eq_card_filter]
    have := hdS v hv
    have h' : (#(univ.filter ((G \ G₀').Adj v)) : ℝ) + q + 2 * P = D + 2 * r := by
      exact_mod_cast this
    linarith
  -- Step 5: the scheme of `G₄` (Lemma 2.4.2 with `K₂ = 2K' + 1` clusters)
  have hF4 : IsFramework (G \ G₀') ε₀ (2 * K' + 1) A A₀ B B₀ := (hF.mono hG₄le).of_dvd hdvd
  obtain ⟨Acl₂, Bcl₂, hAcl, hBcl, hKM, -, hS, hdevA, hdevB⟩ :=
    hNs (G \ G₀') A A₀ B B₀ m₂ μ ε ε₂ ((le_max_left _ _).trans hNn) hε₀2 hε hε₀ε₁ hhier hμ
      (fun v => by have := hdeg4 v; linarith) hF4 hAm
  -- Step 6: the second application of Lemmas 2.7.3–2.7.5
  have hG₀reg : ∀ v ∈ A₀ ∪ B₀, G₀.degree v = q := fun v _ => by
    rw [p4d_degree_eq_card_filter]; exact hG₀q v
  obtain ⟨J₂, hJ₂⟩ := exists_second_systems hB1 hST hcomp hA0 hB0 hreg hDn' hSA hSB hΔ hw hw₁
    hw₂ hG₀ hG₀reg hi hii1 hii2 hiv1 hiv2 ⟨htL₁, hJs₁, hloc₁, hdisj₁, hcov₁, hb2₁⟩ hDL₁ Jsys idx
    hinj hidx hGrob hGside hG₀' hAcl hBcl hS hDL hpD (by omega) hε₀ hε hε₀ε hε1 hn hDn hD5 hpn
    hF.cross hr₂ htr
  -- the side degrees of `G₄`
  obtain ⟨hnbA, hnbB⟩ := p4d_nb_side_bounds hF hG₄le
  have hK₂R : (0 : ℝ) < ((2 * K' + 1 : ℕ) : ℝ) := by positivity
  have hcl : ∀ (S : Finset V) (Cl : Fin (2 * K' + 1) → Finset V), S ⊆ A ∪ B →
      (∀ v ∈ S, (((G \ G₀').degree v : ℝ) - 2 * (ε₀ * n) ≤ neighboursIn (G \ G₀') S v ∧
        neighboursIn (G \ G₀') S v ≤ (G \ G₀').degree v)) →
      (∀ v i, |(neighboursIn (G \ G₀') (Cl i) v : ℝ) -
        neighboursIn (G \ G₀') S v / ((2 * K' + 1 : ℕ) : ℝ)| ≤
          ε₀ * n / ((2 * K' + 1 : ℕ) : ℝ)) →
      ∀ v ∈ S, ∀ b,
        (1 - μ₀ - θ) * m₂ + 2 * ((2 * K' + 1) * ((2 * K' + 1) * r₂)) ≤
          (#((Cl b).filter ((G \ G₀').Adj v ·)) : ℝ) ∧
        (#((Cl b).filter ((G \ G₀').Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m₂ := by
    intro S Cl hSAB hnb hdev v hv b
    have hdv := hdev v b
    rw [abs_le] at hdv
    obtain ⟨hb1, hb2⟩ := hnb v hv
    have hb2' : (neighboursIn (G \ G₀') S v : ℝ) ≤ (G \ G₀').degree v := by exact_mod_cast hb2
    have hd := hdegS v (hSAB hv)
    rw [← p4d_neighboursIn_eq_card_filter]
    have e1 : ((D : ℝ) + 2 * r - q - 2 * P - 2 * (ε₀ * n)) / ((2 * K' + 1 : ℕ) : ℝ) ≤
        (neighboursIn (G \ G₀') S v : ℝ) / ((2 * K' + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK₂R.le
    have e2 : (neighboursIn (G \ G₀') S v : ℝ) / ((2 * K' + 1 : ℕ) : ℝ) ≤
        ((D : ℝ) + 2 * r - q - 2 * P) / ((2 * K' + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK₂R.le
    have e3 : ((D : ℝ) + 2 * r - q - 2 * P - 3 * (ε₀ * n)) / ((2 * K' + 1 : ℕ) : ℝ) =
        ((D : ℝ) + 2 * r - q - 2 * P - 2 * (ε₀ * n)) / ((2 * K' + 1 : ℕ) : ℝ) -
          ε₀ * n / ((2 * K' + 1 : ℕ) : ℝ) := by ring
    have e4 : ((D : ℝ) + 2 * r - q - 2 * P + ε₀ * n) / ((2 * K' + 1 : ℕ) : ℝ) =
        ((D : ℝ) + 2 * r - q - 2 * P) / ((2 * K' + 1 : ℕ) : ℝ) +
          ε₀ * n / ((2 * K' + 1 : ℕ) : ℝ) := by ring
    constructor <;> linarith
  have hclA := hcl A Acl₂ subset_union_left hnbA hdevA
  have hclB := hcl B Bcl₂ subset_union_right hnbB hdevB
  have hAclA : ∀ a, Acl₂ a ⊆ A := fun a v hv => by
    rw [← hAcl]; exact mem_clusterUnion.mpr ⟨a, hv⟩
  have hBclB : ∀ a, Bcl₂ a ⊆ B := fun a v hv => by
    rw [← hBcl]; exact mem_clusterUnion.mpr ⟨a, hv⟩
  have hdA : ∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter ((G \ G₀').Adj v ·)) := by
    intro v hv
    rw [← p4d_neighboursIn_eq_card_filter]
    have := (hnbA v hv).1
    rw [hdegS v (mem_union_left _ hv)] at this
    linarith
  have hAB' : (#A : ℝ) = #B := by exact_mod_cast hF.card_eq
  have hdB : ∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter ((G \ G₀').Adj v ·)) := by
    intro v hv
    rw [← p4d_neighboursIn_eq_card_filter]
    have := (hnbB v hv).1
    rw [hdegS v (mem_union_right _ hv)] at this
    linarith
  -- Steps 6–7: the cycles of the second application
  obtain ⟨ham, T₂, TA₂, TB₂, E₂, hT₂, hTAB₂, hEh₂, hEm₂, hEs₂, hEG₂, hEd₂, hEc₂, hmes₂, hcr₂⟩ :=
    hNp G G₀' (G \ G₀') D A A₀ B B₀ Acl₂ Bcl₂ m₂ L₂ r₂ Lℓ r' ε₀ θ ρ μ₀ w₁ w₂ J₂
      ((le_max_right _ _).trans hNm) hKM hAcl hBcl (fun u v => SimpleGraph.sdiff_adj _ _ _ _) hJ₂
      hrL (fun v hv => by convert hdA v hv) (fun v hv => by convert hdB v hv) hqA
      (hF.card_eq ▸ hqA) hsA (by rw [← hAB']; exact hsA)
      (fun a b _ v hv => by convert hclA v (hAclA a hv) b)
      (fun a b _ v hv => by convert hclB v (hBclB a hv) b)
      hLℓ hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm hlen
  -- the labels: `ℓ ∈ {0, 1}`, matching systems only if `e < D`, two crossings if `e < D`
  have hJb : ∀ c, ((Jsys c).ℓ = 1 ∧ (#(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D →
      (Jsys c).HasTwoCross (A₀ ∪ A) (B₀ ∪ B))) ∨
      ((Jsys c).ℓ = 0 ∧ #(pairs G (A₀ ∪ A) (B₀ ∪ B)) < D) := by
    intro c
    rw [(hidx c).2]
    rcases (hJs₁ _ _ _ (hlt₁ c)).1 with ⟨-, hb, hcr⟩ | ⟨he, hm, -⟩
    · exact Or.inl ⟨((hb (hidx c).1).1), hcr⟩
    · exact Or.inr ⟨hm.no_ab, he⟩
  -- Step 8
  have hcard2 : Fintype.card ((Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin r₂) ⊕
      (Fin (2 * K' + 1) × Fin (2 * K' + 1) × Fin (L₂ - r₂))) = (2 * K' + 1) ^ 2 * L₂ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : L₂ = r₂ + (L₂ - r₂) := by omega
    conv_rhs => rw [this]
    ring
  refine p4d_step8 G G₀ (G \ G₀) Grob G₀' (G \ G₀') Jsys hAB hA0 hB0 h0 hF.cover hA3 hB3
    (fun u v => SimpleGraph.sdiff_adj _ _ _ _) hG₀' (fun u v => SimpleGraph.sdiff_adj _ _ _ _)
    (fun u v h => hGrob h) (fun v hv => ?_) hH
    (fun c => (hJb c).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hGside ham T₂ TA₂ TB₂
    E₂ hT₂ hTAB₂ hEh₂ hEm₂ hEs₂ hEG₂ hEd₂ hEc₂
    (fun c h0' => (hJb c).elim (fun h => absurd (h.1 ▸ h0') (by omega)) (fun h => h.2)) hmes₂
    (fun hD => ?_)
    (fun hD c h1 => (hJb c).elim (fun h => h.2 hD) (fun h => absurd (h.1 ▸ h1) (by omega)))
    hcr₂
  · rw [hcard2]
    have := hdS v hv
    have e : 2 * ((2 * K' + 1) ^ 2 * L₂) = 2 * (2 * K' + 1) ^ 2 * L₂ := by ring
    have h' : #(univ.filter ((G \ G₀').Adj v)) = 2 * ((2 * K' + 1) ^ 2 * L₂) + 2 * r := by
      omega
    convert h'
  · have hAne : (A₀ ∪ A).Nonempty := by
      obtain ⟨x, hx⟩ : A.Nonempty := card_pos.mp (by omega)
      exact ⟨x, mem_union_right _ hx⟩
    have hBne : (A₀ ∪ A)ᶜ.Nonempty := by
      rw [hcomp]
      obtain ⟨x, hx⟩ : B.Nonempty := card_pos.mp (by omega)
      exact ⟨x, mem_union_right _ hx⟩
    have := p4d_even_sides_of_cut_lt G hreg hDn' hAne hBne (by rw [hcomp]; exact hD)
    rw [hcomp] at this
    exact this

end CKLOT
