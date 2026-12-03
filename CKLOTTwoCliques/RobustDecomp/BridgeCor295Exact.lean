/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.CorSide
public import CKLOTTwoCliques.RobustDecomp.CorPackage
public import CKLOTTwoCliques.TwoCliques.ApproxDecomp
public import CKLOTTwoCliques.TwoCliques.BridgeGlueDegree
public import CKLOTTwoCliques.RobustDecomp.GrobDegree

@[expose] public section

/-!
# Corollary 2.9.5 (mixed) with exact cycle edges

`corollary_2_9_5_mixed_exact`: `corollary_2_9_5_mixed` together with the exactness of the edge
relations: for a Hamilton label `E c` is exactly the cycle adjacency of `Tc c`, for a matching
label exactly the union of the cycle adjacencies of `TA c` and `TB c` (`CycAdj`). The step
relation of the gluing has degree at most two at every vertex (`card_glue_nbrs_le`), so it
coincides with the cycle adjacency of the glued cycles (`rel_iff_cycAdj_of_deg`); no degree
hypothesis on `H + Grob + ⋃ J` is needed.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

set_option maxHeartbeats 16000000 in
/-- **Corollary 2.9.5** of the CKLOT memoir (undirected, both sides), for a mixed family of
Hamilton (`ℓ = 1`) and matching exceptional systems, with exact cycle edges and the degree bound of the reserve graph
(CKLOT Cor. 2.9.5 (i), (ii)(a); the padding term: one row pair per label at every vertex). -/
theorem corollary_2_9_5_mixed_exact_deg (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max → d₁ < d →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (Jn : ℕ) (ξ : ℝ), 0 < Jn → 0 < ξ → ξ ≤ ξMax →
    ∃ d₃ : ℝ, 0 < d₃ ∧
    ∀ (δ ε ν τ₀ γ : ℝ), 0 < ν → ε+ν ≤ τ₀ → 0 < ε → ε ≤ 1 → 16*τ₀ ≤ γ → γ ≤ 1 → 2*ε < d →
      ν ≤ (d-2*ε)*τ₀ → γ ≤ d-2*ε → 2*δ ≤ ε →
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {T n f j jP g q m mWalk mStyle r₂ r₃ r : ℕ} (A A₀ B B₀ : Finset V)
      (Jsys : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → ExcSys V)
      (DA : Digraph A) (DB : Digraph B) (XA : Fin n → Finset A) (XB : Fin n → Finset B)
      (cellA : Fin (q/f) × Fin (f*j) → Finset A) (cellB : Fin (q/f) × Fin (f*j) → Finset B)
      (Rc : Fin f → Digraph (Fin j)) (Rp : Fin 7 → Digraph (Fin jP))
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ)
      (rowsA : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → A × A)
      (rowsB : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → B × B),
      RobustNumHyp d d₁ d₃ ξ δ ε Jn N (T := T) (n := n) (g := g) (q := q) (m := m)
        (mWalk := mWalk) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) Rc Rp eC eP endpointCap
        routeCap ε₀ a η →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) DA XA cellA hi hiP hj hjP rowsA →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) DB XB cellB hi hiP hj hjP rowsB →
      -- the partition and the exceptional systems
      Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) → Disjoint A₀ B₀ →
      (∀ c, (IsExcCover A A₀ B B₀ (Jsys c) ∧ (Jsys c).ℓ = 1) ∨ IsMES A A₀ B B₀ (Jsys c)) →
      (∀ c, ∀ p ∈ (Jsys c).paths, Link G.Adj p.src p.inner p.tgt) →
      (∀ c c', ∀ e ∈ (Jsys c).edges, e ∈ (Jsys c').edges → c = c') →
      -- the oriented sides
      (∀ x y, DA.Adj x y → G.Adj x y) → (∀ x y, ¬ (DA.Adj x y ∧ DA.Adj y x)) →
      (∀ x y, DB.Adj x y → G.Adj x y) → (∀ x y, ¬ (DB.Adj x y ∧ DB.Adj y x)) →
      -- the fictive arcs are pairs of the rows
      (∀ c i, ∃ k, ((rowsA c k).1 : V) = ((Jsys c).starA i).1 ∧
        ((rowsA c k).2 : V) = ((Jsys c).starA i).2) →
      (∀ c i, ∃ k, ((rowsB c k).1 : V) = ((Jsys c).starB i).1 ∧
        ((rowsB c k).2 : V) = ((Jsys c).starB i).2) →
      -- the padding pairs: real edges outside the oriented sides, distinct
      (∀ c k, (¬ ∃ i, ((Jsys c).starA i).1 = (rowsA c k).1) →
        G.Adj (rowsA c k).1 (rowsA c k).2 ∧
        ¬ DA.Adj (rowsA c k).1 (rowsA c k).2 ∧ ¬ DA.Adj (rowsA c k).2 (rowsA c k).1) →
      (∀ c k, (¬ ∃ i, ((Jsys c).starB i).1 = (rowsB c k).1) →
        G.Adj (rowsB c k).1 (rowsB c k).2 ∧
        ¬ DB.Adj (rowsB c k).1 (rowsB c k).2 ∧ ¬ DB.Adj (rowsB c k).2 (rowsB c k).1) →
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starA i).1 = (rowsA c k).1) →
        (¬ ∃ i, ((Jsys c').starA i).1 = (rowsA c' k').1) →
        s((rowsA c k).1,(rowsA c k).2) = s((rowsA c' k').1,(rowsA c' k').2) → c = c' ∧ k = k') →
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starB i).1 = (rowsB c k).1) →
        (¬ ∃ i, ((Jsys c').starB i).1 = (rowsB c' k').1) →
        s((rowsB c k).1,(rowsB c k).2) = s((rowsB c' k').1,(rowsB c' k').2) → c = c' ∧ k = k') →
      ∃ Grob : SimpleGraph V, Grob ≤ G ∧
        (∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) ∧
        (∀ v, #((univ : Finset V).filter (Grob.Adj v)) ≤
          2*(⌊d₁*(m:ℝ)⌋₊+r₂+r₃+6*parityRounds d₁ m r₂ r r₃ q) +
            Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q))) ∧
        ∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
          (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
          (∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2*r) →
          ∃ (Tc TA TB : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → List V)
            (E : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → V → V → Prop),
            (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧ (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
              CycChain (E c) (Tc c)) ∧
            (∀ c, (Jsys c).ℓ = 0 →
              (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧ CycChain (E c) (TA c) ∧
              (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀) ∧ CycChain (E c) (TB c)) ∧
            (∀ c u v, E c u v → E c v u) ∧
            (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
            (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨ (G.Adj u v ∧ s(u,v) ∈ (Jsys c).edges)) ∧
            (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
            (∀ c u v, G.Adj u v → s(u,v) ∈ (Jsys c).edges → E c u v) ∧
            (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
            (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v) := by
  obtain ⟨d₁Max,hd₁Max,h1⟩ := robust_side_deg.{u} d hd hd₁
  refine ⟨d₁Max,hd₁Max,?_⟩
  intro d₁ hd₁0 hd₁M hd₁d
  obtain ⟨ξMax,hξMax,h2⟩ := h1 d₁ hd₁0 hd₁M hd₁d
  refine ⟨ξMax,hξMax,?_⟩
  intro Jn ξ hJ hξ hξM
  obtain ⟨d₃,hd₃,h3⟩ := h2 Jn ξ hJ hξ hξM
  refine ⟨d₃,hd₃,?_⟩
  intro δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε hCost hDegrees hTol
  obtain ⟨N,h4⟩ := h3 δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro V _ _ G T n f j jP g q m mWalk mStyle r₂ r₃ r A A₀ B B₀ Jsys DA DB XA XB cellA cellB Rc Rp
    hi hiP hj hjP eC eP endpointCap routeCap ε₀ a η rowsA rowsB hN hSA hSB hAB hA0 hB0 h0 hJ hlink
    hJdisj hDAG hDAanti hDBG hDBanti hfA hfB hpA hpB hpuA hpuB
  obtain ⟨RobA,hRobA,hdegA,hRA⟩ := h4 DA XA cellA Rc Rp hi hiP hj hjP eC eP endpointCap routeCap
    ε₀ a η rowsA hN hSA
  obtain ⟨RobB,hRobB,hdegB,hRB⟩ := h4 DB XB cellB Rc Rp hi hiP hj hjP eC eP endpointCap routeCap
    ε₀ a η rowsB hN hSB
  have hcard : Fintype.card (PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) =
      r*(f*n)+parityRounds d₁ m r₂ r r₃ q*7 := by
    have hqf := hN.qf
    have hce := hN.chordEq
    simp only [PieceLabel,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [hqf,hce]
    ring
  -- the reserve graph: the two reserves and the padding edges
  let fictA (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V) : Prop :=
    ∃ i, ((Jsys c).starA i).1 = u
  let fictB (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V) : Prop :=
    ∃ i, ((Jsys c).starB i).1 = u
  let RG : V → V → Prop := fun u v =>
    (∃ (hu : u ∈ A) (hv : v ∈ A), RobA.Adj ⟨u,hu⟩ ⟨v,hv⟩) ∨
    (∃ (hu : u ∈ B) (hv : v ∈ B), RobB.Adj ⟨u,hu⟩ ⟨v,hv⟩) ∨
    (∃ c k, ¬ fictA c (rowsA c k).1 ∧ ((rowsA c k).1 : V) = u ∧ ((rowsA c k).2 : V) = v) ∨
    (∃ c k, ¬ fictB c (rowsB c k).1 ∧ ((rowsB c k).1 : V) = u ∧ ((rowsB c k).2 : V) = v)
  have hRGG (u v : V) (h : RG u v) : G.Adj u v := by
    rcases h with ⟨hu,hv,h⟩ | ⟨hu,hv,h⟩ | ⟨c,k,hk,rfl,rfl⟩ | ⟨c,k,hk,rfl,rfl⟩
    · exact hDAG _ _ (hRobA h)
    · exact hDBG _ _ (hRobB h)
    · exact (hpA c k hk).1
    · exact (hpB c k hk).1
  have hRGside (u v : V) (h : RG u v) : (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
    rcases h with ⟨hu,hv,h⟩ | ⟨hu,hv,h⟩ | ⟨c,k,hk,rfl,rfl⟩ | ⟨c,k,hk,rfl,rfl⟩
    · exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨hu,hv⟩
    · exact Or.inl ⟨(rowsA c k).1.2,(rowsA c k).2.2⟩
    · exact Or.inr ⟨(rowsB c k).1.2,(rowsB c k).2.2⟩
  let Grob := SimpleGraph.fromRel RG
  have hGrobOf (u v : V) (h : RG u v) : Grob.Adj u v :=
    (SimpleGraph.fromRel_adj _ _ _).mpr ⟨(hRGG u v h).ne,Or.inl h⟩
  have hGrob (u v : V) (h : Grob.Adj u v) : RG u v ∨ RG v u :=
    ((SimpleGraph.fromRel_adj _ _ _).mp h).2
  refine ⟨Grob,?_,?_,?_,?_⟩
  · intro u v h
    rcases hGrob u v h with h | h
    · exact hRGG u v h
    · exact (hRGG v u h).symm
  · intro u v h
    rcases hGrob u v h with h | h
    · exact hRGside u v h
    · rcases hRGside v u h with h | h
      · exact Or.inl ⟨h.2,h.1⟩
      · exact Or.inr ⟨h.2,h.1⟩
  · intro v
    refine le_trans (card_le_card ?_) (grob_nbrs_le A B hAB RobA RobB rowsA rowsB
      (fun c k => ¬ fictA c (rowsA c k).1) (fun c k => ¬ fictB c (rowsB c k).1) _ hdegA hdegB
      hSA.ends hSB.ends hSA.diff hSB.diff v)
    intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw ⊢
    exact hGrob v w hw
  intro H hHside hHGrob hHdeg
  have hHA (u : V) (hu : u ∈ A) (v : V) (h : H.Adj u v) : v ∈ A := by
    rcases hHside u v h with h | h
    · exact h.2
    · exact absurd h.1 (disjoint_left.mp hAB hu)
  have hHB (u : V) (hu : u ∈ B) (v : V) (h : H.Adj u v) : v ∈ B := by
    rcases hHside u v h with h | h
    · exact absurd h.1 (disjoint_left.mp hAB.symm hu)
    · exact h.2
  -- the two sides
  obtain ⟨σA,hA1,hA2,hAD1,hAD2,hAcls,hAcovH,hAcovR⟩ := side_cycles_package A DA RobA rowsA fictA H
    hcard hRobA hDAanti hRA
    (fun c x hx => by
      obtain ⟨i,hi⟩ := hx
      obtain ⟨k,hk1,-⟩ := hfA c i
      exact ⟨k,Subtype.ext (hk1.trans hi)⟩)
    hSA.diff (fun c k hk => (hpA c k hk).2) hpuA hHA
    (fun v hv => hHdeg v (mem_union_left _ hv))
    (fun x y h hr => hHGrob x y h (hGrobOf _ _ (Or.inl ⟨x.2,y.2,hr⟩)))
    (fun c k hk h => hHGrob _ _ h (hGrobOf _ _ (Or.inr (Or.inr (Or.inl ⟨c,k,hk,rfl,rfl⟩)))))
  obtain ⟨σB,hB1,hB2,hBD1,hBD2,hBcls,hBcovH,hBcovR⟩ := side_cycles_package B DB RobB rowsB fictB H
    hcard hRobB hDBanti hRB
    (fun c x hx => by
      obtain ⟨i,hi⟩ := hx
      obtain ⟨k,hk1,-⟩ := hfB c i
      exact ⟨k,Subtype.ext (hk1.trans hi)⟩)
    hSB.diff (fun c k hk => (hpB c k hk).2) hpuB hHB
    (fun v hv => hHdeg v (mem_union_right _ hv))
    (fun x y h hr => hHGrob x y h (hGrobOf _ _ (Or.inr (Or.inl ⟨x.2,y.2,hr⟩))))
    (fun c k hk h => hHGrob _ _ h (hGrobOf _ _ (Or.inr (Or.inr (Or.inr ⟨c,k,hk,rfl,rfl⟩)))))
  -- gluing the two sides along every exceptional system
  have hEC : ∀ c, IsExcCover A A₀ B B₀ (Jsys c) := fun c =>
    (hJ c).elim (fun h => h.1) (fun h => h.toIsExcCover)
  have hSA' := fun c j => (ExcSys.starA_mem (hEC c) j).1
  have hSB' := fun c j => (ExcSys.starB_mem (hEC c) j).1
  have hsepA := fun c => (hJ c).elim (fun h => ExcSys.starA_sep (Jsys c) h.1.nodup h.2)
    (fun h => ExcSys.starA_sep_zero (Jsys c) h.nodup h.no_ab)
  have hsepB := fun c => (hJ c).elim (fun h => ExcSys.starB_sep (Jsys c) h.1.nodup h.2)
    (fun h => ExcSys.starB_sep_zero (Jsys c) h.nodup h.no_ab)
  have hmpos : 0 < n*m := Nat.mul_pos (by have := hN.n210; omega) (by have := hN.lossP; omega)
  have hAne : A.Nonempty := by
    have hc : #A = n*m := by rw [← Fintype.card_coe A]; exact hSA.card
    exact Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := by
    have hc : #B = n*m := by rw [← Fintype.card_coe B]; exact hSB.card
    exact Finset.card_pos.mp (by omega)
  have hMA (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (i : Fin ((Jsys c).ℓ + (Jsys c).na)) :
      (σA c ⟨_,(hSA' c i).1⟩ : V) = ((Jsys c).starA i).2 := by
    obtain ⟨k,hk1,hk2⟩ := hfA c i
    have h : (⟨_,(hSA' c i).1⟩ : A) = (rowsA c k).1 := Subtype.ext hk1.symm
    rw [h,hA2]
    exact hk2
  have hMB (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (i : Fin ((Jsys c).ℓ + (Jsys c).nb)) :
      (σB c ⟨_,(hSB' c i).1⟩ : V) = ((Jsys c).starB i).2 := by
    obtain ⟨k,hk1,hk2⟩ := hfB c i
    have h : (⟨_,(hSB' c i).1⟩ : B) = (rowsB c k).1 := Subtype.ext hk1.symm
    rw [h,hB2]
    exact hk2
  have hinjA (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) :
      Function.Injective fun i => ((Jsys c).starA i).1 := fun i i' h => by
    by_contra hne
    exact ((hsepA c).1 i i' hne).1 h
  have hinjB (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) :
      Function.Injective fun i => ((Jsys c).starB i).1 := fun i i' h => by
    by_contra hne
    exact ((hsepB c).1 i i' hne).1 h
  let Rj (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u v : V) : Prop :=
    G.Adj u v ∧ s(u,v) ∈ (Jsys c).edges
  have hRjs (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (a b : V) (h : Rj c a b) :
      Rj c b a := ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩
  have hlinkJ (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) :
      ∀ p ∈ (Jsys c).paths, Link (Rj c) p.src p.inner p.tgt := by
    intro p hp
    have h := isChain_and_mem_pathEdges (hlink c p hp)
    exact h.imp fun u v huv => ⟨huv.1,ExcSys.mem_edges.mpr ⟨p,hp,huv.2⟩⟩
  let Rel (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u v : V) : Prop :=
    (∃ hu : u ∈ A, (σA c ⟨u, hu⟩ : V) = v ∧ ∀ j, ((Jsys c).starA j).1 ≠ u) ∨
    (∃ hv : v ∈ A, (σA c ⟨v, hv⟩ : V) = u ∧ ∀ j, ((Jsys c).starA j).1 ≠ v) ∨
    (∃ hu : u ∈ B, (σB c ⟨u, hu⟩ : V) = v ∧ ∀ j, ((Jsys c).starB j).1 ≠ u) ∨
    (∃ hv : v ∈ B, (σB c ⟨v, hv⟩ : V) = u ∧ ∀ j, ((Jsys c).starB j).1 ≠ v) ∨ Rj c u v
  have hglue : ∀ c, ∃ T TA TB : List V,
      ((Jsys c).ℓ = 1 → T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧ CycChain (Rel c) T) ∧
      ((Jsys c).ℓ = 0 → TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧ CycChain (Rel c) TA ∧
        TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀) ∧ CycChain (Rel c) TB) := by
    intro c
    rcases hJ c with h | h
    · obtain ⟨T, h1, h2, h3⟩ := exists_ham_of_side_cycles hAB hA0 hB0 (Jsys c) h.1 h.2
        (hRjs c) (hlinkJ c) (σA c) (hA1 c) (hSA' c) (hMA c) (hinjA c) (σB c) (hB1 c) (hSB' c)
        (hMB c) (hinjB c)
      refine ⟨T, [], [], fun _ => ⟨h1, h2, h3⟩, fun h0' => ?_⟩
      have := h.2
      omega
    · obtain ⟨TA, TB, h1, h2, h3, h4, h5, h6⟩ := exists_two_cycles_of_side_cycles hA0 hB0 h0
        (Jsys c) h (hlinkJ c) (σA c) (hA1 c) hAne (hSA' c) (hMA c) (hinjA c) (σB c) (hB1 c)
        hBne (hSB' c) (hMB c) (hinjB c)
      refine ⟨[], TA, TB, fun h1' => ?_, fun _ => ⟨h1, h2, h5, h3, h4, h6⟩⟩
      have := h.no_ab
      omega
  choose Tc TA TB hT using hglue
  let AR (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u v : V) : Prop :=
    ∃ hu : u ∈ A, (σA c ⟨u,hu⟩ : V) = v ∧ ∀ i, ((Jsys c).starA i).1 ≠ u
  let BR (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u v : V) : Prop :=
    ∃ hu : u ∈ B, (σB c ⟨u,hu⟩ : V) = v ∧ ∀ i, ((Jsys c).starB i).1 ≠ u
  have hnfA (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V)
      (h : ∀ i, ((Jsys c).starA i).1 ≠ u) : ¬ fictA c u := fun ⟨i,hi⟩ => h i hi
  have hnfB (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V)
      (h : ∀ i, ((Jsys c).starB i).1 ≠ u) : ¬ fictB c u := fun ⟨i,hi⟩ => h i hi
  have hfnA (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V)
      (h : ¬ fictA c u) : ∀ i, ((Jsys c).starA i).1 ≠ u := fun i hi => h ⟨i,hi⟩
  have hfnB (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u : V)
      (h : ¬ fictB c u) : ∀ i, ((Jsys c).starB i).1 ≠ u := fun i hi => h ⟨i,hi⟩
  have hAm : ∀ c u v, AR c u v ∨ AR c v u → u ∈ A ∧ v ∈ A := by
    rintro c u v (⟨hu,hτ,-⟩ | ⟨hv,hτ,-⟩)
    · exact ⟨hu,by rw [←hτ]; exact (σA c ⟨u,hu⟩).2⟩
    · exact ⟨by rw [←hτ]; exact (σA c ⟨v,hv⟩).2,hv⟩
  have hBm : ∀ c u v, BR c u v ∨ BR c v u → u ∈ B ∧ v ∈ B := by
    rintro c u v (⟨hu,hτ,-⟩ | ⟨hv,hτ,-⟩)
    · exact ⟨hu,by rw [←hτ]; exact (σB c ⟨u,hu⟩).2⟩
    · exact ⟨by rw [←hτ]; exact (σB c ⟨v,hv⟩).2,hv⟩
  have hAA : ∀ c c' u v, c ≠ c' → AR c u v → ¬ AR c' u v ∧ ¬ AR c' v u := by
    rintro c c' u v hcc ⟨hu,hτ,hnt⟩
    have hv : v ∈ A := by rw [←hτ]; exact (σA c ⟨u,hu⟩).2
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨hu',hτ',hnt'⟩ := h
      exact hcc (hAD1 c c' ⟨u,hu⟩ ⟨v,hv⟩ (hnfA c u hnt) (Subtype.ext hτ) (hnfA c' u hnt')
        (Subtype.ext hτ'))
    · obtain ⟨hv',hτ',hnt'⟩ := h
      exact hAD2 c c' ⟨u,hu⟩ ⟨v,hv⟩ (hnfA c u hnt) (Subtype.ext hτ) (hnfA c' v hnt')
        (Subtype.ext hτ')
  have hBB : ∀ c c' u v, c ≠ c' → BR c u v → ¬ BR c' u v ∧ ¬ BR c' v u := by
    rintro c c' u v hcc ⟨hu,hτ,hnt⟩
    have hv : v ∈ B := by rw [←hτ]; exact (σB c ⟨u,hu⟩).2
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨hu',hτ',hnt'⟩ := h
      exact hcc (hBD1 c c' ⟨u,hu⟩ ⟨v,hv⟩ (hnfB c u hnt) (Subtype.ext hτ) (hnfB c' u hnt')
        (Subtype.ext hτ'))
    · obtain ⟨hv',hτ',hnt'⟩ := h
      exact hBD2 c c' ⟨u,hu⟩ ⟨v,hv⟩ (hnfB c u hnt) (Subtype.ext hτ) (hnfB c' v hnt')
        (Subtype.ext hτ')
  have hJm : ∀ c u v, Rj c u v → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := fun c u v h =>
    ExcSys.not_both_of_mem_edges (hEC c) hAB hA0 hB0 h.2
  -- the steps are edges of `H`, of `Grob`
  have hARcls : ∀ c u v, AR c u v → H.Adj u v ∨ Grob.Adj u v := by
    rintro c u v ⟨hu,hτ,hnt⟩
    have hv : v ∈ A := by rw [←hτ]; exact (σA c ⟨u,hu⟩).2
    rcases hAcls c ⟨u,hu⟩ ⟨v,hv⟩ (hnfA c u hnt) (Subtype.ext hτ) with h | h | ⟨k,hk,hrow⟩
    · exact Or.inl h
    · exact Or.inr (hGrobOf _ _ (Or.inl ⟨hu,hv,h⟩))
    · refine Or.inr (hGrobOf _ _ (Or.inr (Or.inr (Or.inl ⟨c,k,hk,?_,?_⟩))))
      · rw [hrow]
      · rw [hrow]
  have hBRcls : ∀ c u v, BR c u v → H.Adj u v ∨ Grob.Adj u v := by
    rintro c u v ⟨hu,hτ,hnt⟩
    have hv : v ∈ B := by rw [←hτ]; exact (σB c ⟨u,hu⟩).2
    rcases hBcls c ⟨u,hu⟩ ⟨v,hv⟩ (hnfB c u hnt) (Subtype.ext hτ) with h | h | ⟨k,hk,hrow⟩
    · exact Or.inl h
    · exact Or.inr (hGrobOf _ _ (Or.inr (Or.inl ⟨hu,hv,h⟩)))
    · refine Or.inr (hGrobOf _ _ (Or.inr (Or.inr (Or.inr ⟨c,k,hk,?_,?_⟩))))
      · rw [hrow]
      · rw [hrow]
  have hsymm (u v : V) (h : H.Adj u v ∨ Grob.Adj u v) : H.Adj v u ∨ Grob.Adj v u :=
    h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  -- the edges of `Grob` and `H` are steps
  have hRGcov (u v : V) (h : RG u v) : ∃ c, AR c u v ∨ BR c u v := by
    rcases h with ⟨hu,hv,h⟩ | ⟨hu,hv,h⟩ | ⟨c,k,hk,rfl,rfl⟩ | ⟨c,k,hk,rfl,rfl⟩
    · obtain ⟨c,hc,hcy⟩ := hAcovR ⟨u,hu⟩ ⟨v,hv⟩ h
      exact ⟨c,Or.inl ⟨hu,congrArg Subtype.val hcy,hfnA c u hc⟩⟩
    · obtain ⟨c,hc,hcy⟩ := hBcovR ⟨u,hu⟩ ⟨v,hv⟩ h
      exact ⟨c,Or.inr ⟨hu,congrArg Subtype.val hcy,hfnB c u hc⟩⟩
    · exact ⟨c,Or.inl ⟨(rowsA c k).1.2,congrArg Subtype.val (hA2 c k),hfnA c _ hk⟩⟩
    · exact ⟨c,Or.inr ⟨(rowsB c k).1.2,congrArg Subtype.val (hB2 c k),hfnB c _ hk⟩⟩
  let E (c : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)) (u v : V) : Prop :=
    AR c u v ∨ AR c v u ∨ BR c u v ∨ BR c v u ∨ Rj c u v
  have hEsym : ∀ c u v, E c u v → E c v u := by
    rintro c u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs c u v h))))
  have hEdeg : ∀ c x,
      #(@Finset.filter V (E c x) (fun a => Classical.propDecidable (E c x a)) univ) ≤ 2 :=
    fun c x => by
      convert card_glue_nbrs_le hAB hA0 hB0 (Jsys c) (hEC c) (Rj := Rj c) (fun u v h => h.2)
        (σA c) (hSA' c) (hMA c) (σB c) (hSB' c) (hMB c) x
  have hEW : ∀ c u v, E c u v → u ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    rintro c u v (h | h | h | h | h)
    · exact mem_union_left _ (mem_union_left _ (hAm c u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_left _ (hAm c u v (Or.inr h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm c u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm c u v (Or.inr h)).1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      exact (hEC c).mem_of_mem_toList hq (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _))
  have hm0 : 0 < m := by have := hN.lossP; omega
  have hnm : 3 ≤ n*m := le_trans (by have := hN.n210; omega) (Nat.le_mul_of_pos_right n hm0)
  have hAcard : 3 ≤ #A := by
    have hc : #A = n*m := by rw [← Fintype.card_coe A]; exact hSA.card
    omega
  have hBcard : 3 ≤ #B := by
    have hc : #B = n*m := by rw [← Fintype.card_coe B]; exact hSB.card
    omega
  refine ⟨Tc,TA,TB,E,fun c h1 => (hT c).1 h1,fun c h0' => (hT c).2 h0',?_,?_,?_,?_,?_,?_,?_⟩
  · rintro c u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs c u v h))))
  · intro s t u v hst h1 h2
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2
    all_goals first
      | exact (hAA s t u v hst h1).1 h2
      | exact (hAA s t u v hst h1).2 h2
      | exact (hAA s t v u hst h1).1 h2
      | exact (hAA s t v u hst h1).2 h2
      | exact (hBB s t u v hst h1).1 h2
      | exact (hBB s t u v hst h1).2 h2
      | exact (hBB s t v u hst h1).1 h2
      | exact (hBB s t v u hst h1).2 h2
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inr h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inr h1)).1
      | exact (hJm t u v h2).1 (hAm s u v (Or.inl h1))
      | exact (hJm t u v h2).1 (hAm s u v (Or.inr h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inl h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inr h1))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inl h2))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inr h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inl h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inr h2))
      | exact hst (hJdisj s t _ h1.2 h2.2)
  · rintro c u v (h | h | h | h | h)
    · exact (hARcls c u v h).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact (hsymm v u (hARcls c v u h)).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact (hBRcls c u v h).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact (hsymm v u (hBRcls c v u h)).elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr h)
  · rintro u v (h | h)
    · rcases hHside u v h with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · obtain ⟨c,hc | hc⟩ := hAcovH ⟨u,hu⟩ ⟨v,hv⟩ h
        · exact ⟨c,Or.inl ⟨hu,congrArg Subtype.val hc.2,hfnA c u hc.1⟩⟩
        · exact ⟨c,Or.inr (Or.inl ⟨hv,congrArg Subtype.val hc.2,hfnA c v hc.1⟩)⟩
      · obtain ⟨c,hc | hc⟩ := hBcovH ⟨u,hu⟩ ⟨v,hv⟩ h
        · exact ⟨c,Or.inr (Or.inr (Or.inl ⟨hu,congrArg Subtype.val hc.2,hfnB c u hc.1⟩))⟩
        · exact ⟨c,Or.inr (Or.inr (Or.inr (Or.inl ⟨hv,congrArg Subtype.val hc.2,hfnB c v hc.1⟩)))⟩
    · rcases hGrob u v h with h | h
      · obtain ⟨c,hc | hc⟩ := hRGcov u v h
        · exact ⟨c,Or.inl hc⟩
        · exact ⟨c,Or.inr (Or.inr (Or.inl hc))⟩
      · obtain ⟨c,hc | hc⟩ := hRGcov v u h
        · exact ⟨c,Or.inr (Or.inl hc)⟩
        · exact ⟨c,Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩
  · intro c u v hG he
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hG,he⟩)))
  · intro c h1 u v
    obtain ⟨hnd, hmem, hch⟩ := (hT c).1 h1
    have h3 : 3 ≤ (Tc c).length := by
      rw [length_eq_card_of_nodup_mem hnd hmem]
      exact hAcard.trans (card_le_card fun x hx => mem_union_left _ (mem_union_left _ hx))
    refine ⟨fun h => ?_, hch.cycAdj_le (hEsym c)⟩
    exact (rel_iff_cycAdj_of_deg (hEsym c) hnd hch h3 (fun x _ => hEdeg c x)
      ((hmem u).mpr (hEW c u v h))).mp h
  · intro c h0' u v
    obtain ⟨hndA, hmemA, hchA, hndB, hmemB, hchB⟩ := (hT c).2 h0'
    have h3A : 3 ≤ (TA c).length := by
      rw [length_eq_card_of_nodup_mem hndA hmemA]
      exact hAcard.trans (card_le_card subset_union_left)
    have h3B : 3 ≤ (TB c).length := by
      rw [length_eq_card_of_nodup_mem hndB hmemB]
      exact hBcard.trans (card_le_card subset_union_left)
    refine ⟨fun h => ?_, fun h => h.elim (hchA.cycAdj_le (hEsym c)) (hchB.cycAdj_le (hEsym c))⟩
    have hu := hEW c u v h
    have hu' : u ∈ A ∪ A₀ ∨ u ∈ B ∪ B₀ := by
      simp only [mem_union] at hu ⊢
      rcases hu with (h' | h') | (h' | h')
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
    rcases hu' with hu' | hu'
    · exact Or.inl ((rel_iff_cycAdj_of_deg (hEsym c) hndA hchA h3A (fun x _ => hEdeg c x)
        ((hmemA u).mpr hu')).mp h)
    · exact Or.inr ((rel_iff_cycAdj_of_deg (hEsym c) hndB hchB h3B (fun x _ => hEdeg c x)
        ((hmemB u).mpr hu')).mp h)


set_option maxHeartbeats 4000000 in
/-- **Corollary 2.9.5** of the CKLOT memoir (undirected, both sides), for a mixed family of
Hamilton (`ℓ = 1`) and matching exceptional systems, with exact cycle edges. -/
theorem corollary_2_9_5_mixed_exact (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max → d₁ < d →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (Jn : ℕ) (ξ : ℝ), 0 < Jn → 0 < ξ → ξ ≤ ξMax →
    ∃ d₃ : ℝ, 0 < d₃ ∧
    ∀ (δ ε ν τ₀ γ : ℝ), 0 < ν → ε+ν ≤ τ₀ → 0 < ε → ε ≤ 1 → 16*τ₀ ≤ γ → γ ≤ 1 → 2*ε < d →
      ν ≤ (d-2*ε)*τ₀ → γ ≤ d-2*ε → 2*δ ≤ ε →
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      {T n f j jP g q m mWalk mStyle r₂ r₃ r : ℕ} (A A₀ B B₀ : Finset V)
      (Jsys : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → ExcSys V)
      (DA : Digraph A) (DB : Digraph B) (XA : Fin n → Finset A) (XB : Fin n → Finset B)
      (cellA : Fin (q/f) × Fin (f*j) → Finset A) (cellB : Fin (q/f) × Fin (f*j) → Finset B)
      (Rc : Fin f → Digraph (Fin j)) (Rp : Fin 7 → Digraph (Fin jP))
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ)
      (rowsA : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → A × A)
      (rowsB : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → B × B),
      RobustNumHyp d d₁ d₃ ξ δ ε Jn N (T := T) (n := n) (g := g) (q := q) (m := m)
        (mWalk := mWalk) (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) Rc Rp eC eP endpointCap
        routeCap ε₀ a η →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) DA XA cellA hi hiP hj hjP rowsA →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) DB XB cellB hi hiP hj hjP rowsB →
      -- the partition and the exceptional systems
      Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) → Disjoint A₀ B₀ →
      (∀ c, (IsExcCover A A₀ B B₀ (Jsys c) ∧ (Jsys c).ℓ = 1) ∨ IsMES A A₀ B B₀ (Jsys c)) →
      (∀ c, ∀ p ∈ (Jsys c).paths, Link G.Adj p.src p.inner p.tgt) →
      (∀ c c', ∀ e ∈ (Jsys c).edges, e ∈ (Jsys c').edges → c = c') →
      -- the oriented sides
      (∀ x y, DA.Adj x y → G.Adj x y) → (∀ x y, ¬ (DA.Adj x y ∧ DA.Adj y x)) →
      (∀ x y, DB.Adj x y → G.Adj x y) → (∀ x y, ¬ (DB.Adj x y ∧ DB.Adj y x)) →
      -- the fictive arcs are pairs of the rows
      (∀ c i, ∃ k, ((rowsA c k).1 : V) = ((Jsys c).starA i).1 ∧
        ((rowsA c k).2 : V) = ((Jsys c).starA i).2) →
      (∀ c i, ∃ k, ((rowsB c k).1 : V) = ((Jsys c).starB i).1 ∧
        ((rowsB c k).2 : V) = ((Jsys c).starB i).2) →
      -- the padding pairs: real edges outside the oriented sides, distinct
      (∀ c k, (¬ ∃ i, ((Jsys c).starA i).1 = (rowsA c k).1) →
        G.Adj (rowsA c k).1 (rowsA c k).2 ∧
        ¬ DA.Adj (rowsA c k).1 (rowsA c k).2 ∧ ¬ DA.Adj (rowsA c k).2 (rowsA c k).1) →
      (∀ c k, (¬ ∃ i, ((Jsys c).starB i).1 = (rowsB c k).1) →
        G.Adj (rowsB c k).1 (rowsB c k).2 ∧
        ¬ DB.Adj (rowsB c k).1 (rowsB c k).2 ∧ ¬ DB.Adj (rowsB c k).2 (rowsB c k).1) →
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starA i).1 = (rowsA c k).1) →
        (¬ ∃ i, ((Jsys c').starA i).1 = (rowsA c' k').1) →
        s((rowsA c k).1,(rowsA c k).2) = s((rowsA c' k').1,(rowsA c' k').2) → c = c' ∧ k = k') →
      (∀ c k c' k', (¬ ∃ i, ((Jsys c).starB i).1 = (rowsB c k).1) →
        (¬ ∃ i, ((Jsys c').starB i).1 = (rowsB c' k').1) →
        s((rowsB c k).1,(rowsB c k).2) = s((rowsB c' k').1,(rowsB c' k').2) → c = c' ∧ k = k') →
      ∃ Grob : SimpleGraph V, Grob ≤ G ∧
        (∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) ∧
        ∀ H : SimpleGraph V, (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) →
          (∀ u v, H.Adj u v → ¬ Grob.Adj u v) →
          (∀ v ∈ A ∪ B, #((univ : Finset V).filter (H.Adj v)) = 2*r) →
          ∃ (Tc TA TB : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → List V)
            (E : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → V → V → Prop),
            (∀ c, (Jsys c).ℓ = 1 → (Tc c).Nodup ∧ (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
              CycChain (E c) (Tc c)) ∧
            (∀ c, (Jsys c).ℓ = 0 →
              (TA c).Nodup ∧ (∀ v, v ∈ TA c ↔ v ∈ A ∪ A₀) ∧ CycChain (E c) (TA c) ∧
              (TB c).Nodup ∧ (∀ v, v ∈ TB c ↔ v ∈ B ∪ B₀) ∧ CycChain (E c) (TB c)) ∧
            (∀ c u v, E c u v → E c v u) ∧
            (∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v) ∧
            (∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨ (G.Adj u v ∧ s(u,v) ∈ (Jsys c).edges)) ∧
            (∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v) ∧
            (∀ c u v, G.Adj u v → s(u,v) ∈ (Jsys c).edges → E c u v) ∧
            (∀ c, (Jsys c).ℓ = 1 → ∀ u v, E c u v ↔ CycAdj (Tc c) u v) ∧
            (∀ c, (Jsys c).ℓ = 0 → ∀ u v, E c u v ↔ CycAdj (TA c) u v ∨ CycAdj (TB c) u v) := by
  obtain ⟨d₁Max,h0,h1⟩ := corollary_2_9_5_mixed_exact_deg.{u} d hd hd₁
  refine ⟨d₁Max,h0,fun d₁ a1 a2 a3 => ?_⟩
  obtain ⟨ξMax,h2,h3⟩ := h1 d₁ a1 a2 a3
  refine ⟨ξMax,h2,fun Jn ξ b1 b2 b3 => ?_⟩
  obtain ⟨d₃,h4,h5⟩ := h3 Jn ξ b1 b2 b3
  refine ⟨d₃,h4,fun δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 => ?_⟩
  obtain ⟨N,h6⟩ := h5 δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine ⟨N,?_⟩
  intro V _ _ G T n f j jP g q m mWalk mStyle r₂ r₃ r A A₀ B B₀ Jsys DA DB XA XB cellA cellB Rc Rp
    hi hiP hj hjP eC eP endpointCap routeCap ε₀ a η rowsA rowsB
  have key := h6 (g := g) (mWalk := mWalk) (mStyle := mStyle) G A A₀ B B₀ Jsys DA DB XA XB cellA cellB Rc Rp hi hiP hj hjP eC eP endpointCap
    routeCap ε₀ a η rowsA rowsB
  repeat (intro h; specialize key h)
  obtain ⟨Grob,h7,h8,-,h9⟩ := key
  exact ⟨Grob,h7,h8,h9⟩

end CKLOT
