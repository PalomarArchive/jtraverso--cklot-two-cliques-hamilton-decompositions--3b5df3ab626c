/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.Assembly

@[expose] public section

/-!
# The one-sided robust decomposition lemma with bundled hypotheses

`robust_decomposition_prescribed` with its hypotheses grouped into the numeric constraints
(`RobustNumHyp`, shared by the two sides of the two-cliques scheme) and the hypotheses on one side
(`RobustSideHyp`: the ordinary digraph, its clusters and cells, the rows). Used twice by the
undirected Corollary 2.9.5.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

/-- The number of parity rounds `s = r₁ + r₂ + r - (q - 1) r₃`, `r₁ = ⌊d₁ m⌋`. -/
noncomputable abbrev parityRounds (d₁ : ℝ) (m r₂ r r₃ q : ℕ) : ℕ := ⌊d₁*(m:ℝ)⌋₊+r₂+r-(q-1)*r₃

/-- The labels of the pieces: chord pieces (round, style, interval) and parity pieces. -/
abbrev PieceLabel (r₃ q f s : ℕ) : Type :=
  (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7))

/-- The numeric hypotheses of `robust_decomposition_prescribed`. -/
structure RobustNumHyp (d d₁ d₃ ξ δ ε : ℝ) (J N : ℕ) {T n f j jP g q m mWalk mStyle r₂ r₃ r : ℕ}
    (Rc : Fin f → Digraph (Fin j)) (Rp : Fin 7 → Digraph (Fin jP))
    (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ) : Prop where
  rcLoop : ∀ b i, ¬(Rc b).Adj i i
  rpLoop : ∀ b i, ¬(Rp b).Adj i i
  rcRob : ∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rc b) radius cutoff ∧ 0 < growth ∧
    2*(budget+1)+growth ≤ radius ∧
    (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rc b) i) ∧ (∀ i, cutoff ≤ inDegree (Rc b) i) ∧
    T*(2*(j/growth+3)) < routeCap*(budget+1)
  rpRob : ∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rp b) radius cutoff ∧ 0 < growth ∧
    2*(budget+1)+growth ≤ radius ∧
    (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rp b) i) ∧ (∀ i, cutoff ≤ inDegree (Rp b) i) ∧
    T*(2*(jP/growth+3)) < routeCap*(budget+1)
  capT : 2*T ≤ endpointCap
  roomC : 2*(routeCap+2+2*endpointCap)+eC < mStyle-endpointCap
  roomP : 2*(routeCap+2+2*endpointCap)+eP < m-endpointCap
  lossC : endpointCap+(routeCap+2)+2*endpointCap < mStyle
  NC : N ≤ mStyle-(endpointCap+(routeCap+2)+2*endpointCap)
  lossP : endpointCap+(routeCap+2)+2*endpointCap < m
  NP : N ≤ m-(endpointCap+(routeCap+2)+2*endpointCap)
  hallC : ε*(mStyle:ℝ)+1 ≤ (d-2*ε)*((mStyle-(endpointCap+(routeCap+2)+2*endpointCap):ℕ):ℝ)
  payC : (mStyle:ℝ)*δ+((endpointCap+(routeCap+2)+2*endpointCap:ℕ):ℝ) ≤
    ((mStyle-(endpointCap+(routeCap+2)+2*endpointCap):ℕ):ℝ)*ε
  hallP : ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-(endpointCap+(routeCap+2)+2*endpointCap):ℕ):ℝ)
  payP : (m:ℝ)*δ+((endpointCap+(routeCap+2)+2*endpointCap:ℕ):ℝ) ≤
    ((m-(endpointCap+(routeCap+2)+2*endpointCap):ℕ):ℝ)*ε
  ξε₀ : ξ ≤ ε₀
  a0 : 0 ≤ a
  η0 : 0 < η
  η1 : η ≤ 1
  scale : ((q/f:ℕ):ℝ)*ε₀ ≤ η
  ctol : 2*(ε₀+a) ≤ η
  gap : η < d-ε₀-a
  cutC : (mStyle:ℝ)*η ≤ (eC:ℝ)+1
  cutP : (m:ℝ)*η ≤ (eP:ℝ)+1
  δ0 : 0 < δ
  δ1 : δ ≤ 1
  floor : 2*ε₀ ≤ d
  stol : 2*(max 2 ((q/f:ℕ):ℝ)*ε₀+a) ≤ δ
  payCη : (r₃:ℝ) ≤ a*((mStyle:ℝ)*η)
  payCδ : (r₃:ℝ) ≤ a*((mStyle:ℝ)*δ)
  payPη : ((parityRounds d₁ m r₂ r r₃ q+(⌊d₁*(m:ℝ)⌋₊+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*η)
  payPδ : ((parityRounds d₁ m r₂ r r₃ q+(⌊d₁*(m:ℝ)⌋₊+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*δ)
  g802 : 802 ≤ g
  gf : g ∣ f
  mWalk0 : 0 < mWalk
  f300 : 300 ≤ f
  fine : 4*2*390*(8*g^2) ≤ f
  fm : f ≤ m
  large : 24*f ≤ 8*g^2*m
  foot : (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ)
  scaleF : (16:ℝ) ≤ (d₁/128)^2*(f:ℝ)
  mW : m = 4*2*mWalk
  style : m = (q/f)*mStyle
  ratio : f ≤ q/f
  qf : (q/f)*f = q
  div : q ∣ f*n
  divs : ∃ b d' : ℕ, f*n = b*10 ∧ f*n = d'*3*g.choose 2
  bank : r₂ = r*(96*2*g^2*n)
  chordEq : r*(f*n) = q*r₃
  qr : q*r₃ ≤ ⌊d₁*(m:ℝ)⌋₊
  space : r*n*f^2 ≤ m
  r₂r₁ : r₂ ≤ ⌊d₁*(m:ℝ)⌋₊
  r₃r₁ : r₃ ≤ ⌊d₁*(m:ℝ)⌋₊
  s3 : parityRounds d₁ m r₂ r r₃ q ≤ 3*⌊d₁*(m:ℝ)⌋₊
  rd₃ : r ≤ ⌊d₃*(m:ℝ)⌋₊
  n210 : 210 ≤ n
  nJ : n ≤ J
  n14 : 14 ∣ n
  NW : N ≤ mWalk
  Nm : N ≤ m

/-- The hypotheses of `robust_decomposition_prescribed` on one side: the ordinary digraph `G₀`,
its clusters `X` and cells `cell`, and the rows of prescribed pairs. -/
structure RobustSideHyp (d d₁ ξ ε₀ : ℝ) {α : Type*} [Fintype α] [DecidableEq α]
    {T n f j jP q m mStyle r₂ r₃ r : ℕ} (G₀ : Digraph α) (X : Fin n → Finset α)
    (cell : Fin (q/f) × Fin (f*j) → Finset α) (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j)
    (hjP : 0 < jP)
    (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α) : Prop where
  loop : ∀ v, ¬ G₀.Adj v v
  card : Fintype.card α = n*m
  Tle : T ≤ Fintype.card α
  cover : ∀ x, ∃ i, x ∈ X i
  disj : ∀ i i', i ≠ i' → Disjoint (X i) (X i')
  size : ∀ i, (X i).card = m
  cellDisj : ∀ i i', i ≠ i' → Disjoint (cell i) (cell i')
  cellCover : ∀ i, (univ : Finset (Fin (q/f))).biUnion (fun a => cell (a,i)) = X (finCongr hi.symm i)
  cellSize : ∀ i, (cell i).card = mStyle
  reg : ∀ i i', i ≠ i' → IsLowerSuperregularPair G₀ ξ d (X i) (X i')
  uni : ∀ i i', i ≠ i' → IsUniform G₀ ε₀ (X i) (X i') ∧ d ≤ density G₀ (X i) (X i')
  profIn : ∀ i, UniformProfileCell (inProfile G₀) (X (finCongr hi.symm i.2)) (cell i) (q/f) ε₀
  profOut : ∀ i, UniformProfileCell (outProfile G₀) (X (finCongr hi.symm i.2)) (cell i) (q/f) ε₀
  slot : ∀ k i i', i ≠ i' → (rows i k).1 ≠ (rows i' k).1 ∧ (rows i k).2 ≠ (rows i' k).2
  diff : ∀ i k, (rows i k).1 ≠ (rows i k).2
  ends : ∀ i k k', k ≠ k' → Disjoint (pairEnds (rows i k)) (pairEnds (rows i k'))
  eligC : ∀ b k,
    (rows (Sum.inl b) k).1 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
      (fun t => cell (b.2.1,intervalPosition b.2.2 t)) ∧
    (rows (Sum.inl b) k).2 ∈ (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
      (fun t => cell (b.2.1,intervalPosition b.2.2 t))
  eligP : ∀ b k,
    (rows (Sum.inr b) k).1 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
      (fun t => X (finCongr hiP.symm (intervalPosition b.2.2 t))) ∧
    (rows (Sum.inr b) k).2 ∈ (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
      (fun t => X (finCongr hiP.symm (intervalPosition b.2.2 t)))

set_option maxHeartbeats 4000000 in
/-- `robust_decomposition_prescribed_deg` with bundled hypotheses (with the degree bound of the
reserve). -/
theorem robust_side_deg (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max → d₁ < d →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (J : ℕ) (ξ : ℝ), 0 < J → 0 < ξ → ξ ≤ ξMax →
    ∃ d₃ : ℝ, 0 < d₃ ∧
    ∀ (δ ε ν τ₀ γ : ℝ), 0 < ν → ε+ν ≤ τ₀ → 0 < ε → ε ≤ 1 → 16*τ₀ ≤ γ → γ ≤ 1 → 2*ε < d →
      ν ≤ (d-2*ε)*τ₀ → γ ≤ d-2*ε → 2*δ ≤ ε →
    ∃ N : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α]
      {T n f j jP g q m mWalk mStyle r₂ r₃ r : ℕ}
      (G₀ : Digraph α) (X : Fin n → Finset α) (cell : Fin (q/f) × Fin (f*j) → Finset α)
      (Rc : Fin f → Digraph (Fin j)) (Rp : Fin 7 → Digraph (Fin jP))
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ)
      (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α),
      RobustNumHyp d d₁ d₃ ξ δ ε J N (T := T) (n := n) (g := g) (q := q) (m := m) (mWalk := mWalk)
        (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) Rc Rp eC eP endpointCap routeCap ε₀ a η →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) G₀ X cell hi hiP hj hjP rows →
      ∃ Rob : Digraph α, Rob ≤ G₀ ∧
        (∀ x, inDegree Rob x ≤ ⌊d₁*(m:ℝ)⌋₊+r₂+r₃+6*parityRounds d₁ m r₂ r r₃ q ∧
          outDegree Rob x ≤ ⌊d₁*(m:ℝ)⌋₊+r₂+r₃+6*parityRounds d₁ m r₂ r r₃ q) ∧
        ∀ H : Digraph α, (∀ v, ¬ H.Adj v v) →
        (∀ x y, H.Adj x y → ¬ Rob.Adj x y) →
        (∀ v, inDegree H v = r ∧ outDegree H v = r) →
        ∃ (τ : Fin (r*(f*n)+parityRounds d₁ m r₂ r r₃ q*7) → Equiv.Perm α)
          (π : Fin (r*(f*n)+parityRounds d₁ m r₂ r r₃ q*7) →
            PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)),
          Function.Injective π ∧ (∀ c x y, (τ c).SameCycle x y) ∧
          (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
          (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
            τ c x ≠ τ c' x) ∧
          ∀ x y, (H ⊔ Rob).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y := by
  obtain ⟨d₁Max,hd₁Max,h1⟩ := robust_decomposition_prescribed_deg.{u} d hd hd₁
  refine ⟨d₁Max,hd₁Max,?_⟩
  intro d₁ hd₁0 hd₁M hd₁d
  obtain ⟨ξMax,hξMax,h2⟩ := h1 d₁ hd₁0 hd₁M hd₁d
  refine ⟨ξMax,hξMax,?_⟩
  intro J ξ hJ hξ hξM
  obtain ⟨d₃,hd₃,h3⟩ := h2 J ξ hJ hξ hξM
  refine ⟨d₃,hd₃,?_⟩
  intro δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε hCost hDegrees hTol
  obtain ⟨N,h4⟩ := h3 δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro α _ _ T n f j jP g q m mWalk mStyle r₂ r₃ r G₀ X cell Rc Rp hi hiP hj hjP eC eP
    endpointCap routeCap ε₀ a η rows hN hS
  exact h4 G₀ X cell Rc Rp hi hiP hj hjP eC eP endpointCap routeCap ε₀ a η rows
    hS.loop hS.card hS.Tle hS.cover hS.disj hS.size hS.cellDisj hS.cellCover hS.cellSize hS.reg
    hS.uni hS.profIn hS.profOut hS.slot hS.diff hS.ends hS.eligC hS.eligP
    hN.rcLoop hN.rpLoop hN.rcRob hN.rpRob hN.capT hN.roomC hN.roomP hN.lossC hN.NC hN.lossP hN.NP
    hN.hallC hN.payC hN.hallP hN.payP hN.ξε₀ hN.a0 hN.η0 hN.η1 hN.scale hN.ctol hN.gap hN.cutC
    hN.cutP hN.δ0 hN.δ1 hN.floor hN.stol hN.payCη hN.payCδ hN.payPη hN.payPδ hN.g802 hN.gf
    hN.mWalk0 hN.f300 hN.fine hN.fm hN.large hN.foot hN.scaleF hN.mW hN.style hN.ratio hN.qf
    hN.div hN.divs hN.bank hN.chordEq hN.qr hN.space hN.r₂r₁ hN.r₃r₁ hN.s3 hN.rd₃ hN.n210 hN.nJ
    hN.n14 hN.NW hN.Nm


set_option maxHeartbeats 4000000 in
/-- `robust_decomposition_prescribed` with bundled hypotheses. -/
theorem robust_side (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
    ∃ d₁Max : ℝ, 0 < d₁Max ∧ ∀ d₁ : ℝ, 0 < d₁ → d₁ ≤ d₁Max → d₁ < d →
    ∃ ξMax : ℝ, 0 < ξMax ∧ ∀ (J : ℕ) (ξ : ℝ), 0 < J → 0 < ξ → ξ ≤ ξMax →
    ∃ d₃ : ℝ, 0 < d₃ ∧
    ∀ (δ ε ν τ₀ γ : ℝ), 0 < ν → ε+ν ≤ τ₀ → 0 < ε → ε ≤ 1 → 16*τ₀ ≤ γ → γ ≤ 1 → 2*ε < d →
      ν ≤ (d-2*ε)*τ₀ → γ ≤ d-2*ε → 2*δ ≤ ε →
    ∃ N : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α]
      {T n f j jP g q m mWalk mStyle r₂ r₃ r : ℕ}
      (G₀ : Digraph α) (X : Fin n → Finset α) (cell : Fin (q/f) × Fin (f*j) → Finset α)
      (Rc : Fin f → Digraph (Fin j)) (Rp : Fin 7 → Digraph (Fin jP))
      (hi : n = f*j) (hiP : n = 7*jP) (hj : 0 < j) (hjP : 0 < jP)
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ)
      (rows : PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q) → Fin T → α × α),
      RobustNumHyp d d₁ d₃ ξ δ ε J N (T := T) (n := n) (g := g) (q := q) (m := m) (mWalk := mWalk)
        (mStyle := mStyle) (r₂ := r₂) (r₃ := r₃) (r := r) Rc Rp eC eP endpointCap routeCap ε₀ a η →
      RobustSideHyp d d₁ ξ ε₀ (mStyle := mStyle) G₀ X cell hi hiP hj hjP rows →
      ∃ Rob : Digraph α, Rob ≤ G₀ ∧ ∀ H : Digraph α, (∀ v, ¬ H.Adj v v) →
        (∀ x y, H.Adj x y → ¬ Rob.Adj x y) →
        (∀ v, inDegree H v = r ∧ outDegree H v = r) →
        ∃ (τ : Fin (r*(f*n)+parityRounds d₁ m r₂ r r₃ q*7) → Equiv.Perm α)
          (π : Fin (r*(f*n)+parityRounds d₁ m r₂ r r₃ q*7) →
            PieceLabel r₃ q f (parityRounds d₁ m r₂ r r₃ q)),
          Function.Injective π ∧ (∀ c x y, (τ c).SameCycle x y) ∧
          (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
          (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
            τ c x ≠ τ c' x) ∧
          ∀ x y, (H ⊔ Rob).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y := by
  obtain ⟨d₁Max,h0,h1⟩ := robust_side_deg.{u} d hd hd₁
  refine ⟨d₁Max,h0,fun d₁ a1 a2 a3 => ?_⟩
  obtain ⟨ξMax,h2,h3⟩ := h1 d₁ a1 a2 a3
  refine ⟨ξMax,h2,fun J ξ b1 b2 b3 => ?_⟩
  obtain ⟨d₃,h4,h5⟩ := h3 J ξ b1 b2 b3
  refine ⟨d₃,h4,fun δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 => ?_⟩
  obtain ⟨N,h6⟩ := h5 δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine ⟨N,?_⟩
  intro α _ _ T n f j jP g q m mWalk mStyle r₂ r₃ r G₀ X cell Rc Rp hi hiP hj hjP eC eP
    endpointCap routeCap ε₀ a η rows hN hS
  obtain ⟨Rob,h7,-,h8⟩ := h6 G₀ X cell Rc Rp hi hiP hj hjP eC eP endpointCap routeCap ε₀ a η
    rows hN hS
  exact ⟨Rob,h7,h8⟩

end CKLOT
