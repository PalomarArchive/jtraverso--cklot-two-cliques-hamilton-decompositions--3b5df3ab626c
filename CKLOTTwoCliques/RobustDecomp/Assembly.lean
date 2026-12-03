/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.AssemblyEncodedPacking
public import CKLOTTwoCliques.RobustDecomp.AssemblyHelpers
public import CKLOTTwoCliques.RobustDecomp.AssemblyDecode
public import OverfullWork.KuhnOsthusParityCommonKeep
public import OverfullWork.KuhnOsthusPhysicalReservesKeep
public import OverfullWork.KuhnOsthusChordOnCommonPartition

@[expose] public section

/-!
# The one-sided robust decomposition with prescribed shortcuts (CKLOT Lemma 2.9.4, directed)

Ordinary vertices `α`, clusters `X : Fin n → Finset α` of size `m` (all directed pairs of distinct
clusters lower superregular in `G₀`), a refinement `cell` of the chord clusters into `q/f` styles,
and rows of prescribed pairs: one row per chord piece (round, style, interval) and one per parity
piece. Every row has `T` pairs; the `k`-th pair of every row is encoded through the dummy
exceptional vertex `k` of `α ⊕ Fin T`.

Conclusion: a reserve `Rob ≤ G₀` such that for every loopless `r`-regular digraph `H` on `α` sharing no
arc with `Rob` (not necessarily inside `G₀`; for the undirected corollary `H` is an arbitrary
Petersen orientation of the leftover) there are Hamilton
cycles `τ c` of `α`, labelled injectively by rows `π c`, such that `τ c` sends every start of its row
to the corresponding end, the remaining ("ordinary") arcs of distinct cycles are distinct, and the
ordinary arcs of all cycles are exactly the arcs of `H ⊔ Rob`.

Pairs of a row may be fictive arcs or padding arcs; padding arcs must not be arcs of `G₀` (the
caller passes `G₀` = host minus padding), so that every real arc is used exactly once.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

theorem degrees_pullDirectedPair_le {W X : Type*} [Fintype W] [Fintype X] (a : X ↪ W)
    (D : Digraph W) (x : X) :
    inDegree (pullDirectedPair a a D) x ≤ inDegree D (a x) ∧
      outDegree (pullDirectedPair a a D) x ≤ outDegree D (a x) := by
  constructor
  · unfold inDegree inNeighbours
    rw [←card_map a]
    apply card_le_card
    intro w hw
    simp only [mem_map,mem_filter,mem_univ,true_and] at hw ⊢
    obtain ⟨y,hy,rfl⟩ := hw
    exact hy
  · unfold outDegree
    rw [←card_map a]
    apply card_le_card
    intro w hw
    simp only [mem_map,mem_filter,mem_univ,true_and] at hw ⊢
    obtain ⟨y,hy,rfl⟩ := hw
    exact hy

set_option maxHeartbeats 16000000 in
/-- The one-sided robust decomposition lemma with prescribed shortcuts, with the degree bound
`r₁ + r₂ + r₃ + 6s` of the reserve (CKLOT Cor. 2.9.5 (i), (ii)(a)). -/
theorem robust_decomposition_prescribed_deg (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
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
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ),
      let r₁ := ⌊d₁*(m:ℝ)⌋₊
      let s := r₁+r₂+r-(q-1)*r₃
      ∀ rows : (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) → Fin T → α × α,
      let XC (i : Fin (f*j)) := X (finCongr hi.symm i)
      let XP (i : Fin (7*jP)) := X (finCongr hiP.symm i)
      let eligC (b : Fin (q/f) × Fin f) := (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => cell (b.1,intervalPosition b.2 t))
      let eligP (b : Fin 1 × Fin 7) := (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => XP (intervalPosition b.2 t))
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      -- the ordinary host and its clusters
      (∀ v, ¬ G₀.Adj v v) → Fintype.card α = n*m → T ≤ Fintype.card α →
      (∀ x, ∃ i, x ∈ X i) → (∀ i i', i ≠ i' → Disjoint (X i) (X i')) → (∀ i, (X i).card = m) →
      (∀ i i', i ≠ i' → Disjoint (cell i) (cell i')) →
      (∀ i, (univ : Finset (Fin (q/f))).biUnion (fun a => cell (a,i)) = XC i) →
      (∀ i, (cell i).card = mStyle) →
      (∀ i i', i ≠ i' → IsLowerSuperregularPair G₀ ξ d (X i) (X i')) →
      (∀ i i', i ≠ i' → IsUniform G₀ ε₀ (X i) (X i') ∧ d ≤ density G₀ (X i) (X i')) →
      (∀ i, UniformProfileCell (inProfile G₀) (XC i.2) (cell i) (q/f) ε₀) →
      (∀ i, UniformProfileCell (outProfile G₀) (XC i.2) (cell i) (q/f) ε₀) →
      -- the rows
      (∀ k i i', i ≠ i' → (rows i k).1 ≠ (rows i' k).1 ∧ (rows i k).2 ≠ (rows i' k).2) →
      (∀ i k, (rows i k).1 ≠ (rows i k).2) →
      (∀ i k k', k ≠ k' → Disjoint (pairEnds (rows i k)) (pairEnds (rows i k'))) →
      (∀ b k, (rows (Sum.inl b) k).1 ∈ eligC b.2 ∧ (rows (Sum.inl b) k).2 ∈ eligC b.2) →
      (∀ b k, (rows (Sum.inr b) k).1 ∈ eligP b.2 ∧ (rows (Sum.inr b) k).2 ∈ eligP b.2) →
      -- the reduced digraphs of the intervals
      (∀ b i, ¬(Rc b).Adj i i) → (∀ b i, ¬(Rp b).Adj i i) →
      (∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rc b) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rc b) i) ∧ (∀ i, cutoff ≤ inDegree (Rc b) i) ∧
        T*(2*(j/growth+3)) < routeCap*(budget+1)) →
      (∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rp b) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rp b) i) ∧ (∀ i, cutoff ≤ inDegree (Rp b) i) ∧
        T*(2*(jP/growth+3)) < routeCap*(budget+1)) →
      -- the two packings (Lemma 7.6 of Kühn–Osthus)
      2*T ≤ endpointCap →
      2*(routeCap+2+2*endpointCap)+eC < mStyle-endpointCap →
      2*(routeCap+2+2*endpointCap)+eP < m-endpointCap →
      loss < mStyle → N ≤ mStyle-loss → loss < m → N ≤ m-loss →
      ε*(mStyle:ℝ)+1 ≤ (d-2*ε)*((mStyle-loss:ℕ):ℝ) →
      (mStyle:ℝ)*δ+loss ≤ ((mStyle-loss:ℕ):ℝ)*ε →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      ξ ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 → ((q/f:ℕ):ℝ)*ε₀ ≤ η → 2*(ε₀+a) ≤ η → η < d-ε₀-a →
      (mStyle:ℝ)*η ≤ (eC:ℝ)+1 → (m:ℝ)*η ≤ (eP:ℝ)+1 → 0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 ((q/f:ℕ):ℝ)*ε₀+a) ≤ δ →
      (r₃:ℝ) ≤ a*((mStyle:ℝ)*η) → (r₃:ℝ) ≤ a*((mStyle:ℝ)*δ) →
      ((s+(r₁+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*η) → ((s+(r₁+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*δ) →
      -- the robust decomposition lemma (Lemma 11.2 of Kühn–Osthus)
      802 ≤ g → g ∣ f → 0 < mWalk → 300 ≤ f → 4*2*390*(8*g^2) ≤ f → f ≤ m → 24*f ≤ 8*g^2*m →
      (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ) → (16:ℝ) ≤ (d₁/128)^2*(f:ℝ) →
      m = 4*2*mWalk → m = (q/f)*mStyle → f ≤ q/f → (q/f)*f = q → q ∣ f*n →
      (∃ b d' : ℕ, f*n = b*10 ∧ f*n = d'*3*g.choose 2) →
      r₂ = r*(96*2*g^2*n) → r*(f*n) = q*r₃ → q*r₃ ≤ r₁ → r*n*f^2 ≤ m →
      r₂ ≤ r₁ → r₃ ≤ r₁ → s ≤ 3*r₁ → r ≤ ⌊d₃*(m:ℝ)⌋₊ →
      210 ≤ n → n ≤ J → 14 ∣ n → N ≤ mWalk → N ≤ m →
      ∃ Rob : Digraph α, Rob ≤ G₀ ∧
        (∀ x, inDegree Rob x ≤ r₁+r₂+r₃+6*s ∧ outDegree Rob x ≤ r₁+r₂+r₃+6*s) ∧
        ∀ H : Digraph α, (∀ v, ¬ H.Adj v v) →
        (∀ x y, H.Adj x y → ¬ Rob.Adj x y) →
        (∀ v, inDegree H v = r ∧ outDegree H v = r) →
        ∃ (τ : Fin (r*(f*n)+s*7) → Equiv.Perm α)
          (π : Fin (r*(f*n)+s*7) → (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7))),
          Function.Injective π ∧ (∀ c x y, (τ c).SameCycle x y) ∧
          (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
          (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
            τ c x ≠ τ c' x) ∧
          ∀ x y, (H ⊔ Rob).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y := by
  obtain ⟨d₁MaxC,hd₁MaxC,hChord⟩ :=
    exists_kuhn_osthus_chord_on_common_partition.{u} d 2 hd hd₁ (by norm_num)
  obtain ⟨d₁MaxP,ξMaxP,hd₁MaxP,hξMaxP,hParity⟩ := exists_kuhn_osthus_parity_on_common_partition_keep.{u} d hd hd₁
  refine ⟨min d₁MaxC d₁MaxP,lt_min hd₁MaxC hd₁MaxP,?_⟩
  intro d₁ hd₁0 hd₁Max hd₁d
  obtain ⟨ξMaxC,εC,hξMaxC,hεC,hεCd,hChord'⟩ :=
    hChord d₁ hd₁0 (hd₁Max.trans (min_le_left _ _)) hd₁d
  refine ⟨min ξMaxC ξMaxP,lt_min hξMaxC hξMaxP,?_⟩
  intro J ξ hJ hξ hξMax
  obtain ⟨d₃,hd₃,NC,hChordReady⟩ := hChord' J ξ hJ hξ (hξMax.trans (min_le_left _ _))
  refine ⟨d₃,hd₃,?_⟩
  intro δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε hCost hDegrees hTol
  obtain ⟨NE,hEnc⟩ := encoded_winding_packing.{u} d δ ε ν τ₀ γ hν hWidth hε hε1 hτγ hγ hdε
    hCost hDegrees hTol
  obtain ⟨NP,hParReady⟩ := hParity J
  obtain ⟨NR,hRob⟩ := kuhn_osthus_lemma_11_2_from_physical_reserves_keep.{u} d₁ hd₁0 (by linarith)
  refine ⟨max NC (max NE (max NP NR)),?_⟩
  intro α _ _ T n f j jP g q m mWalk mStyle r₂ r₃ r G₀ X cell Rc Rp hi hiP hj hjP eC eP
    endpointCap routeCap ε₀ a η r₁ s rows XC XP eligC eligP loss
    hLoop hCardα hTα hXcov hXdis hXsize hcdis hccov hcsize hReg hUni hRefIn hRefOut
    hslot hdiff hends hEligC hEligP hRcLoop hRpLoop hRcRob hRpRob
    hCap hRoomC hRoomP hlC hNC hlP hNP hHallC hPayC hHallP hPayP
    hξε₀ ha hη hη1 hScale hCTol hGap hCutC hCutP hδ hδ1 hFloor hSTol hPayCη hPayCδ hPayPη hPayPδ
    hg hgf hWalkPos hF300 hFine hmF hLarge hFoot hScaleF hmW hStyle hRatio hQ hDiv hDivs
    hBank hChordEq hQr hSpace hR₂ hR₃ hs3 hrd₃ hn210 hnJ h14 hNW hNm
  -- thresholds
  have hNC_W : NC ≤ mWalk := (le_max_left _ _).trans hNW
  have hNC_m : NC ≤ m := (le_max_left _ _).trans hNm
  have hNE_C : NE ≤ mStyle-loss := ((le_max_left _ _).trans (le_max_right _ _)).trans hNC
  have hNE_P : NE ≤ m-loss := ((le_max_left _ _).trans (le_max_right _ _)).trans hNP
  have hNP_m : NP ≤ m :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNm
  have hNR_m : NR ≤ m :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hNm
  -- basic objects (the complement of the dummies is formed with the classical instance, as in
  -- the lemmas of 000032)
  letI : DecidableEq (α ⊕ Fin T) := fun a b => Classical.propDecidable (a = b)
  let Z := dummies α T
  let ι' : α ↪ α ⊕ Fin T := Function.Embedding.inl
  let XV (i : Fin n) := (X i).map ι'
  let G := encodedHost G₀ rows
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hf2 : 2 ≤ f := by omega
  have hKpos : 0 < q/f := lt_of_lt_of_le (by omega : 0 < f) hRatio
  have hε₀ : 0 ≤ ε₀ := hξ.le.trans hξε₀
  have hZcard : Z.card = T := card_dummies
  have hInlZ (x : α) : (Sum.inl x : α ⊕ Fin T) ∉ Z := inl_not_mem_dummies x
  have hcc {a' b' : ℕ} (h' : a' = b') (i : Fin a') : finCongr h'.symm (finCongr h' i) = i :=
    Fin.ext rfl
  have hppo : Function.Injective parityPieceOrder := by decide
  obtain ⟨hw,hhw⟩ : ∃ hw, n = 2*hw := by
    obtain ⟨k,hk⟩ := h14
    exact ⟨7*k,by omega⟩
  obtain ⟨W,lw,hWcyc,hWlast,hWmult,hWform⟩ := exists_universal_walk hhw (by omega)
  -- clusters in the encoded host
  have hXVsize (i : Fin n) : (XV i).card = m := by rw [card_map]; exact hXsize i
  have hXVdis (i i' : Fin n) (h : i ≠ i') : Disjoint (XV i) (XV i') :=
    (disjoint_map _).mpr (hXdis i i' h)
  have hXVZ (i : Fin n) : Disjoint (XV i) Z := map_inl_disjoint_dummies (X i)
  have hXVcov (v : α ⊕ Fin T) (hv : v ∉ Z) : ∃ i, v ∈ XV i := by
    rcases v with x | k
    · obtain ⟨i,hx⟩ := hXcov x
      exact ⟨i,mem_map_of_mem ι' hx⟩
    · exact absurd ((mem_dummies _).mpr ⟨k,rfl⟩) hv
  have hPairV (i i' : Fin n) (h : i ≠ i') : IsLowerSuperregularPair G ξ d (XV i) (XV i') :=
    lowerSuperregular_encodedHost G₀ rows (hReg i i' h)
  have hWpairs (b : Fin 2) (i : Fin n) : IsLowerSuperregularPair G ξ d (XV i) (XV (W b i)) := by
    apply hPairV
    rcases hWform b i with h | h <;> rw [h]
    · exact (finRotate_ne_self hn2 i).symm
    · exact (finRotate_two_ne_self hn3 i).symm
  have hRotPairs (i : Fin n) : IsLowerSuperregularPair G ξ d (XV i) (XV (finRotate n i)) :=
    hPairV _ _ (finRotate_ne_self hn2 i).symm
  have hCardV : Fintype.card (α ⊕ Fin T) = Fintype.card α + T := by
    rw [Fintype.card_sum,Fintype.card_fin]
  have h2Z : 2*Z.card ≤ Fintype.card (α ⊕ Fin T) := by rw [hZcard,hCardV]; omega
  have hZc : Zᶜ.card = n*m := by
    rw [card_compl,hZcard,hCardV,←hCardα]
    omega
  -- the chord packing in the encoded host
  have hXCcov (x : α) : ∃ i, x ∈ XC i := by
    obtain ⟨i,hx⟩ := hXcov x
    refine ⟨finCongr hi i,?_⟩
    change x ∈ X (finCongr hi.symm (finCongr hi i))
    rw [hcc hi i]
    exact hx
  have hXCsize (i : Fin (f*j)) : (XC i).card = (q/f)*mStyle := by
    rw [←hStyle]
    exact hXsize _
  have hXCne {i i' : Fin (f*j)} (h : i ≠ i') : finCongr hi.symm i ≠ finCongr hi.symm i' :=
    fun h' => h ((finCongr hi.symm).injective h')
  have hRcUni (b : Fin f) (i h : Fin j) (hih : (Rc b).Adj i h) :
      IsUniform G₀ ε₀ (XC (intervalPosition b i)) (XC (intervalPosition b h)) ∧
        d ≤ density G₀ (XC (intervalPosition b i)) (XC (intervalPosition b h)) := by
    apply hUni
    apply hXCne
    intro he
    apply hRcLoop b i
    rw [(intervalPosition b).injective he] at hih ⊢
    exact hih
  have hXCsup (i : Fin (f*j)) :
      IsLowerSuperregularPair G₀ ε₀ d (XC i) (XC (finRotate (f*j) i)) :=
    IsLowerSuperregularPair.mono_eps (hReg _ _ (hXCne (finRotate_ne_self (by rw [←hi]; exact hn2) i).symm)) hξε₀
  obtain ⟨EC,hECrow,hECexc⟩ := hEnc G₀ rows Sum.inl ⊥ Rc XC cell mStyle eC endpointCap routeCap 0
    ε₀ a η hj hKpos hf2 Sum.inl_injective bot_le
    (fun x _ => ⟨(degrees_bot x).1.le,(degrees_bot x).2.le⟩)
    (fun x y h _ => absurd h (by simp)) hslot (fun b k => hdiff _ k) (fun b k k' h => hends _ k k' h)
    hEligC hcdis hccov hXCcov hcsize hXCsize hRefIn hRefOut hCap hRoomC hRcLoop hRcRob hlC hNE_C
    hHallC hPayC hε₀ ha hη hη1 hScale hCTol (by simpa using hPayCη) hGap hCutC hδ hδ1 hFloor
    hSTol (by simpa using hPayCδ) hRcUni hXCsup
  -- the chord reserve
  have hChordCount : r*(f*n) = ((q/f)*f)*r₃ := by rw [hQ]; exact hChordEq
  obtain ⟨order,c,B,Q,M,hStep,hCoord,hCard,hCA,hKeep,hSep,hApart,hSuper,hNext,hQCover,
      hQParent,hQSize,hQDis,hM,hDegCA⟩ :=
    hChordReady G ⊥ Z XV W hi hj m mWalk mStyle ⌊d₃*(m:ℝ)⌋₊ r r₂ r₃ d₃ 2 hf2 hKpos hnJ bot_le
      (fun x _ => ⟨(degrees_bot x).1.le.trans (Nat.zero_le _),
        (degrees_bot x).2.le.trans (Nat.zero_le _)⟩)
      hd₃.le le_rfl rfl hrd₃ hChordCount hR₂ hR₃ h2Z hZc hNC_W hNC_m hmW hXVsize hXVdis hXVZ
      hXVcov hWcyc hWpairs hRotPairs EC
  let sub := Function.Embedding.subtype (· ∈ Zᶜ)
  let U := liftDirectedPair sub sub
    (successorCellMatchingUnion Q ((finRotate (2*n)).prodCongr (Equiv.refl (Fin 4))) M)
  let EF := ⨆ i, ⨆ j, (EC.factors i j).digraph
  let L₀ := liftDirectedPair sub sub B
  let CA := (U ⊔ EF) ⊔ L₀
  have hCAG : CA ≤ G := fun x y h => (hCA h).1
  have hCALoss (x : α ⊕ Fin T) (hx : x ∉ Z) :
      inDegree CA x ≤ r₁+r₂+r₃ ∧ outDegree CA x ≤ r₁+r₂+r₃ := by
    have h := hDegCA x
    simp only [if_neg hx] at h
    exact ⟨h.1.le,h.2.le⟩
  have hCAexc (x y : α ⊕ Fin T) (h : CA.Adj x y) (hZ : x ∈ Z ∨ y ∈ Z) :
      ∃ i, (∀ b, Sum.inr b ≠ i) ∧ (rowArcs (rows i)).Adj x y := by
    rcases h with (hU | hE) | hL
    · obtain ⟨u,v,rfl,rfl,-⟩ := hU
      exact absurd hZ (by
        rintro (h | h)
        · exact (mem_compl.mp u.prop) h
        · exact (mem_compl.mp v.prop) h)
    · obtain ⟨i,hi'⟩ := Digraph.iSup_adj.mp hE
      obtain ⟨b,hb⟩ := Digraph.iSup_adj.mp hi'
      exact ⟨Sum.inl (i,b),fun _ => Sum.inr_ne_inl,hECexc (i,b) x y hb hZ⟩
    · obtain ⟨u,v,rfl,rfl,-⟩ := hL
      exact absurd hZ (by
        rintro (h | h)
        · exact (mem_compl.mp u.prop) h
        · exact (mem_compl.mp v.prop) h)
  -- the parity packing in the encoded host minus the chord absorber
  have hXPcov (x : α) : ∃ i, x ∈ XP i := by
    obtain ⟨i,hx⟩ := hXcov x
    refine ⟨finCongr hiP i,?_⟩
    change x ∈ X (finCongr hiP.symm (finCongr hiP i))
    rw [hcc hiP i]
    exact hx
  have hXPne {i i' : Fin (7*jP)} (h : i ≠ i') : finCongr hiP.symm i ≠ finCongr hiP.symm i' :=
    fun h' => h ((finCongr hiP.symm).injective h')
  have hPcdis (i i' : Fin 1 × Fin (7*jP)) (h : i ≠ i') : Disjoint (XP i.2) (XP i'.2) := by
    apply hXdis
    apply hXPne
    intro he
    apply h
    exact Prod.ext (Subsingleton.elim _ _) he
  have hPccov (i : Fin (7*jP)) : (univ : Finset (Fin 1)).biUnion (fun _ => XP i) = XP i := by
    ext x
    simp
  have hRpUni (b : Fin 7) (i h : Fin jP) (hih : (Rp b).Adj i h) :
      IsUniform G₀ ε₀ (XP (intervalPosition b i)) (XP (intervalPosition b h)) ∧
        d ≤ density G₀ (XP (intervalPosition b i)) (XP (intervalPosition b h)) := by
    apply hUni
    apply hXPne
    intro he
    apply hRpLoop b i
    rw [(intervalPosition b).injective he] at hih ⊢
    exact hih
  have hXPsup (i : Fin (7*jP)) :
      IsLowerSuperregularPair G₀ ε₀ d (XP i) (XP (finRotate (7*jP) i)) :=
    IsLowerSuperregularPair.mono_eps (hReg _ _ (hXPne (finRotate_ne_self (by rw [←hiP]; exact hn2) i).symm)) hξε₀
  have hOneScale : ((1:ℕ):ℝ)*ε₀ ≤ η := by
    have h1 : (1:ℝ) ≤ ((q/f:ℕ):ℝ) := Nat.one_le_cast.mpr hKpos
    rw [Nat.cast_one]
    nlinarith only [h1,hScale,hε₀]
  have hOneTol : 2*(max 2 ((1:ℕ):ℝ)*ε₀+a) ≤ δ := by
    have h1 : max 2 ((1:ℕ):ℝ) ≤ max 2 ((q/f:ℕ):ℝ) := by
      rw [Nat.cast_one,max_eq_left (by norm_num : (1:ℝ) ≤ 2)]
      exact le_max_left _ _
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1 hε₀) (le_refl a))
      (by norm_num : (0:ℝ) ≤ 2)).trans hSTol
  obtain ⟨EP,hEProw,-⟩ := hEnc G₀ rows Sum.inr CA Rp XP (fun i => XP i.2) m eP endpointCap
    routeCap (r₁+r₂+r₃) ε₀ a η hjP Nat.one_pos (by norm_num) Sum.inr_injective hCAG hCALoss
    hCAexc hslot (fun b k => hdiff _ k) (fun b k k' h => hends _ k k' h) hEligP hPcdis hPccov
    hXPcov (fun i => hXsize _) (fun i => by rw [one_mul]; exact hXsize _)
    (fun i => uniformProfileCell_self _ _ hε₀) (fun i => uniformProfileCell_self _ _ hε₀)
    hCap hRoomP hRpLoop hRpRob hlP hNE_P hHallP hPayP hε₀ ha hη hη1 hOneScale hCTol hPayPη hGap
    hCutP hδ hδ1 hFloor hOneTol hPayPδ hRpUni hXPsup
  -- the parity reserve
  obtain ⟨cP,P,L,Tp,hcP,hPC,hPKeep,hPReg,hPAbs,hPApart,hPEq,-,-,hPDeg,hKL⟩ :=
    hParReady G CA Z XV hiP hjP ξ 2 d₁ hn210 hnJ h14 hNP_m ⟨4*mWalk,by omega⟩ hd₁0.le
      (hd₁Max.trans (min_le_right _ _)) hξ.le (hξMax.trans (min_le_right _ _)) (by omega) hs3
      hCAG hCALoss hXVsize hXVdis hXVZ hXVcov hRotPairs EP
  let e := (exceptionalCoordinates Z).toEmbedding
  let PC := liftDirectedPair e e (⨆ i, P i)
  let RB := CA ⊔ PC
  let Rob := pullDirectedPair ι' ι' RB
  have hPCG : PC ≤ G := fun x y h => (hPC h).1
  refine ⟨Rob,?_,?_,?_⟩
  · intro x y h
    have hG : G.Adj (ι' x) (ι' y) := by
      rcases h with h | h
      · exact hCAG h
      · exact hPCG h
    exact (encodedHost_inl_inl G₀ rows x y).mp hG
  · intro x
    have hx : (Sum.inl x : α ⊕ Fin T) ∉ Z := hInlZ x
    obtain ⟨hca1,hca2⟩ := hCALoss (Sum.inl x) hx
    have hpc := hPReg (Sum.inl x)
    simp only [if_neg hx] at hpc
    obtain ⟨hp1,hp2⟩ := hpc
    obtain ⟨hr1,hr2⟩ := degrees_pullDirectedPair_le ι' RB x
    exact ⟨hr1.trans ((inDegree_sup_le CA PC _).trans (Nat.add_le_add hca1 hp1.le)),
      hr2.trans ((outDegree_sup_le CA PC _).trans (Nat.add_le_add hca2 hp2.le))⟩
  intro H hHloop hHRob hHreg
  let PG := ordinaryLift (T := T) H
  -- the host of Lemma 11.2: the encoded host together with the leftover
  let G' := G ⊔ PG
  have hRBPG (x y : α ⊕ Fin T) (hR : RB.Adj x y) : ¬ PG.Adj x y := by
    rintro ⟨u,v,rfl,rfl,hH⟩
    exact hHRob u v hH hR
  have hPGG : PG ≤ G' := le_sup_right
  have hG'loop (x : α ⊕ Fin T) : ¬ G'.Adj x x := by
    rintro (h | ⟨u,v,rfl,huv,hH⟩)
    · exact encodedHost_loopless G₀ rows hLoop x h
    · rw [Sum.inl.injEq] at huv
      subst huv
      exact hHloop u hH
  have hPGsupp (x y : α ⊕ Fin T) (h : PG.Adj x y) : x ∉ Z ∧ y ∉ Z := by
    obtain ⟨u,v,rfl,rfl,-⟩ := h
    exact ⟨hInlZ u,hInlZ v⟩
  -- the chord packing in the host minus `PG`
  have hPieceLe (t : Fin r₃) (b : Fin (q/f) × Fin f) : (EC.factors t b).digraph ≤ G' \ PG := by
    intro x y h
    have hEF : EF.Adj x y := Digraph.iSup_adj.mpr ⟨t,Digraph.iSup_adj.mpr ⟨b,h⟩⟩
    have hCAxy : CA.Adj x y := hKeep hEF
    exact ⟨Or.inl (hCAG hCAxy),hRBPG x y (Or.inl hCAxy)⟩
  let F := woundFactorPackingOfPieces (G' \ PG) Z (fun i => XV (finCongr hi.symm i)) hj (q/f)
    mStyle r₃ EC.cell EC.size EC.disjoint EC.cover
    (fun t b => originalIntervalOfLe (EC.factors t b) (hPieceLe t b)) EC.apart EC.degrees
  have hDegPG (x : α ⊕ Fin T) : let dd := if x ∈ Z then 0 else 0+r
      inDegree PG x = dd ∧ outDegree PG x = dd := by
    rcases x with u | k
    · simp only [if_neg (hInlZ u),Nat.zero_add]
      obtain ⟨h3,h4⟩ := degrees_ordinaryLift_inl (T := T) H u
      exact ⟨h3.trans (hHreg u).1,h4.trans (hHreg u).2⟩
    · have hk : (Sum.inr k : α ⊕ Fin T) ∈ Z := (mem_dummies _).mpr ⟨k,rfl⟩
      simp only [if_pos hk]
      exact degrees_ordinaryLift_inr H k
  have hDegCA' (x : α ⊕ Fin T) : let dd := if x ∈ Z then q*r₃ else r₁+r₂+r₃
      inDegree CA x = dd ∧ outDegree CA x = dd := by
    have h := hDegCA x
    rw [hQ] at h
    exact h
  have hSame (v : ↥Zᶜ) : c v = finCongr hi (cP v) := by
    apply (hCoord _ v).mpr
    change v.val ∈ XV (finCongr hi.symm (finCongr hi (cP v)))
    rw [hcc hi]
    exact (hcP (cP v) v).mp rfl
  have hParity' (i : Fin s) : P i ≤ pullDirectedPair e e (G' \ (PG ⊔ CA)) ∧
      AbsorbsWindingFactor (fun k => (univ : Finset ↥Zᶜ).filter (fun x => cP x = k)) (P i) (L i) := by
    refine ⟨?_,(hPAbs i).2⟩
    intro u v huv
    have h1 := (hPAbs i).1 huv
    have h2 : PC.Adj (e u) (e v) := ⟨u,v,rfl,rfl,Digraph.iSup_adj.mpr ⟨i,huv⟩⟩
    refine ⟨Or.inl h1.1,?_⟩
    rintro (h | h)
    · exact hRBPG _ _ (Or.inr h2) h
    · exact h1.2 h
  have hHle : PG ≤ G' \ RB := fun x y h => ⟨hPGG h,fun hR => hRBPG x y hR h⟩
  have hHregZ (v : ↥Zᶜ) : inDegree (OverfullWork.InducedDigraphSampling.induced PG Zᶜ) v = r ∧
      outDegree (OverfullWork.InducedDigraphSampling.induced PG Zᶜ) v = r := by
    obtain ⟨h1,h2⟩ := degrees_induced_of_ordinary PG Z hPGsupp v
    obtain ⟨x,hx⟩ := v
    rcases x with u | k
    · obtain ⟨h3,h4⟩ := degrees_ordinaryLift_inl (T := T) H u
      exact ⟨h1.trans (h3.trans (hHreg u).1),h2.trans (h4.trans (hHreg u).2)⟩
    · exact absurd ((mem_dummies _).mpr ⟨k,rfl⟩) (mem_compl.mp hx)
  obtain ⟨Tc,hTU,hTcyc,hTdis,⟨πC,hπC,hπCkeep⟩,hKeepL⟩ :=
    hRob G' PG Z hi hj (fun i => XV (finCongr hi.symm i)) c cP lw W order B Q M 2 εC F P L
      hg hgf (by norm_num) hWalkPos hF300 hFine hmF hLarge (by exact_mod_cast hFoot) hScaleF
      hmW hStyle hRatio hQ hDiv hDivs hBank hChordEq hQr hSpace hNR_m hεC.le hεCd
      hG'loop hPGG (fun x y h => ⟨Or.inl (hCAG h),hRBPG x y (Or.inl h)⟩)
      hDegPG hDegCA' hSep hApart hCoord (fun i => hXVZ _) hSame hCard hSuper hNext hQCover
      (fun i v hv => (hQParent i v hv).trans (Fin.ext rfl)) hQSize hQDis hM hStep hWlast hWmult
      hParity' hPApart hPDeg PG hHle hPGsupp hHregZ
  -- labels of the cycles
  let π : Fin (r*(f*n)+s*7) → (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) :=
    Fin.addCases (fun c₁ => Sum.inl (πC (finProdFinEquiv.symm c₁)))
      (fun c₂ => Sum.inr ((finProdFinEquiv.symm c₂).1,(0,parityPieceOrder (finProdFinEquiv.symm c₂).2)))
  have hLiftPull (D : Digraph (α ⊕ Fin T)) (x y : α ⊕ Fin T) (h : D.Adj x y) :
      (liftDirectedPair e e (pullDirectedPair e e D)).Adj x y := by
    refine ⟨(exceptionalCoordinates Z).symm x,(exceptionalCoordinates Z).symm y,?_,?_,?_⟩
    · exact (exceptionalCoordinates Z).apply_symm_apply x
    · exact (exceptionalCoordinates Z).apply_symm_apply y
    · change D.Adj (exceptionalCoordinates Z ((exceptionalCoordinates Z).symm x))
        (exceptionalCoordinates Z ((exceptionalCoordinates Z).symm y))
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h
  have hRow (cc : Fin (r*(f*n)+s*7)) (x y : α ⊕ Fin T) (h : (rowArcs (rows (π cc))).Adj x y) :
      Tc cc x = y := by
    induction cc using Fin.addCases with
    | left c₁ =>
      simp only [π,Fin.addCases_left] at h
      have h' := hπCkeep (finProdFinEquiv.symm c₁) x y (hECrow _ h)
      rwa [Equiv.apply_symm_apply] at h'
    | right c₂ =>
      simp only [π,Fin.addCases_right] at h
      have hP := hEProw ((finProdFinEquiv.symm c₂).1,(0,parityPieceOrder (finProdFinEquiv.symm c₂).2)) h
      have hL := hKeepL (finProdFinEquiv.symm c₂).1 (finProdFinEquiv.symm c₂).2
      rw [hKL] at hL
      have h' := hL (hLiftPull _ x y hP)
      change Tc ((finProdFinEquiv ((finProdFinEquiv.symm c₂).1,
        (finProdFinEquiv.symm c₂).2)).natAdd (r*(f*n))) x = y at h'
      rwa [Prod.mk.eta,Equiv.apply_symm_apply] at h'
  have hπinj : Function.Injective π := by
    intro c₁ c₂ h
    induction c₁ using Fin.addCases with
    | left a₁ =>
      induction c₂ using Fin.addCases with
      | left a₂ =>
        simp only [π,Fin.addCases_left,Sum.inl.injEq] at h
        rw [finProdFinEquiv.symm.injective (hπC h)]
      | right b₂ =>
        simp only [π,Fin.addCases_left,Fin.addCases_right] at h
        exact absurd h Sum.inl_ne_inr
    | right b₁ =>
      induction c₂ using Fin.addCases with
      | left a₂ =>
        simp only [π,Fin.addCases_left,Fin.addCases_right] at h
        exact absurd h Sum.inr_ne_inl
      | right b₂ =>
        simp only [π,Fin.addCases_right,Sum.inr.injEq,Prod.mk.injEq,true_and] at h
        rw [finProdFinEquiv.symm.injective (Prod.ext h.1 (hppo h.2))]
  obtain ⟨τ',hτ,hstart,hdisj,hunion⟩ := decode_decomposition rows H RB Tc π hTU hTcyc hTdis hRow
  exact ⟨τ',π,hπinj,hτ,hstart,hdisj,hunion⟩

set_option maxHeartbeats 4000000 in
/-- The one-sided robust decomposition lemma with prescribed shortcuts. -/
theorem robust_decomposition_prescribed (d : ℝ) (hd : 0 < d) (hd₁ : d ≤ 1) :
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
      (eC eP endpointCap routeCap : ℕ) (ε₀ a η : ℝ),
      let r₁ := ⌊d₁*(m:ℝ)⌋₊
      let s := r₁+r₂+r-(q-1)*r₃
      ∀ rows : (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7)) → Fin T → α × α,
      let XC (i : Fin (f*j)) := X (finCongr hi.symm i)
      let XP (i : Fin (7*jP)) := X (finCongr hiP.symm i)
      let eligC (b : Fin (q/f) × Fin f) := (windingEndpointPositions (⟨0,hj⟩ : Fin j)).biUnion
        (fun t => cell (b.1,intervalPosition b.2 t))
      let eligP (b : Fin 1 × Fin 7) := (windingEndpointPositions (⟨0,hjP⟩ : Fin jP)).biUnion
        (fun t => XP (intervalPosition b.2 t))
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      -- the ordinary host and its clusters
      (∀ v, ¬ G₀.Adj v v) → Fintype.card α = n*m → T ≤ Fintype.card α →
      (∀ x, ∃ i, x ∈ X i) → (∀ i i', i ≠ i' → Disjoint (X i) (X i')) → (∀ i, (X i).card = m) →
      (∀ i i', i ≠ i' → Disjoint (cell i) (cell i')) →
      (∀ i, (univ : Finset (Fin (q/f))).biUnion (fun a => cell (a,i)) = XC i) →
      (∀ i, (cell i).card = mStyle) →
      (∀ i i', i ≠ i' → IsLowerSuperregularPair G₀ ξ d (X i) (X i')) →
      (∀ i i', i ≠ i' → IsUniform G₀ ε₀ (X i) (X i') ∧ d ≤ density G₀ (X i) (X i')) →
      (∀ i, UniformProfileCell (inProfile G₀) (XC i.2) (cell i) (q/f) ε₀) →
      (∀ i, UniformProfileCell (outProfile G₀) (XC i.2) (cell i) (q/f) ε₀) →
      -- the rows
      (∀ k i i', i ≠ i' → (rows i k).1 ≠ (rows i' k).1 ∧ (rows i k).2 ≠ (rows i' k).2) →
      (∀ i k, (rows i k).1 ≠ (rows i k).2) →
      (∀ i k k', k ≠ k' → Disjoint (pairEnds (rows i k)) (pairEnds (rows i k'))) →
      (∀ b k, (rows (Sum.inl b) k).1 ∈ eligC b.2 ∧ (rows (Sum.inl b) k).2 ∈ eligC b.2) →
      (∀ b k, (rows (Sum.inr b) k).1 ∈ eligP b.2 ∧ (rows (Sum.inr b) k).2 ∈ eligP b.2) →
      -- the reduced digraphs of the intervals
      (∀ b i, ¬(Rc b).Adj i i) → (∀ b i, ¬(Rp b).Adj i i) →
      (∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rc b) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rc b) i) ∧ (∀ i, cutoff ≤ inDegree (Rc b) i) ∧
        T*(2*(j/growth+3)) < routeCap*(budget+1)) →
      (∀ b, ∃ radius growth cutoff budget : ℕ, IsRobustAt (Rp b) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (Rp b) i) ∧ (∀ i, cutoff ≤ inDegree (Rp b) i) ∧
        T*(2*(jP/growth+3)) < routeCap*(budget+1)) →
      -- the two packings (Lemma 7.6 of Kühn–Osthus)
      2*T ≤ endpointCap →
      2*(routeCap+2+2*endpointCap)+eC < mStyle-endpointCap →
      2*(routeCap+2+2*endpointCap)+eP < m-endpointCap →
      loss < mStyle → N ≤ mStyle-loss → loss < m → N ≤ m-loss →
      ε*(mStyle:ℝ)+1 ≤ (d-2*ε)*((mStyle-loss:ℕ):ℝ) →
      (mStyle:ℝ)*δ+loss ≤ ((mStyle-loss:ℕ):ℝ)*ε →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      ξ ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 → ((q/f:ℕ):ℝ)*ε₀ ≤ η → 2*(ε₀+a) ≤ η → η < d-ε₀-a →
      (mStyle:ℝ)*η ≤ (eC:ℝ)+1 → (m:ℝ)*η ≤ (eP:ℝ)+1 → 0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 ((q/f:ℕ):ℝ)*ε₀+a) ≤ δ →
      (r₃:ℝ) ≤ a*((mStyle:ℝ)*η) → (r₃:ℝ) ≤ a*((mStyle:ℝ)*δ) →
      ((s+(r₁+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*η) → ((s+(r₁+r₂+r₃):ℕ):ℝ) ≤ a*((m:ℝ)*δ) →
      -- the robust decomposition lemma (Lemma 11.2 of Kühn–Osthus)
      802 ≤ g → g ∣ f → 0 < mWalk → 300 ≤ f → 4*2*390*(8*g^2) ≤ f → f ≤ m → 24*f ≤ 8*g^2*m →
      (1+26*(2:ℝ))*(8*(g:ℝ)^2) ≤ (d₁/512)*(f:ℝ) → (16:ℝ) ≤ (d₁/128)^2*(f:ℝ) →
      m = 4*2*mWalk → m = (q/f)*mStyle → f ≤ q/f → (q/f)*f = q → q ∣ f*n →
      (∃ b d' : ℕ, f*n = b*10 ∧ f*n = d'*3*g.choose 2) →
      r₂ = r*(96*2*g^2*n) → r*(f*n) = q*r₃ → q*r₃ ≤ r₁ → r*n*f^2 ≤ m →
      r₂ ≤ r₁ → r₃ ≤ r₁ → s ≤ 3*r₁ → r ≤ ⌊d₃*(m:ℝ)⌋₊ →
      210 ≤ n → n ≤ J → 14 ∣ n → N ≤ mWalk → N ≤ m →
      ∃ Rob : Digraph α, Rob ≤ G₀ ∧ ∀ H : Digraph α, (∀ v, ¬ H.Adj v v) →
        (∀ x y, H.Adj x y → ¬ Rob.Adj x y) →
        (∀ v, inDegree H v = r ∧ outDegree H v = r) →
        ∃ (τ : Fin (r*(f*n)+s*7) → Equiv.Perm α)
          (π : Fin (r*(f*n)+s*7) → (Fin r₃ × (Fin (q/f) × Fin f)) ⊕ (Fin s × (Fin 1 × Fin 7))),
          Function.Injective π ∧ (∀ c x y, (τ c).SameCycle x y) ∧
          (∀ c k, τ c (rows (π c) k).1 = (rows (π c) k).2) ∧
          (∀ c c' x, c ≠ c' → (∀ k, (rows (π c) k).1 ≠ x) → (∀ k, (rows (π c') k).1 ≠ x) →
            τ c x ≠ τ c' x) ∧
          ∀ x y, (H ⊔ Rob).Adj x y ↔ ∃ c, (∀ k, (rows (π c) k).1 ≠ x) ∧ τ c x = y := by
  obtain ⟨d₁Max,h0,h1⟩ := robust_decomposition_prescribed_deg.{u} d hd hd₁
  refine ⟨d₁Max,h0,fun d₁ a1 a2 a3 => ?_⟩
  obtain ⟨ξMax,h2,h3⟩ := h1 d₁ a1 a2 a3
  refine ⟨ξMax,h2,fun J ξ b1 b2 b3 => ?_⟩
  obtain ⟨d₃,h4,h5⟩ := h3 J ξ b1 b2 b3
  refine ⟨d₃,h4,fun δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 => ?_⟩
  obtain ⟨N,h6⟩ := h5 δ ε ν τ₀ γ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  refine ⟨N,?_⟩
  intro α _ _ T n f j jP g q m mWalk mStyle r₂ r₃ r G₀ X cell Rc Rp hi hiP hj hjP eC eP
    endpointCap routeCap ε₀ a η r₁ s rows XC XP eligC eligP loss
  have key := h6 (g := g) (mWalk := mWalk) (mStyle := mStyle) G₀ X cell Rc Rp hi hiP hj hjP eC eP
    endpointCap routeCap ε₀ a η rows
  repeat (intro h; specialize key h)
  obtain ⟨Rob,h7,-,h8⟩ := key
  exact ⟨Rob,h7,h8⟩

end CKLOT
