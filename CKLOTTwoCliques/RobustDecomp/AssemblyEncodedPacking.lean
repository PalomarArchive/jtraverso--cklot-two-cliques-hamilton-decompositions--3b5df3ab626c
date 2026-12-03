/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.AssemblyDeletion
public import CKLOTTwoCliques.RobustDecomp.AssemblyTransfer
public import CKLOTTwoCliques.RobustDecomp.Packing

@[expose] public section

/-!
# Factor packings in the encoded host with prescribed rows

For a family of rows `rows : ι → Fin T → α × α` (fictive and padding pairs, one pair per dummy
exceptional vertex), the encoded host `encodedHost G₀ rows` on `α ⊕ Fin T`, and an injective
labelling `φ` of the pieces of a winding packing by rows, there is a factor packing in
`encodedHost G₀ rows \ D` whose piece `b` contains exactly the exceptional arcs of the row `φ b`.
All hypotheses are stated on `α` (clusters, cells, profiles and regularity in `G₀`).
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

/-- The availability hypothesis of the prescribed packing in the encoded host, when the
deleted digraph also contains the exceptional arcs of rows outside the family. -/
theorem encoded_avail_deletion {α : Type*} [Fintype α] [DecidableEq α] {T : ℕ} {ι : Type*}
    {r K l : ℕ} (G₀ : Digraph α) (rows : ι → Fin T → α × α)
    (φ : Fin r × (Fin K × Fin l) → ι) (hφ : Function.Injective φ) (D : Digraph (α ⊕ Fin T))
    (hD : ∀ x y, D.Adj x y → (x ∈ dummies α T ∨ y ∈ dummies α T) →
      ∃ i, (∀ b, φ b ≠ i) ∧ (rowArcs (rows i)).Adj x y)
    (hslot : ∀ k i i', i ≠ i' → (rows i k).1 ≠ (rows i' k).1 ∧ (rows i k).2 ≠ (rows i' k).2)
    (t : Fin r) (j : Fin K × Fin l) (H : Digraph (α ⊕ Fin T))
    (hH : ∀ x y, H.Adj x y → (x ∈ dummies α T ∨ y ∈ dummies α T) →
      (∃ b : Fin r, b.val < t.val ∧ ∃ i', (rowArcs (rows (φ (b,i')))).Adj x y) ∨ D.Adj x y)
    (z : ↥(dummies α T)) :
    let G := encodedHost G₀ rows
    let O := reservedElsewhere G (rowArcs (rows (φ (t,j)))) (dummies α T)
    ((G \ H) \ O).Adj (rowEndpoint (rows (φ (t,j))) (false,z)) z ∧
      ((G \ H) \ O).Adj z (rowEndpoint (rows (φ (t,j))) (true,z)) := by
  intro G O
  have hz := dummySlot_spec z
  have h := own_arcs_available G₀ rows (φ (t,j)) H (by
      intro x y hxy hZ
      rcases hH x y hxy hZ with ⟨b,hb,i',hi'⟩ | hd
      · refine ⟨φ (b,i'),fun he => ?_,hi'⟩
        have := congrArg (fun p => p.1.val) (hφ he)
        simp only at this
        omega
      · obtain ⟨i,hi,hr⟩ := hD x y hd hZ
        exact ⟨i,fun he => hi (t,j) he.symm,hr⟩)
    (fun k q hq => hslot k q (φ (t,j)) hq) (dummySlot z)
  simp only [rowEndpoint,Bool.false_eq_true,if_false,if_true]
  rw [hz]
  exact h

theorem own_of_not_reserved {V : Type*} {G own : Digraph V} {Z : Finset V} {x y : V}
    (h : (G \ reservedElsewhere G own Z).Adj x y) (hxy : x ∈ Z ∨ y ∈ Z) : own.Adj x y := by
  by_contra hn
  exact h.2 ⟨h.1,hxy,hn⟩

set_option maxHeartbeats 2000000 in
/-- A winding factor packing in the encoded host minus `D`, the piece `b` carrying exactly the
exceptional arcs of the row `φ b`. -/
theorem encoded_winding_packing
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α] {T K l q r : ℕ} {ι : Type}
      (G₀ : Digraph α) (rows : ι → Fin T → α × α) (φ : Fin r × (Fin K × Fin l) → ι)
      (D : Digraph (α ⊕ Fin T)) (R : Fin l → Digraph (Fin q)) (X : Fin (l*q) → Finset α)
      (cell : Fin K × Fin (l*q) → Finset α)
      (m e endpointCap routeCap lossD : ℕ) (ε₀ a η : ℝ) (hq : 0 < q),
      let G := encodedHost G₀ rows
      let Z := dummies α T
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      let elig (j : Fin K × Fin l) := (windingEndpointPositions (⟨0,hq⟩ : Fin q)).biUnion
        (fun t => cell (j.1,intervalPosition j.2 t))
      0 < K → 2 ≤ l → Function.Injective φ →
      D ≤ G → (∀ x ∉ Z, inDegree D x ≤ lossD ∧ outDegree D x ≤ lossD) →
      (∀ x y, D.Adj x y → (x ∈ Z ∨ y ∈ Z) → ∃ i, (∀ b, φ b ≠ i) ∧ (rowArcs (rows i)).Adj x y) →
      (∀ k i i', i ≠ i' → (rows i k).1 ≠ (rows i' k).1 ∧ (rows i k).2 ≠ (rows i' k).2) →
      (∀ b k, (rows (φ b) k).1 ≠ (rows (φ b) k).2) →
      (∀ b k k', k ≠ k' → Disjoint (pairEnds (rows (φ b) k)) (pairEnds (rows (φ b) k'))) →
      (∀ b k, (rows (φ b) k).1 ∈ elig b.2 ∧ (rows (φ b) k).2 ∈ elig b.2) →
      (∀ i j, i ≠ j → Disjoint (cell i) (cell j)) →
      (∀ i, (univ : Finset (Fin K)).biUnion (fun a => cell (a,i)) = X i) →
      (∀ x, ∃ i, x ∈ X i) →
      (∀ i, (cell i).card = m) → (∀ i, (X i).card = K*m) →
      (∀ i, UniformProfileCell (inProfile G₀) (X i.2) (cell i) K ε₀) →
      (∀ i, UniformProfileCell (outProfile G₀) (X i.2) (cell i) K ε₀) →
      2*T ≤ endpointCap →
      2*(routeCap+2+2*endpointCap)+e < m-endpointCap →
      (∀ j i, ¬(R j).Adj i i) →
      (∀ j, ∃ radius growth cutoff budget : ℕ, IsRobustAt (R j) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (R j) i) ∧ (∀ i, cutoff ≤ inDegree (R j) i) ∧
        T*(2*(q/growth+3)) < routeCap*(budget+1)) →
      loss < m → N ≤ m-loss →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      0 ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 →
      K*ε₀ ≤ η → 2*(ε₀+a) ≤ η → ((r+lossD:ℕ):ℝ) ≤ a*((m:ℝ)*η) →
      η < d-ε₀-a → (m:ℝ)*η ≤ (e:ℝ)+1 →
      0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 (K:ℝ)*ε₀+a) ≤ δ → ((r+lossD:ℕ):ℝ) ≤ a*((m:ℝ)*δ) →
      (∀ j i h, (R j).Adj i h →
        IsUniform G₀ ε₀ (X (intervalPosition j i)) (X (intervalPosition j h)) ∧
          d ≤ density G₀ (X (intervalPosition j i)) (X (intervalPosition j h))) →
      (∀ i, IsLowerSuperregularPair G₀ ε₀ d (X i) (X (finRotate (l*q) i))) →
      ∃ E : WoundFactorPacking (G \ D) Z (fun i => (X i).map Function.Embedding.inl) hq K m r 2,
        (∀ b, rowArcs (rows (φ b)) ≤ (E.factors b.1 b.2).digraph) ∧
        (∀ b x y, (E.factors b.1 b.2).digraph.Adj x y → (x ∈ Z ∨ y ∈ Z) →
          (rowArcs (rows (φ b))).Adj x y) := by
  obtain ⟨N,hN⟩ := prescribed_intervals_after_deletion.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro α _ _ T K l q r ι G₀ rows φ D R X cell m e endpointCap routeCap lossD ε₀ a η hq G Z loss elig
    hK hl hφ hDG hDLoss hDExc hslot hdiff hends hElig hDis hCov hXcov hSize hXSize hRefIn hRefOut
    hCap hRoom hLoop hRoutes hm hMin hHall hPay hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1
    hFloor hSTol hSLoss hReg hSup
  letI : DecidableEq (α ⊕ Fin T) := fun a b => Classical.propDecidable (a = b)
  let ι' : α ↪ α ⊕ Fin T := Function.Embedding.inl
  let Y (i : Fin (l*q)) := (X i).map ι'
  let C (i : Fin K × Fin (l*q)) := (cell i).map ι'
  have hZcard : Z.card = T := card_dummies
  have hCY (i : Fin K × Fin (l*q)) : cell i ⊆ X i.2 := by
    rw [←hCov i.2]
    exact subset_biUnion_of_mem (fun a => cell (a,i.2)) (mem_univ i.1)
  have hDisC (i j : Fin K × Fin (l*q)) (hij : i ≠ j) : Disjoint (C i) (C j) :=
    (disjoint_map _).mpr (hDis i j hij)
  have hCoverC (x : α ⊕ Fin T) (hx : x ∉ Z) : ∃ i, x ∈ C i := by
    rcases x with a | k
    · obtain ⟨i,hi⟩ := hXcov a
      rw [←hCov i] at hi
      obtain ⟨a',-,ha'⟩ := mem_biUnion.mp hi
      exact ⟨(a',i),mem_map_of_mem _ ha'⟩
    · exact absurd ((mem_dummies _).mpr ⟨k,rfl⟩) hx
  have hSizeC (i : Fin K × Fin (l*q)) : (C i).card = m := by rw [card_map]; exact hSize i
  have hSizeY (i : Fin (l*q)) : (Y i).card = K*m := by rw [card_map]; exact hXSize i
  have hCYm (i : Fin K × Fin (l*q)) : C i ⊆ Y i.2 := map_subset_map.mpr (hCY i)
  have hYZ (i : Fin (l*q)) : Disjoint (Y i) Z := map_inl_disjoint_dummies (X i)
  have hRefIn' (i : Fin K × Fin (l*q)) :
      UniformProfileCell (inProfile (ordinaryLift G₀)) (Y i.2) (C i) K ε₀ :=
    UniformProfileCell.ordinaryLift_in G₀ (hRefIn i)
  have hRefOut' (i : Fin K × Fin (l*q)) :
      UniformProfileCell (outProfile (ordinaryLift G₀)) (Y i.2) (C i) K ε₀ :=
    UniformProfileCell.ordinaryLift_out G₀ (hRefOut i)
  have hCapZ : 2*Z.card ≤ endpointCap := by rw [hZcard]; exact hCap
  have hEligV (j : Fin K × Fin l) (x : α) (hx : x ∈ elig j) :
      Sum.inl x ∈ (windingEndpointPositions (⟨0,hq⟩ : Fin q)).biUnion
        (fun t => C (j.1,intervalPosition j.2 t)) := by
    obtain ⟨t,ht,hxt⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t,ht,mem_map_of_mem ι' hxt⟩
  have hEPos (t : Fin r) (j : Fin K × Fin l) (p : Bool × ↥(dummies α T)) :
      rowEndpoint (rows (φ (t,j))) p ∈ (windingEndpointPositions (⟨0,hq⟩ : Fin q)).biUnion
        (fun s => C (j.1,intervalPosition j.2 s)) := by
    obtain ⟨b,z⟩ := p
    unfold rowEndpoint
    cases b
    · exact hEligV j _ (hElig (t,j) (dummySlot z)).1
    · exact hEligV j _ (hElig (t,j) (dummySlot z)).2
  have hRoutes' (j : Fin l) : ∃ radius growth cutoff budget : ℕ, IsRobustAt (R j) radius cutoff ∧
      0 < growth ∧ 2*(budget+1)+growth ≤ radius ∧
      (∀ i, cutoff+2*(budget+1) ≤ outDegree (R j) i) ∧ (∀ i, cutoff ≤ inDegree (R j) i) ∧
      Z.card*(2*(q/growth+3)) < routeCap*(budget+1) := by
    rw [hZcard]
    exact hRoutes j
  have hReg' (j : Fin l) (i h : Fin q) (hih : (R j).Adj i h) :
      IsUniform (ordinaryLift G₀) ε₀ (Y (intervalPosition j i)) (Y (intervalPosition j h)) ∧
        d ≤ density (ordinaryLift G₀) (Y (intervalPosition j i)) (Y (intervalPosition j h)) := by
    obtain ⟨hU,hD⟩ := hReg j i h hih
    refine ⟨uniform_ordinaryLift G₀ hU,?_⟩
    rw [density_ordinaryLift]
    exact hD
  have hSup' (i : Fin (l*q)) :
      IsLowerSuperregularPair (ordinaryLift G₀) ε₀ d (Y i) (Y (finRotate (l*q) i)) :=
    lowerSuperregular_ordinaryLift G₀ (hSup i)
  obtain ⟨F,hApart,hLe,hDeg⟩ := hN G (ordinaryLift G₀) D Z R Y C m r e endpointCap routeCap lossD
    ε₀ a η hq (fun t j => rowArcs (rows (φ (t,j)))) (fun t j => rowEndpoint (rows (φ (t,j))))
    hK hl (fun x y hx hy => ordinaryLift_agree G₀ rows x y hx hy) hDG hDLoss hDisC hCoverC hSizeC
    hSizeY hCYm hYZ hRefIn' hRefOut' hCapZ
    (fun t j => rowEndpoint_injective _ (hdiff (t,j)) (hends (t,j))) hEPos
    (fun t j H _ hH z => encoded_avail_deletion G₀ rows φ hφ D hDExc hslot t j H hH z)
    hRoom hLoop hRoutes' hm hMin hHall hPay hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1 hFloor
    hSTol hSLoss hReg' hSup'
  have hCoverY (i : Fin (l*q)) : (univ : Finset (Fin K)).biUnion (fun a => C (a,i)) = Y i := by
    ext x
    simp only [C,Y,mem_biUnion,mem_univ,true_and,mem_map]
    rw [←hCov i]
    constructor
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨y,mem_biUnion.mpr ⟨a,mem_univ _,hy⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,-,hy⟩ := mem_biUnion.mp hy
      exact ⟨a,y,hy,rfl⟩
  have hDeg' (v : α ⊕ Fin T) : let dd := if v ∈ Z then K*l*r else r
      inDegree (⨆ i, ⨆ a, (F i a).digraph) v = dd ∧ outDegree (⨆ i, ⨆ a, (F i a).digraph) v = dd := by
    have h := hDeg v
    simp only [Fintype.card_fin] at h
    exact h
  let E := woundFactorPackingOfPieces (G \ D) Z Y hq K m r C (fun i => ⟨hSizeC i,hCYm i⟩) hDisC
    hCoverY F hApart hDeg'
  refine ⟨E,?_,?_⟩
  · intro b u v huv
    change (F b.1 b.2).digraph.Adj u v
    have hcov := (F b.1 b.2).cover
    rcases huv with ⟨k,rfl,rfl⟩ | ⟨k,rfl,rfl⟩
    · have hk : (Sum.inr k : α ⊕ Fin T) ∈ Z := (mem_dummies _).mpr ⟨k,rfl⟩
      obtain ⟨y,hy⟩ := (hcov _ hk).2
      have hown := own_of_not_reserved (hLe b.1 b.2 hy) (Or.inr hk)
      have hy' := (rowArcs_inr.1).mp hown
      rw [hy'] at hy
      exact hy
    · have hk : (Sum.inr k : α ⊕ Fin T) ∈ Z := (mem_dummies _).mpr ⟨k,rfl⟩
      obtain ⟨y,hy⟩ := (hcov _ hk).1
      have hown := own_of_not_reserved (hLe b.1 b.2 hy) (Or.inl hk)
      have hy' := (rowArcs_inr.2).mp hown
      rw [hy'] at hy
      exact hy
  · intro b x y hxy hZ
    exact own_of_not_reserved (hLe b.1 b.2 hxy) hZ

end CKLOT
