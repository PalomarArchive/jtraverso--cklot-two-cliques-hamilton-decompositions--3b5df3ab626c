/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.PrescribedWinding

@[expose] public section

/-!
# Prescribed packings after deleting a sparse digraph

`prescribed_intervals_on_winding_intervals` builds a factor packing with prescribed exceptional
endpoints in a host `G`. Here the packing is built in `G \ D` for a digraph `D ≤ G` of bounded
ordinary semidegrees (for the parity packing, `D` is the chord absorber). The regularity
hypotheses stay in the ordinary part `G₀` of `G`; every round deletes the earlier rounds together
with `D`, and the residual Lemma 7.6 of PALOMAR-2026-11-22-000032 pays for both.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

variable {V : Type*} [Fintype V]

theorem inDegree_sup_le (H D : Digraph V) (x : V) :
    inDegree (H ⊔ D) x ≤ inDegree H x + inDegree D x := by
  unfold inDegree inNeighbours
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
  intro y hy
  simp only [mem_filter,mem_univ,true_and,mem_union,Digraph.sup_adj] at hy ⊢
  exact hy

theorem outDegree_sup_le (H D : Digraph V) (x : V) :
    outDegree (H ⊔ D) x ≤ outDegree H x + outDegree D x := by
  unfold outDegree
  rw [← card_union_add_card_inter]
  refine le_trans (card_le_card ?_) (Nat.le_add_right _ _)
  intro y hy
  simp only [mem_filter,mem_univ,true_and,mem_union,Digraph.sup_adj] at hy ⊢
  exact hy

theorem inDegree_le_card (H : Digraph V) (x : V) : inDegree H x ≤ Fintype.card V :=
  card_le_univ _

theorem outDegree_le_card (H : Digraph V) (x : V) : outDegree H x ≤ Fintype.card V :=
  card_le_univ _

set_option maxHeartbeats 2000000 in
/-- `prescribed_intervals_on_winding_intervals` in the host `G \ D`: the pieces avoid `D`, the
exceptional arcs of `D` count as reserved (they must not be needed by the pieces), and the
ordinary semidegrees of `D` are paid together with the rounds. -/
theorem prescribed_intervals_after_deletion
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {K l q : ℕ}
      (G G₀ D : Digraph V) (Z : Finset V)
      (R : Fin l → Digraph (Fin q)) (P : Fin (l*q) → Finset V)
      (C : Fin K × Fin (l*q) → Finset V)
      (m r e endpointCap routeCap lossD : ℕ) (ε₀ a η : ℝ) (hq : 0 < q)
      (own : Fin r → Fin K × Fin l → Digraph V) (endpoint : Fin r → Fin K × Fin l → Bool × Z → V),
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      let localCell (j : Fin K × Fin l) (t : Fin q) := C (j.1,intervalPosition j.2 t)
      let eligible (j : Fin K × Fin l) :=
        (windingEndpointPositions (⟨0,hq⟩ : Fin q)).biUnion (localCell j)
      0 < K → 2 ≤ l → (∀ x y, x ∉ Z → y ∉ Z → (G₀.Adj x y ↔ G.Adj x y)) →
      D ≤ G → (∀ x ∉ Z, inDegree D x ≤ lossD ∧ outDegree D x ≤ lossD) →
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
      (∀ x ∉ Z, ∃ i, x ∈ C i) →
      (∀ i, (C i).card = m) →
      (∀ i, (P i).card = K*m) →
      (∀ i, C i ⊆ P i.2) → (∀ i, Disjoint (P i) Z) →
      (∀ i, UniformProfileCell (inProfile G₀) (P i.2) (C i) K ε₀) →
      (∀ i, UniformProfileCell (outProfile G₀) (P i.2) (C i) K ε₀) →
      2*Z.card ≤ endpointCap →
      (∀ t j, Function.Injective (endpoint t j)) → (∀ t j p, endpoint t j p ∈ eligible j) →
      (∀ (t : Fin r) j (H : Digraph V), H ≤ G →
        (∀ x y, H.Adj x y → (x ∈ Z ∨ y ∈ Z) →
          (∃ b : Fin r, b.val < t.val ∧ ∃ i', (own b i').Adj x y) ∨ D.Adj x y) →
        ∀ z : Z, ((G \ H) \ reservedElsewhere G (own t j) Z).Adj (endpoint t j (false,z)) z ∧
          ((G \ H) \ reservedElsewhere G (own t j) Z).Adj z (endpoint t j (true,z))) →
      2*(routeCap+2+2*endpointCap)+e < m-endpointCap →
      (∀ j i, ¬(R j).Adj i i) →
      (∀ j, ∃ radius growth cutoff budget : ℕ, IsRobustAt (R j) radius cutoff ∧ 0 < growth ∧
        2*(budget+1)+growth ≤ radius ∧
        (∀ i, cutoff+2*(budget+1) ≤ outDegree (R j) i) ∧ (∀ i, cutoff ≤ inDegree (R j) i) ∧
        Z.card*(2*(q/growth+3)) < routeCap*(budget+1)) →
      loss < m → N ≤ m-loss →
      ε*(m:ℝ)+1 ≤ (d-2*ε)*((m-loss:ℕ):ℝ) →
      (m:ℝ)*δ+loss ≤ ((m-loss:ℕ):ℝ)*ε →
      0 ≤ ε₀ → 0 ≤ a → 0 < η → η ≤ 1 →
      K*ε₀ ≤ η → 2*(ε₀+a) ≤ η → ((r+lossD:ℕ):ℝ) ≤ a*((m:ℝ)*η) →
      η < d-ε₀-a → (m:ℝ)*η ≤ (e:ℝ)+1 →
      0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 (K:ℝ)*ε₀+a) ≤ δ → ((r+lossD:ℕ):ℝ) ≤ a*((m:ℝ)*δ) →
      (∀ j i h, (R j).Adj i h →
        IsUniform G₀ ε₀ (P (intervalPosition j i)) (P (intervalPosition j h)) ∧
          d ≤ density G₀ (P (intervalPosition j i)) (P (intervalPosition j h))) →
      (∀ i, IsLowerSuperregularPair G₀ ε₀ d (P i) (P (finRotate (l*q) i))) →
      let U (j : Fin K × Fin l) := univ.biUnion (localCell j)
      let S (j : Fin K × Fin l) := localCell j ⟨0,hq⟩
      let next : Equiv.Perm (Fin K × Fin l) := Equiv.prodCongr (Equiv.refl (Fin K)) (finRotate l)
      ∃ F : Fin r → ∀ j, OriginalInterval (G \ D) Z (U j ∪ S (next j)) (S j) (S (next j)),
        Pairwise (fun i i' => Disjoint (⨆ j, (F i j).digraph) (⨆ j, (F i' j).digraph)) ∧
        (∀ t j, (F t j).digraph ≤ (G \ D) \ reservedElsewhere (G \ D) (own t j) Z) ∧
        ∀ x, let dd := if x ∈ Z then (Fintype.card (Fin K)*l)*r else r
          inDegree (⨆ t, ⨆ j, (F t j).digraph) x = dd ∧
            outDegree (⨆ t, ⨆ j, (F t j).digraph) x = dd := by
  classical
  obtain ⟨N,hN⟩ := exists_original_interval_after_prefix_deletion_of_endpoints_ordinary.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro V _ K l q G G₀ D Z R P C m r e endpointCap routeCap lossD ε₀ a η hq own endpoint loss C' E
    hK hl hG₀ hDG hDLoss hDis hCover hSize hPSize hCP hPZ hRefIn hRefOut hCapZ hEInj hEPos hAvail
    hRoom hLoop hRoutes hm hMin hHall hPay hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1 hFloor
    hSTol hSLoss hReg hSup U S next
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨hPart,hApart,hUnion⟩ := winding_styled_interval_partition C hl (Nat.succ_pos n) m hDis hSize
  refine exists_prescribed_rounds (G \ D) Z C (Nat.succ_pos n) hl m hSize hDis hCover own ?_
  intro tr j H hHG hOwnH hLoss hLossZ
  have ht : tr.val < r := tr.isLt
  let H' := H ⊔ D
  have hH'G : H' ≤ G := sup_le (hHG.trans (fun _ _ h => h.1)) hDG
  let key (i : Fin (n+1)) := (j.1,intervalPosition j.2 i)
  let lastKey := ((next j).1,intervalPosition (next j).2 (0 : Fin (n+1)))
  let B (i : Fin (n+1)) := P (key i).2
  let T := C lastKey
  let Bₜ := P lastKey.2
  have hOrd (x : V) (hx : x ∉ Z) : inDegree H' x ≤ r+lossD ∧ outDegree H' x ≤ r+lossD :=
    ⟨(inDegree_sup_le H D x).trans (Nat.add_le_add ((hLoss x hx).1.trans ht.le) (hDLoss x hx).1),
      (outDegree_sup_le H D x).trans (Nat.add_le_add ((hLoss x hx).2.trans ht.le) (hDLoss x hx).2)⟩
  have hExc (x : V) (_hx : x ∈ Z) :
      inDegree H' x ≤ Fintype.card V ∧ outDegree H' x ≤ Fintype.card V :=
    ⟨inDegree_le_card H' x,outDegree_le_card H' x⟩
  have hDis' (i k : Fin (n+1)) (hik : i ≠ k) : Disjoint (C' j i) (C' j k) :=
    hDis _ _ (fun h => hik ((intervalPosition j.2).injective (congrArg Prod.snd h)))
  have hDisT (i : Fin (n+1)) : Disjoint (C' j i) T := by
    apply (hApart j (next j) ((hPart j).2.1.symm)).mono _ ((hPart (next j)).2.2.1)
    intro x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have hAZ : Disjoint (U j ∪ T) Z := by
    apply disjoint_left.mpr
    intro x hx hz
    rcases mem_union.mp hx with hu | ht
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (hPZ (key i).2) (hCP (key i) hi) hz
    · exact disjoint_left.mp (hPZ lastKey.2) (hCP lastKey ht) hz
  have hSucc (i : Fin (n+1)) : IsLowerSuperregularPair G₀ ε₀ d (B i)
      (if finRotate (n+1) i = 0 then Bₜ else B (finRotate (n+1) i)) := by
    have h := hSup (intervalPosition j.2 i)
    rw [intervalPosition_next (Nat.succ_pos n)] at h
    by_cases he : finRotate (n+1) i = 0
    · rw [if_pos he]
      rw [if_pos ((finRotate_eq_zero_iff i).mp he)] at h
      exact h
    · rw [if_neg he]
      rw [if_neg (fun h => he ((finRotate_eq_zero_iff i).mpr h))] at h
      exact h
  have hECap (i : Fin (n+1)) : ((univ : Finset (Bool × Z)).filter
      (fun p => endpoint tr j p ∈ C' j i)).card ≤ endpointCap := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact hCapZ
  have hAvail' := hAvail tr j H' hH'G (by
    intro x y hxy hZ
    rcases hxy with hH | hD
    · exact Or.inl (hOwnH x y hH hZ)
    · exact Or.inr hD)
  have hLocal := hN (n := n) G G₀ H' (R j.2) Z Bₜ T B (C' j)
    K m e endpointCap routeCap (r+lossD) (Fintype.card V) (reservedElsewhere G (own tr j) Z) ε₀ a η
  have hPiece := Classical.choice <| hLocal hH'G hG₀ hOrd hExc hDis' hDisT hAZ
    (fun i => hSize (key i)) (hSize lastKey) (fun i => hPSize (key i).2) (hPSize lastKey.2)
    (fun i => hCP (key i)) (hCP lastKey) (fun i => hPZ (key i).2) (hPZ lastKey.2)
    (fun i => hRefIn (key i)) (fun i => hRefOut (key i)) (hRefOut lastKey)
    (fun x y h => reservedElsewhere_exceptional G (own tr j) Z x y h)
    (endpoint tr j) (hEInj tr j) (hEPos tr j) hAvail' hECap
    hRoom (hLoop j.2) (hRoutes j.2) hm hMin hHall hPay
    hK hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1 hFloor
    hSTol hSLoss (hReg j.2) hSucc
  refine ⟨originalIntervalMono hPiece ?_⟩
  intro x y hxy
  obtain ⟨⟨hG,hH'⟩,hO⟩ := hxy
  refine ⟨⟨⟨hG,fun hd => hH' (Or.inr hd)⟩,fun hh => hH' (Or.inl hh)⟩,?_⟩
  rintro ⟨⟨hG',_⟩,hZ,hown⟩
  exact hO ⟨hG',hZ,hown⟩

end CKLOT
