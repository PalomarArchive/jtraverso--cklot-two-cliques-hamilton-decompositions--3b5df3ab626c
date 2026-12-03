/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.RobustDecomp.PrescribedPacking
public import OverfullWork.KuhnOsthusPrescribedEndpointInterval
public import OverfullWork.KuhnOsthusWindingExceptionalPacking

@[expose] public section

/-!
# Factor packings with prescribed exceptional endpoints on winding intervals

`pack_original_intervals_on_winding_intervals` of PALOMAR-2026-11-22-000032 with the exceptional
endpoints of every piece prescribed (not chosen), every piece built in the residual host minus the
exceptional arcs reserved for other pieces, and the regularity hypotheses taken in an ordinary
digraph `G₀` that agrees with the host on ordinary pairs.
-/

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedRegularPairs
open scoped Classical
universe u

theorem finRotate_eq_zero_iff {n : ℕ} (j : Fin (n+1)) :
    finRotate (n+1) j = 0 ↔ j.val+1=n+1 := by
  have hlt := j.isLt
  constructor
  · intro h0
    by_contra hne
    have hj : j ≠ Fin.last n := fun h => hne (by rw [h, Fin.val_last])
    have hv := congrArg Fin.val h0
    rw [coe_finRotate_of_ne_last hj, Fin.val_zero] at hv
    omega
  · intro hv
    rw [show j = Fin.last n from Fin.ext (by rw [Fin.val_last]; omega), finRotate_last]

set_option maxHeartbeats 2000000 in
theorem prescribed_intervals_on_winding_intervals
    (d δ ε ν τ γ : ℝ) (hν : 0 < ν) (hWidth : ε+ν ≤ τ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hτγ : 16*τ ≤ γ) (hγ : γ ≤ 1) (hd : 2*ε < d)
    (hCost : ν ≤ (d-2*ε)*τ) (hDegrees : γ ≤ d-2*ε) (hTol : 2*δ ≤ ε) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] {K l q : ℕ}
      (G G₀ : Digraph V) (Z : Finset V)
      (R : Fin l → Digraph (Fin q)) (P : Fin (l*q) → Finset V)
      (C : Fin K × Fin (l*q) → Finset V)
      (m r e endpointCap routeCap : ℕ) (ε₀ a η : ℝ) (hq : 0 < q)
      (own : Fin r → Fin K × Fin l → Digraph V) (endpoint : Fin r → Fin K × Fin l → Bool × Z → V),
      let loss := endpointCap+(routeCap+2)+2*endpointCap
      let localCell (j : Fin K × Fin l) (t : Fin q) := C (j.1,intervalPosition j.2 t)
      let eligible (j : Fin K × Fin l) :=
        (windingEndpointPositions (⟨0,hq⟩ : Fin q)).biUnion (localCell j)
      0 < K → 2 ≤ l → (∀ x y, x ∉ Z → y ∉ Z → (G₀.Adj x y ↔ G.Adj x y)) →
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
        (∀ x y, H.Adj x y → (x ∈ Z ∨ y ∈ Z) → ∃ b : Fin r, b.val < t.val ∧ ∃ i', (own b i').Adj x y) →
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
      K*ε₀ ≤ η → 2*(ε₀+a) ≤ η → (r:ℝ) ≤ a*((m:ℝ)*η) →
      η < d-ε₀-a → (m:ℝ)*η ≤ (e:ℝ)+1 →
      0 < δ → δ ≤ 1 → 2*ε₀ ≤ d →
      2*(max 2 (K:ℝ)*ε₀+a) ≤ δ → (r:ℝ) ≤ a*((m:ℝ)*δ) →
      (∀ j i h, (R j).Adj i h →
        IsUniform G₀ ε₀ (P (intervalPosition j i)) (P (intervalPosition j h)) ∧
          d ≤ density G₀ (P (intervalPosition j i)) (P (intervalPosition j h))) →
      (∀ i, IsLowerSuperregularPair G₀ ε₀ d (P i) (P (finRotate (l*q) i))) →
      let U (j : Fin K × Fin l) := univ.biUnion (localCell j)
      let S (j : Fin K × Fin l) := localCell j ⟨0,hq⟩
      let next : Equiv.Perm (Fin K × Fin l) := Equiv.prodCongr (Equiv.refl (Fin K)) (finRotate l)
      ∃ F : Fin r → ∀ j, OriginalInterval G Z (U j ∪ S (next j)) (S j) (S (next j)),
        Pairwise (fun i i' => Disjoint (⨆ j, (F i j).digraph) (⨆ j, (F i' j).digraph)) ∧
        (∀ t j, (F t j).digraph ≤ G \ reservedElsewhere G (own t j) Z) ∧
        ∀ x, let dd := if x ∈ Z then (Fintype.card (Fin K)*l)*r else r
          inDegree (⨆ t, ⨆ j, (F t j).digraph) x = dd ∧
            outDegree (⨆ t, ⨆ j, (F t j).digraph) x = dd := by
  classical
  obtain ⟨N,hN⟩ := exists_original_interval_after_prefix_deletion_of_endpoints_ordinary.{u}
    d δ ε ν τ γ hν hWidth hε hε1 hτγ hγ hd hCost hDegrees hTol
  refine ⟨N,?_⟩
  intro V _ K l q G G₀ Z R P C m r e endpointCap routeCap ε₀ a η hq own endpoint loss C' E
    hK hl hG₀ hDis hCover hSize hPSize hCP hPZ hRefIn hRefOut hCapZ hEInj hEPos hAvail hRoom hLoop hRoutes
    hm hMin hHall hPay hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1 hFloor hSTol hSLoss hReg hSup U S next
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨hPart,hApart,hUnion⟩ := winding_styled_interval_partition C hl (Nat.succ_pos n) m hDis hSize
  refine exists_prescribed_rounds G Z C (Nat.succ_pos n) hl m hSize hDis hCover own ?_
  intro tr j H hHG hOwnH hLoss hLossZ
  have ht : tr.val < r := tr.isLt
  let key (i : Fin (n+1)) := (j.1,intervalPosition j.2 i)
  let lastKey := ((next j).1,intervalPosition (next j).2 (0 : Fin (n+1)))
  let B (i : Fin (n+1)) := P (key i).2
  let T := C lastKey
  let Bₜ := P lastKey.2
  have hOrd (x : V) (hx : x ∉ Z) : inDegree H x ≤ r ∧ outDegree H x ≤ r :=
    ⟨(hLoss x hx).1.trans ht.le,(hLoss x hx).2.trans ht.le⟩
  have hExc (x : V) (hx : x ∈ Z) : inDegree H x ≤ K*l*r ∧ outDegree H x ≤ K*l*r := by
    have hh := hLossZ x hx
    rw [Fintype.card_fin] at hh
    have he : tr.val*(K*l) ≤ K*l*r := by rw [mul_comm (K*l) r]; exact Nat.mul_le_mul_right _ ht.le
    exact ⟨hh.1.trans he,hh.2.trans he⟩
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
  have hLocal := hN (n := n) G G₀ H (R j.2) Z Bₜ T B (C' j)
    K m e endpointCap routeCap r (K*l*r) (reservedElsewhere G (own tr j) Z) ε₀ a η
  exact ⟨Classical.choice <| hLocal hHG hG₀ hOrd hExc hDis' hDisT hAZ
    (fun i => hSize (key i)) (hSize lastKey) (fun i => hPSize (key i).2) (hPSize lastKey.2)
    (fun i => hCP (key i)) (hCP lastKey) (fun i => hPZ (key i).2) (hPZ lastKey.2)
    (fun i => hRefIn (key i)) (fun i => hRefOut (key i)) (hRefOut lastKey)
    (fun x y h => reservedElsewhere_exceptional G (own tr j) Z x y h)
    (endpoint tr j) (hEInj tr j) (hEPos tr j) (hAvail tr j H hHG hOwnH) hECap
    hRoom (hLoop j.2) (hRoutes j.2) hm hMin hHall hPay
    hK hε₀ ha hη hη1 hScale hCTol hCLoss hGap hCut hδ hδ1 hFloor
    hSTol hSLoss (hReg j.2) hSucc⟩


end CKLOT
