/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllConsistent
public import CKLOTTwoCliques.TwoCliques.ExtendSystems
public import OverfullWork.RealRobustOrderedHamilton

/-!
# Consistent Hamilton cycles through a fictive matching (ordered contraction, Lemma 5.4.5 route)

* `exists_ordered_hamilton_through_matching`: a robust outexpander `D` with linear semidegrees
  and a small matching of arcs `b i → a i` of `D` has a Hamilton cycle containing all these arcs
  and visiting the tails `b 0, b 1, …, b ℓ` in this order. As in Lemma 5.4.5 of the memoir (and
  in PALOMAR-2026-11-22-000032's `exists_hamilton_through_matching`), each arc is contracted to a
  vertex (`pairedContraction`); the contracted digraph is a robust outexpander, and the
  Hamilton cycle visiting prescribed vertices in a prescribed order
  (`exists_ordered_hamilton_threshold` of 000032, Theorem 5.1.2) is expanded back.
* `exists_perm_of_cycChain`: a cyclic enumeration of a finite type gives a single-orbit
  permutation (`List.formPerm`).
* `exists_ordered_side_cycle_through_matching`: if every vertex of `A` has at least `(3/4)|A|`
  neighbours in `A`, then for every small directed matching `M` on `A` and every `ℓ` there is a
  Hamilton cycle on `A` through `M` (other arcs edges of `G`) visiting the tails of
  `M 0, …, M ℓ` in this order, in the format of `exists_ham_of_side_cycles_ell`.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.DirectedRobustExpansion OverfullWork.DirectedEndpointContraction
  OverfullWork.DirectedAbsorbingLadder OverfullWork.DirectedListRoutes
open scoped Classical

universe u

theorem map_sublist_flatMap {α β : Type*} (g : α → β) (t : α → List β) :
    ∀ l : List α, (l.map g).Sublist (l.flatMap fun w => g w :: t w)
  | [] => List.Sublist.slnil
  | w :: l => by
    rw [List.map_cons, List.flatMap_cons]
    exact List.Sublist.cons₂ _
      ((map_sublist_flatMap g t l).trans (List.sublist_append_right _ _))

theorem cycChain_iff_getElem {α : Type*} {R : α → α → Prop} {L : List α} :
    CycChain R L ↔ ∀ i (hi : i < L.length),
      R L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  rcases L with _ | ⟨x, L⟩
  · simp [CycChain]
  · unfold CycChain
    rw [List.isChain_iff_getElem]
    simp only [List.length_append, List.length_cons, List.take_succ_cons, List.take_zero,
      List.length_nil]
    constructor
    · intro h i hi
      have h1 := h i (by omega)
      rcases Nat.lt_or_ge (i + 1) (L.length + 1) with hi' | hi'
      · simp only [Nat.mod_eq_of_lt hi']
        rw [List.getElem_append_left hi, List.getElem_append_left hi'] at h1
        exact h1
      · have hi2 : i + 1 = L.length + 1 := by omega
        rw [List.getElem_append_left hi,
          List.getElem_append_right (by simp only [List.length_cons]; omega)] at h1
        simp only [List.length_cons, hi2, Nat.sub_self, List.getElem_singleton] at h1
        simp only [hi2, Nat.mod_self]
        exact h1
    · intro h i hi
      rcases Nat.lt_or_ge (i + 1) (L.length + 1) with hi' | hi'
      · have h1 := h i (by omega)
        simp only [Nat.mod_eq_of_lt hi'] at h1
        rw [List.getElem_append_left (by simp only [List.length_cons]; omega),
          List.getElem_append_left (by simp only [List.length_cons]; omega)]
        exact h1
      · have hi2 : i + 1 = L.length + 1 := by omega
        have h1 := h i (by omega)
        simp only [hi2, Nat.mod_self] at h1
        rw [List.getElem_append_left (by simp only [List.length_cons]; omega),
          List.getElem_append_right (by simp only [List.length_cons]; omega)]
        simp only [List.length_cons, hi2, Nat.sub_self, List.getElem_singleton]
        exact h1

/-- A cyclic enumeration of a finite type following `R` is the orbit of a permutation with a
single cycle, whose arcs follow `R`. -/
theorem exists_perm_of_cycChain {S : Type*} [DecidableEq S] {R : S → S → Prop} {L : List S}
    (hL : L.Nodup) (hall : ∀ x, x ∈ L) (hR : CycChain R L) :
    ∃ σ : Equiv.Perm S, (∀ x y, σ.SameCycle x y) ∧ (∀ x, R x (σ x)) ∧
      CycChain (fun x y => σ x = y) L := by
  refine ⟨L.formPerm, fun x y => ?_, fun x => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall x)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hall y)
    refine ⟨((j + L.length - i : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, List.formPerm_pow_apply_getElem _ hL]
    congr 1
    rw [show i + (j + L.length - i) = j + L.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall x)
    rw [List.formPerm_apply_getElem _ hL]
    exact (cycChain_iff_getElem.mp hR) i hi
  · rw [cycChain_iff_getElem]
    intro i hi
    exact List.formPerm_apply_getElem _ hL i hi

/-- **Hamilton cycle through a matching, visiting the first arcs in order** (the ordered
contraction of Lemma 5.4.5). The cycle is a cyclic list `T` whose consecutive pairs are arcs of
`D`, leaving each `b i` only towards `a i`. -/
theorem exists_ordered_hamilton_through_matching (ν τ α : ℝ) (hν : 0 < ν) (hν32 : ν ≤ 1 / 32)
    (hντ : ν ≤ τ) (hτα : 256 * τ ≤ α) (hα : α ≤ 1) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N ≤ Fintype.card V → IsRealRobust D ν τ →
      (∀ v, α * (Fintype.card V : ℝ) ≤ (inDegree D v : ℝ)) →
      (∀ v, α * (Fintype.card V : ℝ) ≤ (outDegree D v : ℝ)) →
      ∀ (p : ℕ), (p : ℝ) ≤ ν ^ 4 * (Fintype.card V : ℝ) →
      ∀ (a b : Fin p → V), Function.Injective a → Function.Injective b →
        (∀ i j, a i ≠ b j) → (∀ i, D.Adj (b i) (a i)) →
      ∀ (ℓ : ℕ) (hℓ : ℓ + 1 ≤ p),
      ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T) ∧
        CycChain (fun v w => D.Adj v w ∧ ∀ i, v = b i → w = a i) T ∧
        (List.ofFn fun j : Fin (ℓ + 1) => b (Fin.castLE hℓ j)).Sublist T := by
  obtain ⟨N₀, hHam⟩ :=
    OverfullWork.DirectedPrescribedVertexPath.exists_ordered_hamilton_threshold.{u}
      (ν / 2) (2 * τ) (α / 2) (by positivity) (by linarith) (by linarith) (by linarith)
      (by linarith)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (16 / ν)
  refine ⟨max (2 * N₀) N₁, ?_⟩
  intro V _ D hn hR hIn hOut p hp a b ha hb hab hEdges ℓ hℓ
  let W := Outside (pairedSet a b) ⊕ Fin p
  let H := pairedContraction D a b ha hb (Equiv.refl (Fin p))
  have hLarge : 16 ≤ ν * (Fintype.card V : ℝ) := by
    have hCast : (N₁ : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (show N₁ ≤ Fintype.card V by omega)
    rw [mul_comm]
    exact (div_le_iff₀ hν).mp (hN₁.trans hCast)
  have hOrder : 2 ≤ τ * (Fintype.card V : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hντ (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)
    linarith
  have hRob := paired_contraction_robust D a b ha hb hab (Equiv.refl (Fin p)) ν τ
    hν (by linarith) (hν.trans_le hντ) hLarge hOrder hp hR
  obtain ⟨hi, ho⟩ := paired_contraction_semidegrees D a b ha hb hab (Equiv.refl (Fin p)) ν α
    hν (by linarith) (by linarith) hLarge hp hIn hOut
  have hCard : Fintype.card W + p = Fintype.card V := paired_carrier_card a b ha hb hab
  have hp' : 2 * p ≤ Fintype.card V := by
    have h := card_le_univ (pairedSet a b)
    rw [pairedSet_card a b ha hb hab] at h
    exact h
  -- the marks: the contracted arcs `0, …, ℓ`
  let mk : Fin (ℓ + 1) → W := fun j => Sum.inr (Fin.castLE hℓ j)
  have hmk : Function.Injective mk := fun i j h =>
    Fin.castLE_injective hℓ (Sum.inr_injective h)
  have hnd : (mk 0 :: List.ofFn fun j : Fin ℓ => mk j.succ).Nodup := by
    rw [← List.ofFn_succ]
    exact List.nodup_ofFn.mpr hmk
  have hcount : ((List.ofFn fun j : Fin ℓ => mk j.succ).length : ℝ) ≤
      (ν / 2) ^ 3 * (Fintype.card W : ℝ) := by
    rw [List.length_ofFn]
    have h1 : (ℓ : ℝ) + 1 ≤ p := by exact_mod_cast hℓ
    have h2 : (Fintype.card V : ℝ) = Fintype.card W + p := by exact_mod_cast hCard.symm
    have hw : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hν3 : 0 ≤ ν ^ 3 := by positivity
    have hν4 : ν ^ 4 ≤ 1 / 2 := by
      have : ν ^ 4 ≤ (1 / 32) ^ 4 := pow_le_pow_left₀ hν.le hν32 4
      norm_num at this ⊢
      linarith
    have hp2 : (p : ℝ) ≤ 2 * ν ^ 4 * Fintype.card W := by
      rw [h2] at hp
      nlinarith [mul_le_mul_of_nonneg_right hν4 hp0]
    have h3 : 2 * ν ^ 4 * (Fintype.card W : ℝ) ≤ (ν / 2) ^ 3 * Fintype.card W := by
      have e1 : 2 * ν ^ 4 * (Fintype.card W : ℝ) = (2 * ν) * (ν ^ 3 * Fintype.card W) := by ring
      have e2 : (ν / 2) ^ 3 * (Fintype.card W : ℝ) = (1 / 8) * (ν ^ 3 * Fintype.card W) := by
        ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hν3 hw)
    linarith
  obtain ⟨T, hND, hAll, hHead, hChain, hSub⟩ := hHam H (by change N₀ ≤ Fintype.card W; omega)
    hRob hi ho (mk 0) _ hnd hcount
  -- expanding the contracted arcs
  let K : Digraph V := ⟨fun v w => D.Adj v w ∧ ∀ i, v = b i → w = a i⟩
  let P : W → PathRequest K := fun w =>
    match w with
    | .inl v => ⟨v.val, v.val, [], ⟨.singleton _, rfl⟩, by simp⟩
    | .inr i =>
      ⟨b i, a i, [a i],
        ⟨List.IsChain.cons_cons ⟨hEdges i, fun j h => congrArg a (hb h)⟩ (.singleton _), rfl⟩,
        by simp [Ne.symm (hab i i)]⟩
  have hSource (w : W) : (P w).source = incomingRepresentative a b hb w := by cases w <;> rfl
  have hTarget (w : W) :
      (P w).target = outgoingRepresentative a b ha (Equiv.refl (Fin p)) w := by
    cases w <;> rfl
  have hTargetOff (w : W) (i : Fin p) : (P w).target ≠ b i := by
    cases w with
    | inl v =>
      intro h
      exact v.prop (by
        rw [show v.val = b i from h]
        exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
    | inr j => exact hab j i
  have hCh : (T ++ [mk 0]).IsChain (fun x y => K.Adj (P x).target (P y).source) := by
    apply hChain.imp
    intro x y h
    refine ⟨?_, fun i hi => (hTargetOff x i hi).elim⟩
    rw [hSource, hTarget]
    exact h.2
  have hpa : ∀ v, v ∈ pairedSet a b → (∃ i, v = a i) ∨ ∃ i, v = b i := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact Or.inl ⟨i, rfl⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨i, rfl⟩
  have hamem : ∀ i, a i ∈ pairedSet a b := fun i =>
    mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have hbmem : ∀ i, b i ∈ pairedSet a b := fun i =>
    mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
  have hvert : ∀ w : W, ∀ v ∈ (P w).vertices,
      (∃ x : Outside (pairedSet a b), w = .inl x ∧ v = x.val) ∨
        ∃ i, w = .inr i ∧ (v = b i ∨ v = a i) := by
    intro w v hv
    cases w with
    | inl x => exact Or.inl ⟨x, rfl, List.mem_singleton.mp hv⟩
    | inr i =>
      have : v = b i ∨ v = a i := by simpa [P, PathRequest.vertices] using hv
      exact Or.inr ⟨i, rfl, this⟩
  have hDis (x y : W) (hxy : x ≠ y) : List.Disjoint (P x).vertices (P y).vertices := by
    intro v hv hv'
    rcases hvert x v hv with ⟨x', rfl, rfl⟩ | ⟨i, rfl, hi⟩ <;>
      rcases hvert y _ hv' with ⟨y', rfl, hy⟩ | ⟨j, rfl, hj⟩
    · exact hxy (congrArg Sum.inl (Subtype.ext hy))
    · rcases hj with h | h
      · exact x'.prop (by rw [h]; exact hbmem j)
      · exact x'.prop (by rw [h]; exact hamem j)
    · rcases hi with h | h
      · exact y'.prop (by rw [← hy, h]; exact hbmem i)
      · exact y'.prop (by rw [← hy, h]; exact hamem i)
    · rcases hi with h | h <;> rcases hj with h' | h'
      · exact hxy (congrArg Sum.inr (hb (h.symm.trans h')))
      · exact hab j i (h'.symm.trans h)
      · exact hab i j (h.symm.trans h')
      · exact hxy (congrArg Sum.inr (ha (h.symm.trans h')))
  have hCover (v : V) : ∃ w, v ∈ (P w).vertices := by
    by_cases h : v ∈ pairedSet a b
    · rcases hpa v h with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨Sum.inr i, by simp [P, PathRequest.vertices]⟩
      · exact ⟨Sum.inr i, by simp [P, PathRequest.vertices]⟩
    · exact ⟨Sum.inl ⟨v, h⟩, by simp [P, PathRequest.vertices]⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = mk 0 :: T' := by
    cases T with
    | nil => simp at hHead
    | cons y T' =>
      have : y = mk 0 := by simpa using hHead
      exact ⟨T', by rw [this]⟩
  have hchain := OverfullWork.DirectedReserveStitching.chain_of_blocks K
    (fun w => (P w).vertices) (fun w => (P w).source) (fun w => (P w).target)
    (fun _ => rfl) (fun w => (P w).route.2) (fun w => (P w).route.1) (mk 0) (mk 0 :: T') hCh
  refine ⟨(mk 0 :: T').flatMap fun w => (P w).vertices,
    List.nodup_flatMap.mpr ⟨fun w _ => (P w).simple, hND.imp fun h => hDis _ _ h⟩,
    fun v => ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hCover v
    exact List.mem_flatMap.mpr ⟨w, hAll w, hw⟩
  · unfold CycChain
    have htake : ((mk 0 :: T').flatMap fun w => (P w).vertices).take 1 = [(P (mk 0)).source] := by
      simp [List.flatMap_cons, PathRequest.vertices]
    rw [htake]
    exact hchain
  · have hmap : (List.ofFn fun j : Fin (ℓ + 1) => b (Fin.castLE hℓ j)) =
        (mk 0 :: List.ofFn fun j : Fin ℓ => mk j.succ).map fun w => (P w).source := by
      rw [← List.ofFn_succ, List.map_ofFn]
      rfl
    rw [hmap]
    exact (hSub.map _).trans
      (map_sublist_flatMap (fun w => (P w).source) (fun w => (P w).tail) _)

open DenseHamDecomp in
/-- **Consistent Hamilton cycle on a dense side** (Lemma 2.6.2 core, any `ℓ`): if every vertex of
`A` has at least `(3/4)|A|` neighbours in `A`, then for every small directed matching `M` on `A`
there is a Hamilton cycle on `A` through `M`, all of whose other arcs are edges of `G`, which visits
the tails of `M 0, …, M ℓ` in this order (the list `T` is a cyclic enumeration of the cycle). -/
theorem exists_ordered_side_cycle_through_matching :
    ∃ N : ℕ, ∀ {V : Type u} (A : Finset V) (G : SimpleGraph V), N ≤ #A →
      (∀ x : A, (3 / 4 : ℝ) * #A ≤ #(univ.filter fun y : A => G.Adj x y)) →
      ∀ (k : ℕ) (M : Fin k → V × V), (k : ℝ) ≤ (1 / 4000 : ℝ) ^ 4 * #A →
      ∀ (hS : ∀ j, (M j).1 ∈ A ∧ (M j).2 ∈ A),
        Function.Injective (fun j => (M j).1) → Function.Injective (fun j => (M j).2) →
        (∀ i j, (M i).1 ≠ (M j).2) →
      ∀ (ℓ : ℕ) (hℓ : ℓ + 1 ≤ k),
      ∃ σ : Equiv.Perm A, (∀ x y, σ.SameCycle x y) ∧
        (∀ j, (σ ⟨_, (hS j).1⟩ : V) = (M j).2) ∧
        (∀ u : A, (∀ j, (M j).1 ≠ u) → G.Adj u (σ u)) ∧
        ∃ T : List V, T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A) ∧
          CycChain (fun x y => ∃ hx : x ∈ A, (σ ⟨x, hx⟩ : V) = y) T ∧
          (List.ofFn fun j : Fin (ℓ + 1) => (M (Fin.castLE hℓ j)).1).Sublist T := by
  obtain ⟨N, hN⟩ := exists_ordered_hamilton_through_matching.{u}
    (1 / 4000) (1 / 400) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨N, fun {V} A G hA hdeg k M hk hS hinj1 hinj2 hab ℓ hℓ => ?_⟩
  have hcard : Fintype.card A = #A := Fintype.card_coe A
  have hR : OverfullWork.RobustExpansion.IsRealRobust (onSide G A) (1 / 4000) (1 / 400) :=
    isRealRobust_of_minDegree (ε := 1 / 4) (onSide G A) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (fun x => by
        rw [degree_onSide, hcard]
        have := hdeg x
        linarith)
  let D := sideDigraph G A M
  have hdegD (x : A) : (3 / 4 : ℝ) * Fintype.card A ≤ (inDegree D x : ℝ) ∧
      (3 / 4 : ℝ) * Fintype.card A ≤ (outDegree D x : ℝ) := by
    rw [hcard]
    refine ⟨(hdeg x).trans ?_, (hdeg x).trans ?_⟩
    · unfold inDegree inNeighbours
      exact_mod_cast card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact Or.inl (G.adj_comm _ _ |>.mp hu))
    · unfold outDegree
      exact_mod_cast card_le_card (fun u hu => by
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        exact Or.inl hu)
  let a : Fin k → A := fun j => ⟨_, (hS j).2⟩
  let b : Fin k → A := fun j => ⟨_, (hS j).1⟩
  obtain ⟨TA, hTA, hall, hcyc, hsub⟩ := hN D (by rw [hcard]; exact hA)
    (sideDigraph_robust G A M hR) (fun x => (hdegD x).1) (fun x => (hdegD x).2) k
    (by rw [hcard]; exact hk) a b
    (fun i j h => hinj2 (congrArg Subtype.val h)) (fun i j h => hinj1 (congrArg Subtype.val h))
    (fun i j h => hab j i (congrArg Subtype.val h).symm) (fun i => Or.inr ⟨i, rfl, rfl⟩) ℓ hℓ
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := exists_perm_of_cycChain hTA hall hcyc
  refine ⟨σ, hσ1, fun j => congrArg Subtype.val ((hσ2 (b j)).2 j rfl), fun u hu => ?_,
    TA.map Subtype.val, hTA.map Subtype.val_injective, fun v => ?_, ?_, ?_⟩
  · rcases (hσ2 u).1 with h | ⟨j, hj, -⟩
    · exact h
    · exact (hu j hj).elim
  · rw [List.mem_map]
    exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, hall _, rfl⟩⟩
  · unfold CycChain at hσ3 ⊢
    have e : TA.map Subtype.val ++ (TA.map Subtype.val).take 1 =
        (TA ++ TA.take 1).map Subtype.val := by simp
    rw [e, List.isChain_map]
    exact hσ3.imp fun x y h => ⟨x.2, by rw [← h]⟩
  · have := hsub.map Subtype.val
    rw [List.map_ofFn] at this
    exact this

end CKLOT
