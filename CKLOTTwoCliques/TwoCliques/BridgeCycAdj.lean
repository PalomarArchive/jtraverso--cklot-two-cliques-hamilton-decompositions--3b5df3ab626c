/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.ExtendHES

@[expose] public section

/-!
# The edge relations of a decomposition into Hamilton cycles are exactly the cycle edges

The decompositions of this project (`exists_approx_decomposition`, `exists_extend_hes`,
`corollary_2_9_5`) output cyclic lists `T c` together with symmetric, pairwise disjoint edge
relations `E c` such that consecutive vertices of `T c` are `E c`-related (`CycChain`). This file
proves the converse direction.

* `CycAdj L u v`: `u`, `v` are consecutive (in either order) in the cyclic list `L`.
* `cycChain_cycAdj`, `CycChain.cycAdj_le`: `CycAdj L` is the least symmetric relation along which
  `L` is a cyclic chain.
* `cycAdj_iff_of_card_le` (degree counting): if the `E c` are pairwise disjoint, every `T c` is a
  Hamilton cycle on the same set `W` (`|W| ≥ 3`), and in the union of the `E c` every vertex of
  `W` has at most `2·#labels` neighbours, then `E c u v ↔ CycAdj (T c) u v`.
* `exists_approx_decomposition_exact`, `exists_extend_hes_exact`: the outputs of Lemmas 2.5.4 and
  2.6.2 with `E s = CycAdj (T s)` (restriction of `E s` to the cycle edges).
* `cor295_output_exact`: for the output of `corollary_2_9_5`, if every vertex of
  `A ∪ B ∪ V₀` has degree at most `2·#labels` in `H + Grob + ⋃ J`, then each `E c` is exactly the
  edge set of the Hamilton cycle `Tc c`.
-/

namespace CKLOT

open Finset
open scoped Classical

universe u

section CycAdj

variable {α : Type*}

/-- `u` and `v` are consecutive, in either order, in the cyclic list `L`. -/
def CycAdj (L : List α) (u v : α) : Prop :=
  ∃ i : Fin L.length, (L.get i = u ∧ L.get (finRotate _ i) = v) ∨
    (L.get i = v ∧ L.get (finRotate _ i) = u)

theorem CycAdj.symm {L : List α} {u v : α} (h : CycAdj L u v) : CycAdj L v u := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

theorem val_finRotate {n : ℕ} (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then (0 : ℕ) else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    have : (i = Fin.last n) ↔ ((i : ℕ) + 1 = n + 1) := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    by_cases h : (i : ℕ) + 1 = n + 1
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]

/-- A cyclic chain, stated with indices. -/
theorem cycChain_iff_get {R : α → α → Prop} {L : List α} :
    CycChain R L ↔ ∀ i : Fin L.length, R (L.get i) (L.get (finRotate _ i)) := by
  constructor
  · intro h i
    unfold CycChain at h
    rw [List.isChain_iff_getElem] at h
    have hi := i.isLt
    have hpos : 0 < L.length := by omega
    have hlen : (L ++ L.take 1).length = L.length + 1 := by
      rw [List.length_append, List.length_take]
      omega
    have h' := h i (by rw [hlen]; omega)
    rw [List.getElem_append_left hi] at h'
    rw [List.get_eq_getElem, List.get_eq_getElem]
    have hr := val_finRotate i
    by_cases hl : (i : ℕ) + 1 = L.length
    · rw [if_pos hl] at hr
      rw [List.getElem_append_right (by omega)] at h'
      simp only [hl, Nat.sub_self, List.getElem_take] at h'
      have : L[(finRotate L.length i : ℕ)] = L[0] := by simp only [hr]
      rw [this]
      exact h'
    · rw [if_neg hl] at hr
      rw [List.getElem_append_left (by omega)] at h'
      have : L[(finRotate L.length i : ℕ)] = L[(i : ℕ) + 1] := by simp only [hr]
      rw [this]
      exact h'
  · intro h
    unfold CycChain
    rw [List.isChain_iff_getElem]
    intro j hj
    have hlen : (L ++ L.take 1).length ≤ L.length + 1 := by
      rw [List.length_append, List.length_take]
      omega
    have hjL : j < L.length := by omega
    have h' := h ⟨j, hjL⟩
    rw [List.get_eq_getElem, List.get_eq_getElem] at h'
    rw [List.getElem_append_left hjL]
    have hr := val_finRotate (⟨j, hjL⟩ : Fin L.length)
    simp only at hr
    by_cases hl : j + 1 = L.length
    · rw [if_pos hl] at hr
      rw [List.getElem_append_right (by omega)]
      simp only [hl, Nat.sub_self, List.getElem_take]
      have : L[(finRotate L.length ⟨j, hjL⟩ : ℕ)] = L[0] := by simp only [hr]
      rw [this] at h'
      exact h'
    · rw [if_neg hl] at hr
      rw [List.getElem_append_left (by omega)]
      have : L[(finRotate L.length ⟨j, hjL⟩ : ℕ)] = L[j + 1] := by simp only [hr]
      rw [this] at h'
      exact h'

/-- Every cyclic list is a cyclic chain along its own consecutive pairs. -/
theorem cycChain_cycAdj (L : List α) : CycChain (CycAdj L) L :=
  cycChain_iff_get.mpr fun i => ⟨i, Or.inl ⟨rfl, rfl⟩⟩

/-- `CycAdj L` is contained in every symmetric relation along which `L` is a cyclic chain. -/
theorem CycChain.cycAdj_le {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {L : List α}
    (h : CycChain R L) {u v : α} (huv : CycAdj L u v) : R u v := by
  obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
  · exact cycChain_iff_get.mp h i
  · exact hR _ _ (cycChain_iff_get.mp h i)

theorem finRotate_finRotate_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  rw [val_finRotate, val_finRotate] at h'
  have hi := i.isLt
  split_ifs at h' <;> omega

/-- In a cyclic list without repetitions of length at least `3`, every vertex has two distinct
neighbours. -/
theorem exists_two_cycAdj {L : List α} (hL : L.Nodup) (hlen : 3 ≤ L.length) {v : α}
    (hv : v ∈ L) : ∃ a b, a ≠ b ∧ CycAdj L v a ∧ CycAdj L v b := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
  refine ⟨L.get (finRotate _ i), L.get ((finRotate _).symm i), ?_, ⟨i, Or.inl ⟨rfl, rfl⟩⟩,
    ⟨(finRotate _).symm i, Or.inr ⟨rfl, by rw [Equiv.apply_symm_apply]⟩⟩⟩
  intro h
  have hinj := List.nodup_iff_injective_get.mp hL h
  have : finRotate L.length (finRotate L.length ((finRotate L.length).symm i)) =
      (finRotate L.length).symm i := by
    rw [Equiv.apply_symm_apply]
    exact hinj
  exact finRotate_finRotate_ne hlen _ this

end CycAdj

/-- **Degree counting.** Let the `T c` be Hamilton cycles on `W` (`|W| ≥ 3`) along pairwise
disjoint symmetric relations `E c` living on `W`. If in the union of the `E c` every vertex of `W`
has at most `2·#labels` neighbours, then every `E c` is exactly the set of consecutive pairs of
`T c`. -/
theorem cycAdj_iff_of_card_le {ι V : Type*} [Fintype ι] [Fintype V] (W : Finset V)
    (T : ι → List V) (E : ι → V → V → Prop) (hW : 3 ≤ #W)
    (hT : ∀ c, (T c).Nodup ∧ (∀ v, v ∈ T c ↔ v ∈ W) ∧ CycChain (E c) (T c))
    (hsymm : ∀ c u v, E c u v → E c v u)
    (hdisj : ∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v)
    (hEW : ∀ c u v, E c u v → u ∈ W)
    (hdeg : ∀ v ∈ W, #(univ.filter fun u => ∃ c, E c v u) ≤ 2 * Fintype.card ι) :
    ∀ c u v, E c u v ↔ CycAdj (T c) u v := by
  have hle : ∀ c u v, CycAdj (T c) u v → E c u v := fun c u v h =>
    (hT c).2.2.cycAdj_le (hsymm c) h
  intro c u v
  refine ⟨fun h => ?_, hle c u v⟩
  have hu := hEW c u v h
  have hlen : ∀ c', 3 ≤ (T c').length := by
    intro c'
    have : (T c').toFinset = W := by
      ext x
      rw [List.mem_toFinset]
      exact (hT c').2.1 x
    rw [← List.toFinset_card_of_nodup (hT c').1, this]
    exact hW
  have hnb : ∀ c', ∃ a b, a ≠ b ∧ CycAdj (T c') u a ∧ CycAdj (T c') u b := fun c' =>
    exists_two_cycAdj (hT c').1 (hlen c') (((hT c').2.1 u).mpr hu)
  choose a b hab ha hb using hnb
  set N : ι → Finset V := fun c' => univ.filter (E c' u) with hNdef
  have hsub : ∀ c', ({a c', b c'} : Finset V) ⊆ N c' := by
    intro c' x hx
    rw [mem_insert, mem_singleton] at hx
    rw [hNdef, mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨mem_univ _, hle _ _ _ (ha c')⟩
    · exact ⟨mem_univ _, hle _ _ _ (hb c')⟩
  have h2 : ∀ c', 2 ≤ #(N c') := fun c' => by
    calc 2 = #({a c', b c'} : Finset V) := (card_pair (hab c')).symm
      _ ≤ _ := card_le_card (hsub c')
  have hunion : univ.biUnion N = univ.filter fun x => ∃ c', E c' u x := by
    ext x
    simp [hNdef]
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint N := by
    intro c1 _ c2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hNdef, mem_filter] at hx1 hx2
    exact hdisj c1 c2 u x hne hx1.2 hx2.2
  have hsum : ∑ c', #(N c') ≤ 2 * Fintype.card ι := by
    rw [← card_biUnion hpd, hunion]
    exact hdeg u hu
  have hc : #(N c) = 2 := by
    by_contra hne
    have hlt : ∑ _c' : ι, 2 < ∑ c', #(N c') :=
      Finset.sum_lt_sum (fun c' _ => h2 c') ⟨c, mem_univ _, lt_of_le_of_ne (h2 c) (Ne.symm hne)⟩
    rw [sum_const, card_univ, smul_eq_mul] at hlt
    omega
  have hN : N c = {a c, b c} :=
    (Finset.eq_of_subset_of_card_le (hsub c) (by rw [hc, card_pair (hab c)])).symm
  have hv : v ∈ N c := by
    rw [hNdef, mem_filter]
    exact ⟨mem_univ _, h⟩
  rw [hN, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ha c
  · exact hb c

/-- Every vertex of a path of an exceptional cover lies in `A ∪ B ∪ V₀`. -/
theorem IsExcCover.mem_of_mem_toList {V : Type*} [DecidableEq V] {A A₀ B B₀ : Finset V}
    {J : ExcSys V} (hJ : IsExcCover A A₀ B B₀ J) {p : JPath V} (hp : p ∈ J.paths) {x : V}
    (hx : x ∈ p.toList) : x ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
  have hends : p.src ∈ A ∪ B ∧ p.tgt ∈ A ∪ B := by
    simp only [ExcSys.paths, List.mem_append, List.mem_ofFn] at hp
    rcases hp with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact ⟨mem_union_left _ (hJ.pa_src j), mem_union_right _ (hJ.pa_tgt j)⟩
    · exact ⟨mem_union_left _ (hJ.pb_src j), mem_union_right _ (hJ.pb_tgt j)⟩
    · exact ⟨mem_union_left _ (hJ.aa_src k), mem_union_left _ (hJ.aa_tgt k)⟩
    · exact ⟨mem_union_right _ (hJ.bb_src k), mem_union_right _ (hJ.bb_tgt k)⟩
  unfold JPath.toList at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact mem_union_left _ hends.1
  rcases List.mem_append.mp hx with hx | hx
  · exact mem_union_right _ (hJ.inner_mem p hp x hx)
  · rw [List.mem_singleton] at hx
    subst hx
    exact mem_union_left _ hends.2

/-- **The output of Corollary 2.9.5 is an exact decomposition.** For the output `Tc`, `E` of
`corollary_2_9_5` (its six conclusions are the hypotheses `hT`, …, `hJE`), if every vertex of
`A ∪ B ∪ V₀` has at most `2·#labels` neighbours in `H + Grob + ⋃ J` (e.g. the graph is
`2·#labels`-regular there), then each `E c` is exactly the edge set of the Hamilton cycle `Tc c`. -/
theorem cor295_output_exact {ι V : Type*} [Fintype ι] [Fintype V] (G H Grob : SimpleGraph V)
    (A A₀ B B₀ : Finset V) (Jsys : ι → ExcSys V) (hJ : ∀ c, IsExcCover A A₀ B B₀ (Jsys c))
    (hH : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hGrob : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (h3 : 3 ≤ #(A ∪ B ∪ (A₀ ∪ B₀)))
    (hdeg : ∀ v ∈ A ∪ B ∪ (A₀ ∪ B₀), #(univ.filter fun u => H.Adj v u ∨ Grob.Adj v u ∨
      (G.Adj v u ∧ ∃ c, s(v, u) ∈ (Jsys c).edges)) ≤ 2 * Fintype.card ι)
    (Tc : ι → List V) (E : ι → V → V → Prop)
    (hT : ∀ c, (Tc c).Nodup ∧ (∀ v, v ∈ Tc c ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧ CycChain (E c) (Tc c))
    (hsymm : ∀ c u v, E c u v → E c v u)
    (hdisj : ∀ c c' u v, c ≠ c' → E c u v → ¬ E c' u v)
    (hcls : ∀ c u v, E c u v → H.Adj u v ∨ Grob.Adj u v ∨ (G.Adj u v ∧ s(u, v) ∈ (Jsys c).edges))
    (_hcov : ∀ u v, H.Adj u v ∨ Grob.Adj u v → ∃ c, E c u v)
    (_hJE : ∀ c u v, G.Adj u v → s(u, v) ∈ (Jsys c).edges → E c u v) :
    ∀ c u v, E c u v ↔ CycAdj (Tc c) u v := by
  have hside : ∀ u, (u ∈ A ∨ u ∈ B) → u ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    rintro u (h | h)
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
  refine cycAdj_iff_of_card_le _ Tc E h3 hT hsymm hdisj ?_ ?_
  · intro c u v h
    rcases hcls c u v h with h | h | ⟨-, he⟩
    · rcases hH u v h with h | h
      · exact hside u (Or.inl h.1)
      · exact hside u (Or.inr h.1)
    · rcases hGrob u v h with h | h
      · exact hside u (Or.inl h.1)
      · exact hside u (Or.inr h.1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
      exact (hJ c).mem_of_mem_toList hq (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _))
  · intro v hv
    refine le_trans (card_le_card fun u hu => ?_) (hdeg v hv)
    rw [mem_filter] at hu ⊢
    obtain ⟨c, hc⟩ := hu.2
    refine ⟨mem_univ _, ?_⟩
    rcases hcls c v u hc with h | h | ⟨hG, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hG, c, he⟩)

/-- **Lemma 2.5.4 with exact cycle edges**: `exists_approx_decomposition` with
`E s = CycAdj (T s)`. -/
theorem exists_approx_decomposition_exact (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (m Nq P L r : ℕ) (ε₀ θ ρ : ℝ) (A₀ B₀ : Finset V) (Acl Bcl : Fin (2 * K' + 1) → Finset V)
      (J : Fin Nq → ExcSys V) (cA cB : Fin Nq → Fin (2 * K' + 1)) (grp : Fin Nq → Fin K'),
      N ≤ m → IsKMPartition (2 * K' + 1) m ε₀ A₀ B₀ Acl Bcl →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - θ) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ)) →
      (∀ a b, a ≠ b → ∀ v ∈ Bcl a, (1 - θ) * m ≤ (#((Bcl b).filter (G.Adj v ·)) : ℝ)) →
      (∀ s, IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J s) ∧
        (J s).IsLocalized A₀ B₀ (Acl (cA s)) (Bcl (cB s)) ∧ (J s).ℓ = 1) →
      (∀ s, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s t, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      (∀ s, (J s).ℓ + (J s).na ≤ L ∧ (J s).ℓ + (J s).nb ≤ L) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cA s = i) ≤ P) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cB s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ θ → θ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 → ((2 * L : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤ (1 - ((K' * r : ℕ) : ℝ) / m - ρ) * m) →
      256 / p ^ 2 ≤ m →
      ∃ T : Fin Nq → List V, ∃ E : Fin Nq → V → V → Prop,
        (∀ s, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
        (∀ s u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) ∧
        (∀ s u v, E s u v ↔ CycAdj (T s) u v) := by
  obtain ⟨N, hN⟩ := exists_approx_decomposition.{u} K' hK' p hp hp1
  refine ⟨N, ?_⟩
  intro V _ _ G _ m Nq P L r ε₀ θ ρ A₀ B₀ Acl Bcl J cA cB grp hNm hKM hdegA hdegB hJ hlink
    hJdisj hL hPA hPB hPr hθ hθr hPε hLm hρ hρ8 hq hm
  obtain ⟨T, E, hT, hG, hs, hd⟩ := hN G m Nq P L r ε₀ θ ρ A₀ B₀ Acl Bcl J cA cB grp hNm hKM
    hdegA hdegB hJ hlink hJdisj hL hPA hPB hPr hθ hθr hPε hLm hρ hρ8 hq hm
  have hle : ∀ s u v, CycAdj (T s) u v → E s u v := fun s u v h =>
    (hT s).2.2.cycAdj_le (hs s) h
  exact ⟨T, fun s => CycAdj (T s), fun s => ⟨(hT s).1, (hT s).2.1, cycChain_cycAdj _⟩,
    fun s u v h => hG s u v (hle s u v h), fun s u v h => h.symm,
    fun s t u v hst h h' => hd s t u v hst (hle s u v h) (hle t u v h'), fun _ _ _ => Iff.rfl⟩

/-- **Lemma 2.6.2 (HES) with exact cycle edges**: `exists_extend_hes` with
`E s = CycAdj (T s)` for `s < Nq`. -/
theorem exists_extend_hes_exact :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A A₀ B B₀ : Finset V) (Nq : ℕ) (J : ℕ → ExcSys V),
      N ≤ #A → N ≤ #B → Disjoint A B → Disjoint A (A₀ ∪ B₀) → Disjoint B (A₀ ∪ B₀) →
      (∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀)) →
      (∀ v ∈ A, (4/5 : ℝ) * #A ≤ #(A.filter (G.Adj v ·))) →
      (∀ v ∈ B, (4/5 : ℝ) * #B ≤ #(B.filter (G.Adj v ·))) →
      40 * Nq ≤ #A → 40 * Nq ≤ #B →
      (∀ s < Nq, IsExcCover A A₀ B B₀ (J s) ∧ (J s).ℓ = 1) →
      (∀ s < Nq, (((J s).ℓ + (J s).na : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #A ∧
        (((J s).ℓ + (J s).nb : ℕ) : ℝ) ≤ (1/1000 : ℝ)^4 * #B) →
      (∀ s < Nq, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s < Nq, ∀ t < Nq, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      ∃ T : ℕ → List V, ∃ E : ℕ → V → V → Prop,
        (∀ s < Nq, (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
        (∀ s < Nq, ∀ u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s < Nq, ∀ t < Nq, ∀ u v, s ≠ t → E s u v → ¬ E t u v) ∧
        (∀ s u v, E s u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ s(u, v) ∈ (J s).edges) ∧
        (∀ s < Nq, ∀ u v, E s u v ↔ CycAdj (T s) u v) := by
  obtain ⟨N, hN⟩ := exists_extend_hes.{u}
  refine ⟨N, ?_⟩
  intro V _ _ G _ A A₀ B B₀ Nq J hNA hNB hAB hA0 hB0 hcover hdegA hdegB hqA hqB hJ hL hlink hJdisj
  obtain ⟨T, E, hT, hG, hs, hd, hi⟩ := hN G A A₀ B B₀ Nq J hNA hNB hAB hA0 hB0 hcover hdegA
    hdegB hqA hqB hJ hL hlink hJdisj
  -- outside `s < Nq` keep `E s` (it is unconstrained there)
  let E' : ℕ → V → V → Prop := fun s u v => if s < Nq then CycAdj (T s) u v else E s u v
  have hle : ∀ s < Nq, ∀ u v, E' s u v → E s u v := fun s hs' u v h => by
    simp only [E', if_pos hs'] at h
    exact (hT s hs').2.2.cycAdj_le (hs s) h
  refine ⟨T, E', fun s hs' => ⟨(hT s hs').1, (hT s hs').2.1, ?_⟩,
    fun s hs' u v h => hG s hs' u v (hle s hs' u v h), fun s u v h => ?_,
    fun s hs' t ht u v hst h h' => hd s hs' t ht u v hst (hle s hs' u v h) (hle t ht u v h'),
    fun s u v h => ?_, fun s hs' u v => by simp only [E', if_pos hs']⟩
  · simp only [E', if_pos hs']
    exact cycChain_cycAdj _
  · by_cases hs' : s < Nq
    · simp only [E', if_pos hs'] at h ⊢
      exact h.symm
    · simp only [E', if_neg hs'] at h ⊢
      exact hs s u v h
  · by_cases hs' : s < Nq
    · exact hi s u v (hle s hs' u v h)
    · simp only [E', if_neg hs'] at h
      exact hi s u v h

end CKLOT
