/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.RegularBipartite
public import CKLOTTwoCliques.TwoCliques.WaleckiOrders
public import CKLOTTwoCliques.Pairs

/-!
# Sparse reserves between clusters (CKLOT, Lemma 5.3.2(a₅))

`exists_reserves`: if any two distinct clusters `A_a`, `A_b` (of size `m`) of a graph `G` satisfy
`d(v, A_b) ≥ δ` for `v ∈ A_a`, and `m + 2 n r ≤ 2δ`, then there are perfect matchings
`g j a b c : A_a ≃ A_b` (`j < n`, `c < r`) of `G` with `g j b a c = (g j a b c)⁻¹` whose edges
are pairwise distinct. The `j`-th reserve `H_{A,j}` of the memoir is the union of the `g j · · ·`;
it is `r`-regular between any two clusters.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Sparse reserves between clusters.** -/
theorem exists_reserves {K m n r δ : ℕ} (Acl : Fin K → Finset V) (hcard : ∀ a, #(Acl a) = m)
    (hδ : ∀ a b, a ≠ b → ∀ v ∈ Acl a, δ ≤ neighboursIn G (Acl b) v)
    (hsmall : m + 2 * (n * r) ≤ 2 * δ) :
    ∃ g : Fin n → ∀ a b : Fin K, Fin r → (Acl a ≃ Acl b),
      (∀ j a b c (u : Acl a), a ≠ b → G.Adj u (g j a b c u)) ∧
      (∀ j a b c, a ≠ b → g j b a c = (g j a b c).symm) ∧
      (∀ j j' a b c c' (u : Acl a), a ≠ b → (g j a b c u : V) = g j' a b c' u →
        j = j' ∧ c = c') := by
  have hfilter : ∀ a b, a ≠ b → ∀ v ∈ Acl a,
      δ ≤ #((Acl b).filter fun w => G.Adj v w) := by
    intro a b hab v hv
    have := hδ a b hab v hv
    unfold neighboursIn at this
    convert this using 2
    ext w
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    tauto
  have hpair : ∀ a b : Fin K, a < b → ∃ f : Fin (n * r) → (Acl a ≃ Acl b),
      (∀ i (u : Acl a), G.Adj u (f i u)) ∧ (∀ i i', i ≠ i' → ∀ u, f i u ≠ f i' u) := by
    intro a b hab
    have hne : a ≠ b := ne_of_lt hab
    obtain ⟨E, hE, hEU, hEW⟩ := exists_regular_bipartite_small (fun u w => G.Adj u w)
      (hcard a) (hcard b) (fun v hv => by convert hfilter a b hne v hv using 2; exact filter_congr_decidable _ _ _) (fun w hw => by
        have := hfilter b a hne.symm w hw
        convert this using 2
        ext u
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩) hsmall
    obtain ⟨f, hfE, hfdis, -⟩ := exists_matching_decomposition (by rw [hcard, hcard]) E
      (fun p hp => ⟨(hE p hp).1, (hE p hp).2.1⟩) hEU hEW
    exact ⟨f, fun i u => (hE _ (hfE i u)).2.2, hfdis⟩
  choose f hfadj hfdis using hpair
  have heq : ∀ a b : Fin K, Nonempty (Acl a ≃ Acl b) := fun a b =>
    ⟨Fintype.equivOfCardEq (by simp [hcard])⟩
  let e : Fin n × Fin r ≃ Fin (n * r) := finProdFinEquiv
  let g : Fin n → ∀ a b : Fin K, Fin r → (Acl a ≃ Acl b) := fun j a b c =>
    if h : a < b then f a b h (e (j, c))
    else if h' : b < a then (f b a h' (e (j, c))).symm
    else (heq a b).some
  have hg_lt : ∀ j a b c (h : a < b), g j a b c = f a b h (e (j, c)) := by
    intro j a b c h; simp only [g, h, ↓reduceDIte]
  have hg_gt : ∀ j a b c (h : b < a), g j a b c = (f b a h (e (j, c))).symm := by
    intro j a b c h
    have h' : ¬ a < b := lt_asymm h
    simp only [g, h', h, ↓reduceDIte]
  refine ⟨g, fun j a b c u hab => ?_, fun j a b c hab => ?_, fun j j' a b c c' u hab h => ?_⟩
  · rcases lt_or_gt_of_ne hab with h | h
    · rw [hg_lt j a b c h]; exact hfadj a b h _ u
    · rw [hg_gt j a b c h]
      have := hfadj b a h (e (j, c)) ((f b a h (e (j, c))).symm u)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
  · rcases lt_or_gt_of_ne hab with h | h
    · rw [hg_lt j a b c h, hg_gt j b a c h]
    · rw [hg_lt j b a c h, hg_gt j a b c h, Equiv.symm_symm]
  · have key : ∀ x y : Fin n × Fin r, x = y → x.1 = y.1 ∧ x.2 = y.2 := fun x y h => ⟨by rw [h],
      by rw [h]⟩
    rcases lt_or_gt_of_ne hab with hl | hl
    · rw [hg_lt j a b c hl, hg_lt j' a b c' hl] at h
      by_contra hne
      have hne' : e (j, c) ≠ e (j', c') := fun h' => hne (by
        have := e.injective h'
        simp only [Prod.mk.injEq] at this
        exact this)
      exact hfdis a b hl _ _ hne' u (Subtype.ext h)
    · rw [hg_gt j a b c hl, hg_gt j' a b c' hl] at h
      by_contra hne
      have hne' : e (j, c) ≠ e (j', c') := fun h' => hne (by
        have := e.injective h'
        simp only [Prod.mk.injEq] at this
        exact this)
      have h2 := Subtype.ext h
      set w := (f b a hl (e (j, c))).symm u
      have h3 : (f b a hl (e (j', c'))).symm u = w := h2.symm
      have h4 : f b a hl (e (j, c)) w = u := Equiv.apply_symm_apply _ _
      have h5 : f b a hl (e (j', c')) w = u := by
        rw [← h3]; exact Equiv.apply_symm_apply _ _
      exact hfdis b a hl _ _ hne' w (h4.trans h5.symm)

section Reserved

variable {G}
variable {K n r : ℕ} {Acl : Fin K → Finset V} (g : Fin n → ∀ a b : Fin K, Fin r → (Acl a ≃ Acl b))

/-- `uw` is an edge of one of the reserves. -/
def IsReserved (u w : V) : Prop :=
  ∃ j a b c, ∃ hu : u ∈ Acl a, a ≠ b ∧ (g j a b c ⟨u, hu⟩ : V) = w

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem IsReserved.symm (hsymm : ∀ j a b c, a ≠ b → g j b a c = (g j a b c).symm) {u w : V}
    (h : IsReserved g u w) : IsReserved g w u := by
  obtain ⟨j, a, b, c, hu, hab, rfl⟩ := h
  refine ⟨j, b, a, c, (g j a b c ⟨u, hu⟩).2, hab.symm, ?_⟩
  rw [hsymm j a b c hab]
  simp

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem IsReserved.adj (hadj : ∀ j a b c (u : Acl a), a ≠ b → G.Adj u (g j a b c u)) {u w : V}
    (h : IsReserved g u w) : G.Adj u w := by
  obtain ⟨j, a, b, c, hu, hab, rfl⟩ := h
  exact hadj j a b c ⟨u, hu⟩ hab

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A vertex has exactly `n r` reserved neighbours in every other cluster. -/
theorem card_reserved (hdisj : Pairwise fun a b => Disjoint (Acl a) (Acl b))
    (hgdis : ∀ j j' a b c c' (u : Acl a), a ≠ b → (g j a b c u : V) = g j' a b c' u →
      j = j' ∧ c = c') {a b : Fin K} (hab : a ≠ b) {v : V} (hv : v ∈ Acl a) :
    #((Acl b).filter fun w => IsReserved g v w) = n * r := by
  have hnr : n * r = #(univ : Finset (Fin n × Fin r)) := by simp
  rw [hnr]
  symm
  refine card_bij (fun jc _ => (g jc.1 a b jc.2 ⟨v, hv⟩ : V)) (fun jc _ => ?_)
    (fun x _ y _ h => ?_) (fun w hw => ?_)
  · simp only [mem_filter]
    exact ⟨(g jc.1 a b jc.2 ⟨v, hv⟩).2, jc.1, a, b, jc.2, hv, hab, rfl⟩
  · obtain ⟨h1, h2⟩ := hgdis x.1 y.1 a b x.2 y.2 ⟨v, hv⟩ hab h
    exact Prod.ext h1 h2
  · simp only [mem_filter] at hw
    obtain ⟨hwb, j, a', b', c, hu, hab', hw⟩ := hw
    have ha : a' = a := by
      by_contra h
      exact disjoint_left.mp (hdisj h) hu hv
    subst ha
    have hb : b' = b := by
      by_contra h
      exact disjoint_left.mp (hdisj h) (hw ▸ (g j a' b' c ⟨v, hu⟩).2) hwb
    subst hb
    exact ⟨(j, c), mem_univ _, hw⟩

end Reserved

end CKLOT
