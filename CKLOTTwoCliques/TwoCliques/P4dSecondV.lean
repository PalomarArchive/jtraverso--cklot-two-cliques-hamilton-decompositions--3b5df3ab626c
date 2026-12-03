/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.P4dSecondIn

@[expose] public section

/-!
# Theorem 1.3.3, Step 6: Lemma 2.7.5 (v) for the second application

In the case `e(A', B') < D` the first application (Lemma 2.7.5) decomposes all of
`G* = crossGraph (G \ G₀) A B` into `K² L` systems, each a Hamilton exceptional system with exactly
two `A'B'`-edges or a matching exceptional system. The two `A'B'`-edges of such a Hamilton
exceptional system are disjoint (`p4d_twoCross_disjoint`: each of its two `AB`-paths crosses, and
the paths are vertex-disjoint). Hence the `A'B'`-pairs left after removing the systems of
`J_rob` form a union of matchings of size two, one per remaining system, which is condition (v)
of Lemma 2.7.5 for the second application (`second_input_v`; memoir (5) after (2.10.8)).
-/

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A walk from `S` to `T` (`S ∪ T` everything) has an `ST`-edge. -/
theorem p4d_exists_cross_pair {S T : Finset V} (hcov : ∀ v, v ∈ S ∨ v ∈ T) :
    ∀ (l : List V) (x y : V), x ∈ S → y ∈ T →
      ∃ a ∈ S, ∃ b ∈ T, s(a, b) ∈ pathEdges (x :: (l ++ [y]))
  | [], x, y, hx, hy => ⟨x, hx, y, hy, by simp [pathEdges]⟩
  | z :: l, x, y, hx, hy => by
    rcases hcov z with hz | hz
    · obtain ⟨a, ha, b, hb, h⟩ := p4d_exists_cross_pair hcov l z y hz hy
      refine ⟨a, ha, b, hb, ?_⟩
      simp only [List.cons_append, pathEdges, List.mem_cons]
      exact Or.inr (by simpa using h)
    · exact ⟨x, hx, z, hz, by simp [pathEdges]⟩

/-- The two `AB`-paths `pa j`, `pb j` of a system are vertex-disjoint. -/
theorem p4d_pa_pb_disjoint {J : ExcSys V} (h : J.verts.Nodup) (j : Fin J.ℓ) {x : V}
    (h1 : x ∈ (J.pa j).toList) (h2 : x ∈ (J.pb j).toList) : False := by
  have hsub : List.Sublist [J.pa j, J.pb j] J.paths := by
    have ha : List.Sublist [J.pa j] (List.ofFn J.pa) := List.singleton_sublist.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hb : List.Sublist [J.pb j] (List.ofFn J.pb) := List.singleton_sublist.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have hab := ha.append hb
    unfold ExcSys.paths
    exact (hab.trans (List.sublist_append_left _ _)).trans (List.sublist_append_left _ _)
  have hnd : ((J.pa j).toList ++ (J.pb j).toList).Nodup := by
    have := h.sublist ((hsub.map JPath.toList).flatten)
    simpa using this
  exact (List.nodup_append.mp hnd).2.2 x h1 x h2 rfl

/-- **The two `A'B'`-edges of a Hamilton exceptional system with `e_J(A', B') = 2` are
disjoint.** -/
theorem p4d_twoCross_disjoint {A A₀ B B₀ : Finset V} {J : ExcSys V}
    (hJ : IsExcCover A A₀ B B₀ J) (hℓ : 0 < J.ℓ) (hcov : ∀ v, v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B)
    {p q : V × V} (hpq : p ≠ q)
    (hall : ∀ a ∈ A₀ ∪ A, ∀ b ∈ B₀ ∪ B, s(a, b) ∈ J.edges → (a, b) = p ∨ (a, b) = q) :
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  set j : Fin J.ℓ := ⟨0, hℓ⟩
  obtain ⟨a, ha, b, hb, hab⟩ := p4d_exists_cross_pair hcov (J.pa j).inner (J.pa j).src
    (J.pa j).tgt (mem_union_right _ (hJ.pa_src j)) (mem_union_right _ (hJ.pa_tgt j))
  obtain ⟨a', ha', b', hb', hab'⟩ := p4d_exists_cross_pair hcov (J.pb j).inner (J.pb j).src
    (J.pb j).tgt (mem_union_right _ (hJ.pb_src j)) (mem_union_right _ (hJ.pb_tgt j))
  have he : s(a, b) ∈ J.edges := ExcSys.mem_edges.mpr ⟨_, J.mem_paths_pa j, hab⟩
  have he' : s(a', b') ∈ J.edges := ExcSys.mem_edges.mpr ⟨_, J.mem_paths_pb j, hab'⟩
  have hma : a ∈ (J.pa j).toList := mem_of_mem_pathEdges hab a (Sym2.mem_mk_left _ _)
  have hmb : b ∈ (J.pa j).toList := mem_of_mem_pathEdges hab b (Sym2.mem_mk_right _ _)
  have hma' : a' ∈ (J.pb j).toList := mem_of_mem_pathEdges hab' a' (Sym2.mem_mk_left _ _)
  have hmb' : b' ∈ (J.pb j).toList := mem_of_mem_pathEdges hab' b' (Sym2.mem_mk_right _ _)
  have hdisj := fun {x : V} (h1 : x ∈ (J.pa j).toList) (h2 : x ∈ (J.pb j).toList) =>
    p4d_pa_pb_disjoint hJ.nodup j h1 h2
  -- the crossing pairs of the two paths are `p` and `q`, one each
  have key : ((a, b) = p ∧ (a', b') = q) ∨ ((a, b) = q ∧ (a', b') = p) := by
    rcases hall a ha b hb he with h1 | h1 <;> rcases hall a' ha' b' hb' he' with h2 | h2
    · exact absurd (h1.trans h2.symm) fun h => hdisj hma (by
        rw [Prod.mk.injEq] at h; rw [h.1]; exact hma')
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) fun h => hdisj hma (by
        rw [Prod.mk.injEq] at h; rw [h.1]; exact hma')
  rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun h => by simp only at h; subst h; exact hdisj hma hma',
      fun h => by simp only at h; subst h; exact hdisj hmb hmb'⟩
  · exact ⟨fun h => by simp only at h; subst h; exact hdisj hma hma',
      fun h => by simp only at h; subst h; exact hdisj hmb hmb'⟩


/-- A set of two disjoint `ST`-pairs has degree at most one everywhere. -/
theorem p4d_edeg_pair_le {S T : Finset V} (hST : Disjoint S T) {p q : V × V}
    (hp1 : p.1 ∈ S) (hp2 : p.2 ∈ T) (hq1 : q.1 ∈ S) (hq2 : q.2 ∈ T)
    (h1 : p.1 ≠ q.1) (h2 : p.2 ≠ q.2) (v : V) : edeg {p, q} v ≤ 1 := by
  show #(({p, q} : Finset (V × V)).filter fun x => Touches x v) ≤ 1
  rw [card_le_one]
  intro x hx y hy
  rw [mem_filter, mem_insert, mem_singleton] at hx hy
  unfold Touches at hx hy
  obtain ⟨hx, hxv⟩ := hx
  obtain ⟨hy, hyv⟩ := hy
  have hpq : ∀ a b : V × V, (a = p ∧ b = q) → (a.1 = v ∨ a.2 = v) → (b.1 = v ∨ b.2 = v) →
      False := by
    rintro a b ⟨rfl, rfl⟩ ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact h1 (ha.trans hb.symm)
    · exact disjoint_left.mp hST hp1 ((ha.trans hb.symm) ▸ hq2)
    · exact disjoint_left.mp hST hq1 ((hb.trans ha.symm) ▸ hp2)
    · exact h2 (ha.trans hb.symm)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact (hpq _ _ ⟨rfl, rfl⟩ hxv hyv).elim
  · exact (hpq _ _ ⟨rfl, rfl⟩ hyv hxv).elim
  · rfl

set_option maxHeartbeats 1000000 in
/-- **Lemma 2.7.5 (v) for the second application** (case `e(A', B') < D`): the `A'B'`-pairs of
`G` outside `G₀' = G₀ ⊔ G^rob ⊔ ⋃ J_rob` have maximum degree at most half their number, and their
number is at most `2(K² L - P)`. Here `J₁` is the full first decomposition (Lemma 2.7.5) and the
`P` systems `Jsys c = J₁ (idx c)` are those of `J_rob`. -/
theorem second_input_v {ι : Type*} [Fintype ι] {G G₀ Grob G₀' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G₀.Adj] [DecidableRel G₀'.Adj]
    {A A₀ B B₀ : Finset V} {K L : ℕ} (J₁ : Fin K → Fin K → ℕ → ExcSys V)
    (Jsys : ι → ExcSys V) (idx : ι → Fin K × Fin K × ℕ)
    (hST : Disjoint (A₀ ∪ A) (B₀ ∪ B)) (hcov : ∀ v, v ∈ A₀ ∪ A ∨ v ∈ B₀ ∪ B)
    (hGside : ∀ u v, Grob.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (hG₀' : ∀ u v, G₀'.Adj u v ↔
      G₀.Adj u v ∨ Grob.Adj u v ∨ ((G \ G₀).Adj u v ∧ ∃ c, s(u, v) ∈ (Jsys c).edges))
    (hidx : ∀ c, (idx c).2.2 < L ∧ Jsys c = J₁ (idx c).1 (idx c).2.1 (idx c).2.2)
    (hinj : Function.Injective idx)
    (hJ : ∀ i i', ∀ s < L, (IsExcCover A A₀ B B₀ (J₁ i i' s) ∧ 0 < (J₁ i i' s).ℓ ∧
        (J₁ i i' s).HasTwoCross (A₀ ∪ A) (B₀ ∪ B)) ∨
      (J₁ i i' s).HasNoCross (A₀ ∪ A) (B₀ ∪ B))
    (hlink : ∀ i i', ∀ s < L, ∀ q ∈ (J₁ i i' s).paths,
      Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt)
    (hdisj : ∀ i i' j j', ∀ s < L, ∀ s' < L, (i, i', s) ≠ (j, j', s') →
      ∀ e ∈ (J₁ i i' s).edges, e ∉ (J₁ j j' s').edges)
    (hcover : ∀ u v, (crossGraph (G \ G₀) A B).Adj u v →
      ∃ i i', ∃ s < L, s(u, v) ∈ (J₁ i i' s).edges) :
    (∀ v, 2 * edeg ((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) v ≤
      #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2)) ∧
    #((pairs G (A₀ ∪ A) (B₀ ∪ B)).filter fun q => ¬ G₀'.Adj q.1 q.2) + 2 * Fintype.card ι ≤
      2 * (K * K * L) := by
  classical
  set S := A₀ ∪ A with hS
  set T := B₀ ∪ B with hT
  set X₀ := (pairs G S T).filter fun q => ¬ G₀.Adj q.1 q.2 with hX₀
  have hX₀' : pairs (crossGraph (G \ G₀) A B) S T = X₀ := pairs_crossGraph_sdiff G G₀ hST
  have hlink' : ∀ c, ∀ q ∈ (Jsys c).paths,
      Link (crossGraph (G \ G₀) A B).Adj q.src q.inner q.tgt := by
    intro c; rw [(hidx c).2]; exact hlink _ _ _ (hidx c).1
  have hX' := p4d_remaining_eq Jsys hST hGside hG₀' hlink'
  set I : Finset (Fin K × Fin K × ℕ) := univ ×ˢ (univ ×ˢ range L) with hI
  have hmemI : ∀ σ : Fin K × Fin K × ℕ, σ ∈ I ↔ σ.2.2 < L := by
    intro σ; simp [hI]
  set img := (univ : Finset ι).image idx with himg
  have himgI : img ⊆ I := by
    intro σ hσ
    obtain ⟨c, -, rfl⟩ := mem_image.mp hσ
    exact (hmemI _).mpr (hidx c).1
  set R := I \ img with hR
  set Y : Fin K × Fin K × ℕ → Finset (V × V) := fun σ =>
    X₀.filter fun q => s(q.1, q.2) ∈ (J₁ σ.1 σ.2.1 σ.2.2).edges with hY
  -- the remaining pairs are those of the remaining systems
  have hXR : X₀.filter (fun q => ¬ ∃ c, s(q.1, q.2) ∈ (Jsys c).edges) = R.biUnion Y := by
    ext q
    simp only [mem_filter, mem_biUnion, hR, mem_sdiff, hY]
    constructor
    · rintro ⟨hq, hn⟩
      have hadj : (crossGraph (G \ G₀) A B).Adj q.1 q.2 := by
        rw [← hX₀', mem_pairs_iff] at hq; exact hq.2.2
      obtain ⟨i, i', s, hs, he⟩ := hcover _ _ hadj
      refine ⟨(i, i', s), ⟨(hmemI _).mpr hs, fun hσ => hn ?_⟩, hq, he⟩
      obtain ⟨c, -, hc⟩ := mem_image.mp hσ
      exact ⟨c, by rw [(hidx c).2, hc]; exact he⟩
    · rintro ⟨σ, ⟨hσI, hσn⟩, hq, he⟩
      refine ⟨hq, fun ⟨c, hc⟩ => ?_⟩
      rw [(hidx c).2] at hc
      have hne : (σ.1, σ.2.1, σ.2.2) ≠ ((idx c).1, (idx c).2.1, (idx c).2.2) := by
        intro h
        exact hσn (mem_image.mpr ⟨c, mem_univ _, by simpa using h.symm⟩)
      exact hdisj _ _ _ _ _ ((hmemI σ).mp hσI) _ (hidx c).1 hne _ he hc
  have hpd : ∀ (F : Finset (V × V) → Finset (V × V)), (∀ Z, F Z ⊆ Z) →
      (R : Set (Fin K × Fin K × ℕ)).PairwiseDisjoint fun σ => F (Y σ) := by
    intro F hF σ hσ σ' hσ' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have h1' := mem_filter.mp (hF _ h1)
    have h2' := mem_filter.mp (hF _ h2)
    have hσI := (hmemI σ).mp (mem_sdiff.mp hσ).1
    have hσ'I := (hmemI σ').mp (mem_sdiff.mp hσ').1
    exact hdisj _ _ _ _ _ hσI _ hσ'I (fun h => hne (by simpa using h)) _ h1'.2 h2'.2
  -- the cross pairs of one system
  have hYσ : ∀ σ ∈ I, (#(Y σ) = 2 ∧ ∀ v, edeg (Y σ) v ≤ 1) ∨ Y σ = ∅ := by
    intro σ hσ
    have hs := (hmemI σ).mp hσ
    rcases hJ σ.1 σ.2.1 σ.2.2 hs with ⟨hc, hℓ, p, q, hpq, hp1, hp2, hq1, hq2, hpe, hqe, hall⟩ |
      hno
    · left
      have heq : Y σ = {p, q} :=
        p4d_crossPairs_two (hlink σ.1 σ.2.1 σ.2.2 hs) hp1 hp2 hq1 hq2 hpe hqe hall
      obtain ⟨h1, h2⟩ := p4d_twoCross_disjoint hc hℓ hcov hpq hall
      rw [heq]
      exact ⟨card_pair hpq, p4d_edeg_pair_le hST hp1 hp2 hq1 hq2 h1 h2⟩
    · right
      exact p4d_crossPairs_none hno
  have hRI : ∀ σ ∈ R, σ ∈ I := fun σ hσ => (mem_sdiff.mp hσ).1
  have hcardX : #((pairs G S T).filter fun q => ¬ G₀'.Adj q.1 q.2) = ∑ σ ∈ R, #(Y σ) := by
    rw [hX', hXR, card_biUnion]
    intro σ hσ σ' hσ' hne
    exact hpd id (fun _ => subset_rfl) hσ hσ' hne
  have hcardR : #R + Fintype.card ι = K * K * L := by
    rw [hR, card_sdiff_of_subset himgI, himg, card_image_of_injective _ hinj, card_univ]
    have hIc : #I = K * K * L := by simp [hI, mul_assoc]
    have := card_le_card himgI
    rw [himg, card_image_of_injective _ hinj, card_univ] at this
    omega
  refine ⟨fun v => ?_, ?_⟩
  · have hdeg : edeg ((pairs G S T).filter fun q => ¬ G₀'.Adj q.1 q.2) v =
        ∑ σ ∈ R, edeg (Y σ) v := by
      unfold edeg
      rw [hX', hXR, filter_biUnion, card_biUnion]
      intro σ hσ σ' hσ' hne
      exact hpd (fun Z => Z.filter fun p => Touches p v) (fun _ => filter_subset _ _) hσ hσ' hne
    rw [hdeg, hcardX, mul_sum]
    refine sum_le_sum fun σ hσ => ?_
    rcases hYσ σ (hRI σ hσ) with ⟨h1, h2⟩ | h
    · rw [h1]; have := h2 v; omega
    · rw [h]; simp [edeg]
  · rw [hcardX]
    have : ∑ σ ∈ R, #(Y σ) ≤ ∑ _σ ∈ R, 2 := by
      refine sum_le_sum fun σ hσ => ?_
      rcases hYσ σ (hRI σ hσ) with ⟨h1, -⟩ | h
      · rw [h1]
      · rw [h]; simp
    rw [sum_const, smul_eq_mul] at this
    omega

end CKLOT
