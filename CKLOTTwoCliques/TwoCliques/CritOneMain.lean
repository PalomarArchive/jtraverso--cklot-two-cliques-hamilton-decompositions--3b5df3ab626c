/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.CritCombine

/-!
# Lemma 3.3.3 (CKLOT) with one high-degree vertex: the decomposition

`crit_classes_one`: if `W* = {w₁}`, the bipartite pair set `E` (`|E| = 2N + 2Tt`) decomposes into
`N` classes (`IsClass`): the first `P` of them are special (no cherry, exactly one pair at `w₁`)
and exactly `Tt` of them have a cherry. Hypotheses: `d(w₁) ≤ N`, `2Tt + P + 1 ≤ d(w₁)` (this is
`e(H - w₁) ≤ 2(N - P) - 1`, which comes from criticality), small degrees at the cluster vertices,
a gap between `d(w₁)` and the other degrees in `V₀`, and `|V₀| ≤ P`.
-/

@[expose] public section

namespace CKLOT

namespace Crit

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeDeg_eq_card_filter (E : Finset (V × V)) (v : V) :
    edgeDeg E v = #(E.filter fun p => p.1 = v ∨ p.2 = v) := rfl

theorem card_avoid (E : Finset (V × V)) (v : V) :
    #(E.filter fun p => p.1 ≠ v ∧ p.2 ≠ v) + edgeDeg E v = #E := by
  rw [edgeDeg_eq_card_filter, add_comm, ← card_filter_add_card_filter_not
    (s := E) (fun p => p.1 = v ∨ p.2 = v)]
  congr 2
  ext p; simp [not_or]

/-- **Lemma 3.3.3 (one high-degree vertex, two connections per class).** -/
theorem crit_classes_one {S T Acl V₀ : Finset V} (hST : Disjoint S T)
    (hcol : EquitableMatchings S T) (E : Finset (V × V)) (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ T)
    (hends : ∀ p ∈ E, (p.1 ∈ Acl ∨ p.1 ∈ V₀) ∧ (p.2 ∈ Acl ∨ p.2 ∈ V₀)) (hAV : Disjoint Acl V₀)
    (w₁ : V) (hw₁ : w₁ ∈ V₀) {N Tt P δ gap : ℕ}
    (hEcard : #E = 2 * N + 2 * Tt) (hTt : Tt + P ≤ N)
    (hd₁ : edgeDeg E w₁ ≤ N) (hpar : 2 * Tt + P + 1 ≤ edgeDeg E w₁)
    (hcl : ∀ v ∈ Acl, edgeDeg E v ≤ δ) (hV₀ : #V₀ ≤ P)
    (hgap : ∀ v ∈ V₀, v ≠ w₁ → edgeDeg E v + gap ≤ edgeDeg E w₁) (hPgap : P + 1 ≤ gap)
    (hδ : δ + 1 + P ≤ N) (hload : 2 * δ + 8 + P ≤ edgeDeg E w₁) :
    ∃ (Mc : ℕ → Finset (V × V)) (Cc : ℕ → Finset (V × V × V)),
      (∀ s < N, IsClass S T Acl (Mc s) (Cc s)) ∧
      (∀ s < N, Mc s ∪ chPairs S (Cc s) ⊆ E) ∧
      (∀ p ∈ E, ∃ s < N, p ∈ Mc s ∪ chPairs S (Cc s)) ∧
      (∀ s < N, ∀ s' < N, ∀ p, p ∈ Mc s ∪ chPairs S (Cc s) → p ∈ Mc s' ∪ chPairs S (Cc s') →
        s = s') ∧
      (∀ s < P, Cc s = ∅ ∧ edgeDeg (Mc s) w₁ = 1) ∧
      #((range N).filter fun s => (Cc s).Nonempty) = Tt := by
  classical
  set d₁ := edgeDeg E w₁ with hd₁def
  have hw₁cl : w₁ ∉ Acl := fun h => disjoint_left.mp hAV h hw₁
  -- vertices outside `Acl ∪ V₀` have degree zero
  have hdeg0 : ∀ v, v ∉ Acl → v ∉ V₀ → edgeDeg E v = 0 := by
    intro v h1 h2
    rw [edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
    intro p hp
    have := hends p hp
    rintro (rfl | rfl)
    · exact this.1.elim h1 h2
    · exact this.2.elim h1 h2
  have hw₁side : w₁ ∈ S ∨ w₁ ∈ T := by
    by_contra h
    push Not at h
    have : d₁ = 0 := by
      rw [hd₁def, edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
      intro p hp
      rintro (he | he)
      · exact h.1 (he ▸ (hE p hp).1)
      · exact h.2 (he ▸ (hE p hp).2)
    omega
  -- the neighbours of `w₁`
  set Nb := nbrsOf E w₁ with hNb
  have hNbcard : #Nb = d₁ := card_nbrsOf hST hE w₁
  have hmemNb : ∀ v, v ∈ Nb ↔ rowPair S w₁ v ∈ E := fun v => by
    rw [hNb, mem_nbrsOf hST hE]; exact ⟨fun h => h.1, fun h => ⟨h, hw₁side⟩⟩
  -- the other side of `w₁`
  have hNbside : ∀ v ∈ Nb, (w₁ ∈ S ∧ v ∈ T) ∨ (w₁ ∈ T ∧ v ∈ S) := by
    intro v hv
    have hp := hE _ ((hmemNb v).mp hv)
    unfold rowPair at hp
    split_ifs at hp with h
    · exact Or.inl ⟨h, hp.2⟩
    · exact Or.inr ⟨hp.2, hp.1⟩
  have hNbends : ∀ v ∈ Nb, v ∈ Acl ∨ v ∈ V₀ := by
    intro v hv
    have h := hends _ ((hmemNb v).mp hv)
    unfold rowPair at h
    split_ifs at h
    · exact h.2
    · exact h.1
  set Y := Nb.filter (· ∈ V₀) with hY
  have hYcard : #Y ≤ P := (card_le_card fun v hv => (mem_filter.mp hv).2).trans hV₀
  obtain ⟨Z, hYZ, hZNb, hZcard⟩ := exists_subsuperset_card_eq (filter_subset _ Nb) hYcard
    (by omega : P ≤ #Nb)
  -- the partners
  set Enw := E.filter fun p => p.1 ≠ w₁ ∧ p.2 ≠ w₁ with hEnw
  have hEnwcard : #Enw + d₁ = #E := card_avoid E w₁
  obtain ⟨f, hf, hfinj⟩ := exists_partners Z Enw (fun z hz => by
    have h1 := card_avoid Enw z
    have h2 : edgeDeg Enw z ≤ edgeDeg E z := edgeDeg_mono (filter_subset _ _) z
    have hzNb := hZNb hz
    rcases hNbends z hzNb with hza | hzv
    · have := hcl z hza; omega
    · have hzw : z ≠ w₁ := by
        intro he
        rw [he] at hzNb
        have := (hmemNb w₁).mp hzNb
        have hs := hE _ this
        unfold rowPair at hs
        split_ifs at hs with h <;> exact disjoint_left.mp hST hs.1 hs.2
      have := hgap z hzv hzw
      omega)
  set Fp := Z.image f with hFp
  have hFpcard : #Fp = P := by
    rw [hFp, card_image_of_injOn hfinj, hZcard]
  have hFpsub : Fp ⊆ Enw := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    exact (hf z hz).1
  -- the enumeration of `Z`
  set ez := Z.equivFin with hez
  set zz : ℕ → V := fun s => if h : s < P then (ez.symm ⟨s, by omega⟩).1 else w₁ with hzz
  have hzzZ : ∀ s < P, zz s ∈ Z := fun s hs => by simp [hzz, hs]
  have hzzinj : ∀ s < P, ∀ s' < P, zz s = zz s' → s = s' := by
    intro s hs s' hs' he
    simp only [hzz, hs, hs', dif_pos] at he
    have := ez.symm.injective (Subtype.ext he)
    simpa using this
  have hzzsurj : ∀ z ∈ Z, ∃ s < P, zz s = z := by
    intro z hz
    have hlt : (ez ⟨z, hz⟩).val < P := by have := (ez ⟨z, hz⟩).isLt; omega
    refine ⟨(ez ⟨z, hz⟩).val, hlt, ?_⟩
    simp only [hzz, hlt, dif_pos]
    have : (⟨(ez ⟨z, hz⟩).val, by omega⟩ : Fin #Z) = ez ⟨z, hz⟩ := rfl
    rw [this, Equiv.symm_apply_apply]
  -- facts about the pairs at `w₁`
  have hrpE : ∀ z ∈ Z, rowPair S w₁ z ∈ E := fun z hz => (hmemNb z).mp (hZNb hz)
  have hrp_ends : ∀ z, (rowPair S w₁ z).1 = w₁ ∨ (rowPair S w₁ z).2 = w₁ := by
    intro z; unfold rowPair; split_ifs <;> simp
  have hrp_inj : ∀ a b, rowPair S w₁ a = rowPair S w₁ b → a = b := by
    intro a b h; unfold rowPair at h; split_ifs at h <;> simp_all
  have hf_ne_rp : ∀ z ∈ Z, ∀ z', f z ≠ rowPair S w₁ z' := by
    intro z hz z' he
    have := (hf z hz)
    rcases hrp_ends z' with h | h
    · exact (mem_filter.mp this.1).2.1 (he ▸ h)
    · exact (mem_filter.mp this.1).2.2 (he ▸ h)
  have hpair_at : ∀ p ∈ E, (p.1 = w₁ ∨ p.2 = w₁) → ∃ v ∈ Nb, p = rowPair S w₁ v := by
    intro p hp hw
    have hs := hE p hp
    rcases hw with h | h
    · have hp' : p = rowPair S w₁ p.2 := by
        simp only [rowPair, ← h, hs.1, if_true]
      exact ⟨p.2, (hmemNb _).mpr (hp' ▸ hp), hp'⟩
    · have hn : p.2 ∉ S := fun h' => disjoint_left.mp hST h' hs.2
      have hp' : p = rowPair S w₁ p.1 := by
        simp only [rowPair, ← h, hn, if_false]
      exact ⟨p.1, (hmemNb _).mpr (hp' ▸ hp), hp'⟩
  -- the reserved classes
  set Q : ℕ → Finset (V × V) := fun s => {rowPair S w₁ (zz s), f (zz s)} with hQ
  have hQmem : ∀ s p, p ∈ Q s ↔ p = rowPair S w₁ (zz s) ∨ p = f (zz s) := fun s p => by
    simp [hQ]
  have hRmem : ∀ p, p ∈ (range P).biUnion Q ↔
      (∃ z ∈ Z, p = rowPair S w₁ z) ∨ (∃ z ∈ Z, p = f z) := by
    intro p
    simp only [mem_biUnion, mem_range, hQmem]
    constructor
    · rintro ⟨s, hs, h | h⟩
      · exact Or.inl ⟨zz s, hzzZ s hs, h⟩
      · exact Or.inr ⟨zz s, hzzZ s hs, h⟩
    · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩) <;> obtain ⟨s, hs, rfl⟩ := hzzsurj z hz
      · exact ⟨s, hs, Or.inl h⟩
      · exact ⟨s, hs, Or.inr h⟩
  -- the rows
  set nb₀ := Nb \ Z with hnb₀
  have hnb₀card : #nb₀ = d₁ - P := by
    rw [hnb₀, card_sdiff_of_subset hZNb, hNbcard, hZcard]
  have hnb₀cl : nb₀ ⊆ Acl := by
    intro v hv
    obtain ⟨hvN, hvZ⟩ := mem_sdiff.mp hv
    rcases hNbends v hvN with h | h
    · exact h
    · exact absurd (hYZ (mem_filter.mpr ⟨hvN, h⟩)) hvZ
  set nb : Fin 3 → Finset V := fun i => if i = 0 then nb₀ else ∅ with hnbdef
  have hnb0 : nb 0 = nb₀ := by simp [hnbdef]
  have hnbne : ∀ i, (nb i).Nonempty → i = 0 := by
    intro i hi
    by_contra h
    simp [hnbdef, h] at hi
  have hsum3 : ∀ g : Finset V → ℕ, g ∅ = 0 → ∑ i, g (nb i) = g nb₀ := by
    intro g hg
    rw [Fin.sum_univ_three]
    simp [hnbdef, hg]
  have hedgesW : edgesW S (fun _ => w₁) nb = nb₀.image (rowPair S w₁) := by
    ext p
    simp only [edgesW, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, v, hv, rfl⟩
      have hi := hnbne i ⟨v, hv⟩
      subst hi
      rw [hnb0] at hv
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨0, v, by rw [hnb0]; exact hv, rfl⟩
  -- the pairs left for the core avoid `w₁`
  have havoid : ∀ p ∈ (E \ (range P).biUnion Q) \ edgesW S (fun _ => w₁) nb,
      p.1 ≠ w₁ ∧ p.2 ≠ w₁ := by
    intro p hp
    obtain ⟨hp1, hpW⟩ := mem_sdiff.mp hp
    obtain ⟨hpE, hpR⟩ := mem_sdiff.mp hp1
    by_contra hcon
    rw [not_and_or, not_not, not_not] at hcon
    obtain ⟨v, hv, rfl⟩ := hpair_at p hpE hcon
    by_cases hvZ : v ∈ Z
    · exact hpR ((hRmem _).mpr (Or.inl ⟨v, hvZ, rfl⟩))
    · exact hpW (by rw [hedgesW]; exact mem_image.mpr ⟨v, mem_sdiff.mpr ⟨hv, hvZ⟩, rfl⟩)
  -- counting
  have hRsub : (range P).biUnion Q ⊆ E := by
    intro p hp
    rcases (hRmem p).mp hp with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact hrpE z hz
    · exact (mem_filter.mp (hf z hz).1).1
  have hRcard : #((range P).biUnion Q) = 2 * P := by
    have : (range P).biUnion Q = Z.image (rowPair S w₁) ∪ Fp := by
      ext p
      rw [hRmem, mem_union, mem_image, hFp, mem_image]
      constructor
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr ⟨z, hz, rfl⟩
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr ⟨z, hz, rfl⟩
    rw [this, card_union_of_disjoint, card_image_of_injOn fun a _ b _ h => hrp_inj a b h,
      hZcard, hFpcard]
    · omega
    · rw [disjoint_left]
      intro p hp hp'
      obtain ⟨z, -, rfl⟩ := mem_image.mp hp
      obtain ⟨z', hz', he⟩ := mem_image.mp hp'
      exact hf_ne_rp z' hz' z he
  have hEWsub : edgesW S (fun _ => w₁) nb ⊆ E \ (range P).biUnion Q := by
    rw [hedgesW]
    intro p hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    obtain ⟨hvN, hvZ⟩ := mem_sdiff.mp hv
    refine mem_sdiff.mpr ⟨(hmemNb v).mp hvN, fun hR => ?_⟩
    rcases (hRmem _).mp hR with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
    · exact hvZ (hrp_inj _ _ he ▸ hz)
    · exact hf_ne_rp z hz v he.symm
  have hEWcard : #(edgesW S (fun _ => w₁) nb) = d₁ - P := by
    rw [hedgesW, card_image_of_injOn fun a _ b _ h => hrp_inj a b h, hnb₀card]
  have hE₁'card : #((E \ (range P).biUnion Q) \ edgesW S (fun _ => w₁) nb) + (d₁ - P) + 2 * P =
      #E := by
    rw [card_sdiff_of_subset hEWsub, card_sdiff_of_subset hRsub, hRcard, hEWcard]
    have h1 := card_le_card hRsub
    have h2 := card_le_card hEWsub
    rw [card_sdiff_of_subset hRsub, hRcard, hEWcard] at h2
    omega
  -- the combination
  obtain ⟨Mc, Cc, hcls, hsub, hcov, hdisj, hres, hcount⟩ := crit_classes_combine hST hcol E hE
    (K := P) (N := N) (Tt := Tt) (by omega) Q
    (fun s hs => by
      intro p hp
      exact hRsub ((mem_biUnion).mpr ⟨s, mem_range.mpr hs, hp⟩))
    (fun s hs => by
      rw [hQ]
      exact card_pair (hf_ne_rp (zz s) (hzzZ s hs) (zz s)).symm)
    (fun s hs p hp p' hp' hpp => by
      have hz := hzzZ s hs
      obtain ⟨hfE, hf1, hf2⟩ := hf (zz s) hz
      have key : ∀ v, (v = (rowPair S w₁ (zz s)).1 ∨ v = (rowPair S w₁ (zz s)).2) →
          v ≠ (f (zz s)).1 ∧ v ≠ (f (zz s)).2 := by
        intro v hv
        rcases rowPair_ends hv with rfl | rfl
        · exact ⟨fun h => (mem_filter.mp hfE).2.1 h.symm,
            fun h => (mem_filter.mp hfE).2.2 h.symm⟩
        · exact ⟨fun h => hf1 h.symm, fun h => hf2 h.symm⟩
      rw [hQmem] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · exact absurd rfl hpp
      · exact ⟨(key _ (Or.inl rfl)).1, (key _ (Or.inr rfl)).2⟩
      · exact ⟨fun h => (key _ (Or.inl rfl)).1 h.symm, fun h => (key _ (Or.inr rfl)).2 h.symm⟩
      · exact absurd rfl hpp)
    (fun s hs s' hs' hne => by
      rw [disjoint_left]
      intro p hp hp'
      rw [hQmem] at hp hp'
      have hz := hzzZ s hs
      have hz' := hzzZ s' hs'
      rcases hp with rfl | rfl <;> rcases hp' with he | he
      · exact hne (hzzinj s hs s' hs' (hrp_inj _ _ he))
      · exact hf_ne_rp _ hz' _ he.symm
      · exact hf_ne_rp _ hz _ he
      · exact hne (hzzinj s hs s' hs' (hfinj hz hz' he)))
    (fun _ => w₁) nb
    (fun i => by
      by_cases hi : i = 0
      · subst hi
        rw [hnb0]
        rcases hw₁side with h | h
        · refine Or.inl ⟨h, fun v hv => ?_⟩
          rcases hNbside v (mem_sdiff.mp hv).1 with h' | h'
          · exact h'.2
          · exact absurd h'.1 (disjoint_left.mp hST h)
        · refine Or.inr ⟨h, fun v hv => ?_⟩
          rcases hNbside v (mem_sdiff.mp hv).1 with h' | h'
          · exact absurd h (disjoint_left.mp hST h'.1)
          · exact h'.2
      · simp only [hnbdef, hi, if_false, empty_subset, and_true]
        exact hw₁side)
    (fun i => by
      by_cases hi : i = 0
      · subst hi; rw [hnb0]; exact hnb₀cl
      · simp [hnbdef, hi])
    (fun _ => hw₁cl)
    (fun i i' hi hi' _ => (hnbne i hi).trans (hnbne i' hi').symm)
    (fun i v hv => by
      have hi := hnbne i ⟨v, hv⟩
      subst hi
      rw [hnb0] at hv
      exact hEWsub (by rw [hedgesW]; exact mem_image.mpr ⟨v, hv, rfl⟩))
    (fun p hp hpW i _ => havoid p (mem_sdiff.mpr ⟨hp, hpW⟩))
    hEcard (by omega)
    (fun v => by
      have hsub' : (E \ (range P).biUnion Q) \ edgesW S (fun _ => w₁) nb ⊆ E :=
        fun p hp => (mem_sdiff.mp (mem_sdiff.mp hp).1).1
      have h1 := edgeDeg_mono hsub' v
      by_cases hvw : v = w₁
      · subst hvw
        have : edgeDeg ((E \ (range P).biUnion Q) \ edgesW S (fun _ => v) nb) v = 0 := by
          rw [edgeDeg_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
          intro p hp
          have := havoid p hp
          tauto
        omega
      by_cases hva : v ∈ Acl
      · have := hcl v hva; omega
      by_cases hvv : v ∈ V₀
      · have := hgap v hvv hvw; omega
      · have := hdeg0 v hva hvv; omega)
    (fun i v hv => by
      have hi := hnbne i ⟨v, hv⟩
      subst hi
      rw [hnb0] at hv ⊢
      have := hcl v (hnb₀cl hv)
      omega)
    (by rw [hsum3 (fun s => #s % 2) (by simp), hnb₀card]; omega)
    (by rw [hsum3 (fun s => #s - (N - P)) (by simp), hnb₀card]; omega)
  refine ⟨Mc, Cc, hcls, hsub, hcov, hdisj, fun s hs => ⟨(hres s hs).2, ?_⟩, hcount⟩
  rw [(hres s hs).1, edgeDeg_eq_card_filter]
  have hz := hzzZ s hs
  have hfw := (mem_filter.mp (hf (zz s) hz).1).2
  simp only [hQ]
  rw [filter_insert, if_pos (hrp_ends _), filter_singleton, if_neg (by tauto)]
  simp

end Crit

end CKLOT
