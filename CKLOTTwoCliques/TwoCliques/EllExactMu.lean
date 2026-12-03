/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllExact
public import CKLOTTwoCliques.TwoCliques.EllApproxMu

/-!
# Exact cycle edges for Lemma 2.5.4 (any `ℓ`, HES and MES, density deficit `μ₀`)

`exists_approx_decomposition_ell_mu_exact`: `exists_approx_decomposition_ell_mu` plus
`E s u v ↔ CycAdj (T s) u v` (Hamilton systems) and
`E s u v ↔ CycAdj (TA s) u v ∨ CycAdj (TB s) u v` (matching systems), via `card_glue_nbrs_le` and
`glue_exact_ham` / `glue_exact_two`.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

set_option maxHeartbeats 1600000 in
/-- **Lemma 2.5.4** for a mixed family of Hamilton exceptional systems (any `ℓ ≥ 1`) and
matching exceptional systems, cluster densities `1 - μ₀ ± θ` with `μ₀` independent of `ρ`; the step relation `E s` is the cycle adjacency. -/
theorem exists_approx_decomposition_ell_mu_exact (K' : ℕ) (hK' : 2 ≤ K') (p : ℝ) (hp : 0 < p)
    (hp1 : p ≤ 1 / 16) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (m Nq P L r : ℕ) (ε₀ θ ρ μ₀ : ℝ) (A₀ B₀ : Finset V) (Acl Bcl : Fin (2 * K' + 1) → Finset V)
      (J : Fin Nq → ExcSys V) (cA cB : Fin Nq → Fin (2 * K' + 1)) (grp : Fin Nq → Fin K'),
      N ≤ m → IsKMPartition (2 * K' + 1) m ε₀ A₀ B₀ Acl Bcl →
      (∀ a b, a ≠ b → ∀ v ∈ Acl a, (1 - μ₀ - θ) * m ≤ (#((Acl b).filter (G.Adj v ·)) : ℝ) ∧
        (#((Acl b).filter (G.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ a b, a ≠ b → ∀ v ∈ Bcl a, (1 - μ₀ - θ) * m ≤ (#((Bcl b).filter (G.Adj v ·)) : ℝ) ∧
        (#((Bcl b).filter (G.Adj v ·)) : ℝ) ≤ (1 - μ₀ + θ) * m) →
      (∀ s, IsExcCover (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J s) ∧
        (J s).IsLocalized A₀ B₀ (Acl (cA s)) (Bcl (cB s)) ∧
        (0 < (J s).ℓ ∨ IsMES (clusterUnion Acl) A₀ (clusterUnion Bcl) B₀ (J s))) →
      (∀ s, ∀ q ∈ (J s).paths, Link G.Adj q.src q.inner q.tgt) →
      (∀ s t, ∀ e ∈ (J s).edges, e ∈ (J t).edges → s = t) →
      (∀ s, (J s).ℓ + (J s).na ≤ L ∧ (J s).ℓ + (J s).nb ≤ L) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cA s = i) ≤ P) →
      (∀ j i, #(univ.filter fun s => grp s = j ∧ cB s = i) ≤ P) → P ≤ r * (m / L) →
      0 ≤ θ → 0 ≤ μ₀ → μ₀ + θ + ((K' * r : ℕ) : ℝ) / m ≤ (1 / 10240) ^ 2 / 4 →
      (P : ℝ) ≤ (1 / 10240) ^ 2 * p * m / 4 → ((2 * L : ℕ) : ℝ) ≤ m / 16 →
      θ + 2 * p + (2 * P + 2) / m ≤ ρ / 8 → ρ ≤ 1 / 8 →
      (∀ j, (#(univ.filter fun s => grp s = j) : ℝ) ≤
        (1 - μ₀ - ((K' * r : ℕ) : ℝ) / m - ρ) * m) →
      256 / p ^ 2 ≤ m →
      (∀ s, ((J s).ℓ : ℝ) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m) →
      ∃ T TA TB : Fin Nq → List V, ∃ E : Fin Nq → V → V → Prop,
        (∀ s, 0 < (J s).ℓ → (T s).Nodup ∧ (∀ v, v ∈ T s) ∧ CycChain (E s) (T s)) ∧
        (∀ s, (J s).ℓ = 0 →
          (TA s).Nodup ∧ (∀ v, v ∈ TA s ↔ v ∈ clusterUnion Acl ∪ A₀) ∧ CycChain (E s) (TA s) ∧
          (TB s).Nodup ∧ (∀ v, v ∈ TB s ↔ v ∈ clusterUnion Bcl ∪ B₀) ∧ CycChain (E s) (TB s)) ∧
        (∀ s u v, E s u v → G.Adj u v) ∧ (∀ s u v, E s u v → E s v u) ∧
        (∀ s t u v, s ≠ t → E s u v → ¬ E t u v) ∧
        (∀ s, (J s).ℓ = 0 → ∀ u v, E s u v →
          (u ∈ clusterUnion Acl ∪ A₀ ∧ v ∈ clusterUnion Acl ∪ A₀) ∨
            (u ∈ clusterUnion Bcl ∪ B₀ ∧ v ∈ clusterUnion Bcl ∪ B₀)) ∧
        (∀ s u v, E s u v → (u ∈ clusterUnion Acl ∧ v ∈ clusterUnion Acl) ∨
          (u ∈ clusterUnion Bcl ∧ v ∈ clusterUnion Bcl) ∨ s(u, v) ∈ (J s).edges) ∧
        (∀ s u v, G.Adj u v → s(u, v) ∈ (J s).edges → E s u v) ∧
        (∀ s, 0 < (J s).ℓ → ∀ u v, E s u v ↔ CycAdj (T s) u v) ∧
        (∀ s, (J s).ℓ = 0 → ∀ u v, E s u v ↔ CycAdj (TA s) u v ∨ CycAdj (TB s) u v) := by
  obtain ⟨N, hN⟩ := exists_ordered_side_cycles_mu.{u} K' hK' p hp hp1
  refine ⟨max N 3, ?_⟩
  intro V _ _ G _ m Nq P L r ε₀ θ ρ μ₀ A₀ B₀ Acl Bcl J cA cB grp hNm' hKM hdegA hdegB hJ hlink
    hJdisj hL hPA hPB hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm hlen
  have hNm : N ≤ m := (le_max_left _ _).trans hNm'
  set A := clusterUnion Acl with hAdef
  set B := clusterUnion Bcl with hBdef
  have hAclA : ∀ a, Acl a ⊆ A := fun a v hv => mem_biUnion.mpr ⟨a, mem_univ _, hv⟩
  have hBclB : ∀ a, Bcl a ⊆ B := fun a v hv => mem_biUnion.mpr ⟨a, mem_univ _, hv⟩
  have hmemA : ∀ v ∈ A, ∃ a, v ∈ Acl a := fun v hv => by
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hv; exact ⟨a, ha⟩
  have hmemB : ∀ v ∈ B, ∃ a, v ∈ Bcl a := fun v hv => by
    obtain ⟨a, -, ha⟩ := mem_biUnion.mp hv; exact ⟨a, ha⟩
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro v hvA hvB
    obtain ⟨a, ha⟩ := hmemA v hvA
    obtain ⟨b, hb⟩ := hmemB v hvB
    exact disjoint_left.mp (hKM.disj_AB a b) ha hb
  have hA0 : Disjoint A (A₀ ∪ B₀) := by
    rw [disjoint_left]
    intro v hvA hv0
    obtain ⟨a, ha⟩ := hmemA v hvA
    exact disjoint_left.mp (hKM.disj_A_exc a) ha hv0
  have hB0 : Disjoint B (A₀ ∪ B₀) := by
    rw [disjoint_left]
    intro v hvB hv0
    obtain ⟨a, ha⟩ := hmemB v hvB
    exact disjoint_left.mp (hKM.disj_B_exc a) ha hv0
  -- the fictive arcs lie in the home clusters
  have hlocA : ∀ s, ∀ v ∈ (J s).verts, v ∈ A → v ∈ Acl (cA s) := by
    intro s v hv hvA
    have h := (hJ s).2.1 v hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp hA0 hvA)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp hA0 hvA)
    · exact h
    · exact absurd (hBclB _ h) (disjoint_left.mp hAB hvA)
  have hlocB : ∀ s, ∀ v ∈ (J s).verts, v ∈ B → v ∈ Bcl (cB s) := by
    intro s v hv hvB
    have h := (hJ s).2.1 v hv
    simp only [mem_union] at h
    rcases h with ((h | h) | h) | h
    · exact absurd (mem_union_left _ h) (disjoint_left.mp hB0 hvB)
    · exact absurd (mem_union_right _ h) (disjoint_left.mp hB0 hvB)
    · exact absurd (hAclA _ h) (disjoint_left.mp hAB.symm hvB)
    · exact h
  have hSA := fun s j => (ExcSys.starA_mem (hJ s).1 j).1
  have hSB := fun s j => (ExcSys.starB_mem (hJ s).1 j).1
  have hsepA := fun s => ExcSys.starA_sep_ell (J s) (hJ s).1.nodup
  have hsepB := fun s => ExcSys.starB_sep_ell (J s) (hJ s).1.nodup
  -- the side `A`
  set AclA : Fin (2 * K' + 1) → Finset A := fun a => (Acl a).subtype (· ∈ A) with hAclAdef
  set GA : SimpleGraph A := G.comap Subtype.val with hGA
  set arcA : ∀ s, Fin ((J s).ℓ + (J s).na) → A × A :=
    fun s j => (⟨_, (hSA s j).1⟩, ⟨_, (hSA s j).2⟩) with harcA
  set FA : Fin Nq → Finset (A × A) := fun s => univ.image (arcA s) with hFA
  have hmemFA : ∀ s e, e ∈ FA s ↔ ∃ j, arcA s j = e := fun s e => by
    simp only [hFA, mem_image, mem_univ, true_and]
  have hntA : ∀ s (x : A), (∀ j, ((J s).starA j).1 ≠ x) → ∀ e ∈ FA s, e.1 ≠ x := by
    intro s x hx e he h
    obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
    exact hx j (congrArg Subtype.val h)
  set LfA : Fin Nq → List A := fun s =>
    List.ofFn fun j : Fin (J s).ℓ => (arcA s (Fin.castAdd _ j)).1 with hLfA
  have hLfA_nd : ∀ s, (LfA s).Nodup := fun s => List.nodup_ofFn.mpr fun j j' h => by
    by_contra hne
    have hne' : Fin.castAdd (J s).na j ≠ Fin.castAdd (J s).na j' :=
      fun e => hne (Fin.castAdd_injective _ _ e)
    exact ((hsepA s).1 _ _ hne').1 (congrArg Subtype.val h)
  have hLfA_F : ∀ s, ∀ t ∈ LfA s, ∃ e ∈ FA s, e.1 = t := by
    intro s t ht
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp ht
    exact ⟨arcA s (Fin.castAdd _ j), (hmemFA s _).mpr ⟨_, rfl⟩, hj⟩
  have hLfA_len : ∀ s, ((LfA s).length : ℝ) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m := by
    intro s
    rw [hLfA]
    simp only [List.length_ofFn]
    exact hlen s
  obtain ⟨τA, TA', hTA', hA1, hA2, hA3, hA4⟩ := hN GA m Nq P L r θ ρ μ₀ AclA FA cA grp hNm
    (fun a => by
      rw [hAclAdef, card_subtype, filter_true_of_mem (fun v hv => hAclA a hv)]
      exact hKM.card_A a)
    (fun a b hab => by
      show Disjoint (AclA a) (AclA b)
      rw [disjoint_left]
      intro x hxa hxb
      rw [mem_subtype] at hxa hxb
      exact disjoint_left.mp (hKM.disj_A hab) hxa hxb)
    (fun x => by
      obtain ⟨a, ha⟩ := hmemA x.1 x.2
      exact ⟨a, mem_subtype.mpr ha⟩)
    (fun a b hab v hv => by
      rw [mem_subtype] at hv
      have h := card_filter_subtype_val (hAclA b) (P := (G.Adj v.1 ·)) (Q := (GA.Adj v ·))
        (fun x => Iff.rfl)
      have h' : (#((AclA b).filter (GA.Adj v ·)) : ℝ) = #((Acl b).filter (G.Adj v.1 ·)) := by
        have h2 := congrArg (fun n : ℕ => (n : ℝ)) h
        convert h2 using 3
      rw [h']
      exact hdegA a b hab v.1 hv)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      have h := ExcSys.starA_mem (hJ s).1 j
      exact ⟨mem_subtype.mpr (hlocA s _ h.2.1 h.1.1),
        mem_subtype.mpr (hlocA s _ h.2.2 h.1.2)⟩)
    (fun s e he e' he' hne => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      obtain ⟨j', rfl⟩ := (hmemFA s e').mp he'
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      obtain ⟨k1, k2, k3, k4⟩ := (hsepA s).1 j j' hjj
      exact ⟨fun h => k1 (congrArg Subtype.val h), fun h => k2 (congrArg Subtype.val h),
        fun h => k3 (congrArg Subtype.val h), fun h => k4 (congrArg Subtype.val h)⟩)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFA s e).mp he
      exact fun h => (hsepA s).2 j (congrArg Subtype.val h))
    (fun s => card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact (hL s).1))
    hPA hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm LfA hLfA_nd hLfA_F hLfA_len
  -- the side `B`
  set BclB : Fin (2 * K' + 1) → Finset B := fun a => (Bcl a).subtype (· ∈ B) with hBclBdef
  set GB : SimpleGraph B := G.comap Subtype.val with hGB
  set arcB : ∀ s, Fin ((J s).ℓ + (J s).nb) → B × B :=
    fun s j => (⟨_, (hSB s j).1⟩, ⟨_, (hSB s j).2⟩) with harcB
  set FB : Fin Nq → Finset (B × B) := fun s => univ.image (arcB s) with hFB
  have hmemFB : ∀ s e, e ∈ FB s ↔ ∃ j, arcB s j = e := fun s e => by
    simp only [hFB, mem_image, mem_univ, true_and]
  have hntB : ∀ s (x : B), (∀ j, ((J s).starB j).1 ≠ x) → ∀ e ∈ FB s, e.1 ≠ x := by
    intro s x hx e he h
    obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
    exact hx j (congrArg Subtype.val h)
  set LfB : Fin Nq → List B := fun s =>
    List.ofFn fun j : Fin (J s).ℓ => (arcB s (Fin.castAdd _ j)).1 with hLfB
  have hLfB_nd : ∀ s, (LfB s).Nodup := fun s => List.nodup_ofFn.mpr fun j j' h => by
    by_contra hne
    have hne' : Fin.castAdd (J s).nb j ≠ Fin.castAdd (J s).nb j' :=
      fun e => hne (Fin.castAdd_injective _ _ e)
    exact ((hsepB s).1 _ _ hne').1 (congrArg Subtype.val h)
  have hLfB_F : ∀ s, ∀ t ∈ LfB s, ∃ e ∈ FB s, e.1 = t := by
    intro s t ht
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp ht
    exact ⟨arcB s (Fin.castAdd _ j), (hmemFB s _).mpr ⟨_, rfl⟩, hj⟩
  have hLfB_len : ∀ s, ((LfB s).length : ℝ) ≤ (p ^ 3 * (1 / 10240) / 32768) ^ 3 * m := by
    intro s
    rw [hLfB]
    simp only [List.length_ofFn]
    exact hlen s
  obtain ⟨τB, TB', hTB', hB1, hB2, hB3, hB4⟩ := hN GB m Nq P L r θ ρ μ₀ BclB FB cB grp hNm
    (fun a => by
      rw [hBclBdef, card_subtype, filter_true_of_mem (fun v hv => hBclB a hv)]
      exact hKM.card_B a)
    (fun a b hab => by
      show Disjoint (BclB a) (BclB b)
      rw [disjoint_left]
      intro x hxa hxb
      rw [mem_subtype] at hxa hxb
      exact disjoint_left.mp (hKM.disj_B hab) hxa hxb)
    (fun x => by
      obtain ⟨a, ha⟩ := hmemB x.1 x.2
      exact ⟨a, mem_subtype.mpr ha⟩)
    (fun a b hab v hv => by
      rw [mem_subtype] at hv
      have h := card_filter_subtype_val (hBclB b) (P := (G.Adj v.1 ·)) (Q := (GB.Adj v ·))
        (fun x => Iff.rfl)
      have h' : (#((BclB b).filter (GB.Adj v ·)) : ℝ) = #((Bcl b).filter (G.Adj v.1 ·)) := by
        have h2 := congrArg (fun n : ℕ => (n : ℝ)) h
        convert h2 using 3
      rw [h']
      exact hdegB a b hab v.1 hv)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      have h := ExcSys.starB_mem (hJ s).1 j
      exact ⟨mem_subtype.mpr (hlocB s _ h.2.1 h.1.1),
        mem_subtype.mpr (hlocB s _ h.2.2 h.1.2)⟩)
    (fun s e he e' he' hne => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      obtain ⟨j', rfl⟩ := (hmemFB s e').mp he'
      have hjj : j ≠ j' := fun h => hne (by rw [h])
      obtain ⟨k1, k2, k3, k4⟩ := (hsepB s).1 j j' hjj
      exact ⟨fun h => k1 (congrArg Subtype.val h), fun h => k2 (congrArg Subtype.val h),
        fun h => k3 (congrArg Subtype.val h), fun h => k4 (congrArg Subtype.val h)⟩)
    (fun s e he => by
      obtain ⟨j, rfl⟩ := (hmemFB s e).mp he
      exact fun h => (hsepB s).2 j (congrArg Subtype.val h))
    (fun s => card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact (hL s).2))
    hPB hPr hθ hμ₀ hθr hPε hLm hρ hρ8 hq hm LfB hLfB_nd hLfB_F hLfB_len
  -- gluing the two sides along every exceptional system
  set Rj : Fin Nq → V → V → Prop := fun s u v => G.Adj u v ∧ s(u, v) ∈ (J s).edges with hRjdef
  have hRjs : ∀ s a b, Rj s a b → Rj s b a := fun s a b h =>
    ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  have hlinkJ : ∀ s, ∀ q ∈ (J s).paths, Link (Rj s) q.src q.inner q.tgt := by
    intro s q hq
    have h := isChain_and_mem_pathEdges (hlink s q hq)
    exact h.imp fun u v huv => ⟨huv.1, ExcSys.mem_edges.mpr ⟨q, hq, huv.2⟩⟩
  have hMA : ∀ s j, (τA s ⟨_, (hSA s j).1⟩ : V) = ((J s).starA j).2 := fun s j =>
    congrArg Subtype.val (hA2 s (arcA s j) ((hmemFA s _).mpr ⟨j, rfl⟩))
  have hMB : ∀ s j, (τB s ⟨_, (hSB s j).1⟩ : V) = ((J s).starB j).2 := fun s j =>
    congrArg Subtype.val (hB2 s (arcB s j) ((hmemFB s _).mpr ⟨j, rfl⟩))
  have hinjA : ∀ s, Function.Injective fun j => ((J s).starA j).1 := fun s j j' h => by
    by_contra hne
    exact ((hsepA s).1 j j' hne).1 h
  have hinjB : ∀ s, Function.Injective fun j => ((J s).starB j).1 := fun s j j' h => by
    by_contra hne
    exact ((hsepB s).1 j j' hne).1 h
  -- the cyclic enumerations of the side cycles, as lists of vertices
  have hconvA : ∀ s, ∃ TA : List V, TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A) ∧
      CycChain (fun x y => ∃ hx : x ∈ A, (τA s ⟨x, hx⟩ : V) = y) TA ∧
      (List.ofFn fun j => ((J s).pa j).src).Sublist TA := by
    intro s
    obtain ⟨k1, k2, k3, k4⟩ := hTA' s
    refine ⟨(TA' s).map Subtype.val, k1.map Subtype.val_injective, fun v => ?_, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, k2 _, rfl⟩⟩
    · unfold CycChain at k3 ⊢
      have e : (TA' s).map Subtype.val ++ ((TA' s).map Subtype.val).take 1 =
          ((TA' s) ++ (TA' s).take 1).map Subtype.val := by simp
      rw [e, List.isChain_map]
      exact k3.imp fun x y h => ⟨x.2, by rw [← h]⟩
    · have e2 : (List.ofFn fun j => ((J s).pa j).src) = (LfA s).map Subtype.val := by
        rw [hLfA]
        simp only [List.map_ofFn]
        congr 1
        funext j
        show ((J s).pa j).src = ((J s).starA (Fin.castAdd _ j)).1
        simp only [ExcSys.starA, Fin.append_left]
      rw [e2]
      exact k4.map Subtype.val
  have hconvB : ∀ s, ∃ TB : List V, TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B) ∧
      CycChain (fun x y => ∃ hx : x ∈ B, (τB s ⟨x, hx⟩ : V) = y) TB ∧
      (List.ofFn fun j => ((J s).pb j).tgt).Sublist TB := by
    intro s
    obtain ⟨k1, k2, k3, k4⟩ := hTB' s
    refine ⟨(TB' s).map Subtype.val, k1.map Subtype.val_injective, fun v => ?_, ?_, ?_⟩
    · rw [List.mem_map]
      exact ⟨fun ⟨x, _, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, k2 _, rfl⟩⟩
    · unfold CycChain at k3 ⊢
      have e : (TB' s).map Subtype.val ++ ((TB' s).map Subtype.val).take 1 =
          ((TB' s) ++ (TB' s).take 1).map Subtype.val := by simp
      rw [e, List.isChain_map]
      exact k3.imp fun x y h => ⟨x.2, by rw [← h]⟩
    · have e2 : (List.ofFn fun j => ((J s).pb j).tgt) = (LfB s).map Subtype.val := by
        rw [hLfB]
        simp only [List.map_ofFn]
        congr 1
        funext j
        show ((J s).pb j).tgt = ((J s).starB (Fin.castAdd _ j)).1
        simp only [ExcSys.starB, Fin.append_left]
      rw [e2]
      exact k4.map Subtype.val
  obtain ⟨a0, ha0⟩ := card_pos.mp (show 0 < #(Acl 0) by rw [hKM.card_A 0]; omega)
  obtain ⟨b0, hb0⟩ := card_pos.mp (show 0 < #(Bcl 0) by rw [hKM.card_B 0]; omega)
  have hAne : A.Nonempty := ⟨a0, hAclA 0 ha0⟩
  have hBne : B.Nonempty := ⟨b0, hBclB 0 hb0⟩
  set AR : Fin Nq → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ A, (τA s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starA j).1 ≠ u with hAR
  set BR : Fin Nq → V → V → Prop := fun s u v =>
    ∃ hu : u ∈ B, (τB s ⟨u, hu⟩ : V) = v ∧ ∀ j, ((J s).starB j).1 ≠ u with hBR
  have hglue : ∀ s, ∃ T TA TB : List V,
      (0 < (J s).ℓ → T.Nodup ∧ (∀ v, v ∈ T ↔ v ∈ A ∪ B ∪ (A₀ ∪ B₀)) ∧
        CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) T) ∧
      ((J s).ℓ = 0 → TA.Nodup ∧ (∀ v, v ∈ TA ↔ v ∈ A ∪ A₀) ∧
        TB.Nodup ∧ (∀ v, v ∈ TB ↔ v ∈ B ∪ B₀) ∧
        CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TA ∧
        CycChain (fun u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) TB) := by
    intro s
    rcases (hJ s).2.2 with hpos | hmes
    · obtain ⟨TA, a1, a2, a3, a4⟩ := hconvA s
      obtain ⟨TB, b1, b2, b3, b4⟩ := hconvB s
      obtain ⟨T, h1, h2, h3⟩ := exists_ham_of_side_cycles_ell hAB hA0 hB0 (J s) (hJ s).1 hpos
        (hRjs s) (hlinkJ s) (τA s) (hSA s) (hMA s) (hinjA s) TA a1 a2 a3 a4 (τB s) (hSB s)
        (hMB s) (hinjB s) TB b1 b2 b3 b4
      exact ⟨T, [], [], fun _ => ⟨h1, h2, h3⟩, fun h0 => absurd h0 (by omega)⟩
    · obtain ⟨TA, TB, h1, h2, h3, h4, h5, h6⟩ := exists_two_cycles_of_side_cycles hA0 hB0
        hKM.disj_exc (J s) hmes (hlinkJ s) (τA s) (hA1 s) hAne (hSA s) (hMA s) (hinjA s)
        (τB s) (hB1 s) hBne (hSB s) (hMB s) (hinjB s)
      exact ⟨[], TA, TB, fun h => absurd hmes.no_ab (by omega),
        fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  choose T TA TB hT using hglue
  have hcover : ∀ v, v ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro v
    simp only [mem_union]
    rcases hKM.cover v with h | h | ⟨i, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inl (hAclA i h))
    · exact Or.inl (Or.inr (hBclB i h))
  have hAadj : ∀ s u v, AR s u v → G.Adj u v := by
    rintro s u v ⟨hu, hτ, hnt⟩
    have h := hA3 s ⟨u, hu⟩ (hntA s ⟨u, hu⟩ hnt)
    rw [← hτ]
    exact h
  have hBadj : ∀ s u v, BR s u v → G.Adj u v := by
    rintro s u v ⟨hu, hτ, hnt⟩
    have h := hB3 s ⟨u, hu⟩ (hntB s ⟨u, hu⟩ hnt)
    rw [← hτ]
    exact h
  have hAm : ∀ s u v, AR s u v ∨ AR s v u → u ∈ A ∧ v ∈ A := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (τA s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (τA s ⟨v, hv⟩).2, hv⟩
  have hBm : ∀ s u v, BR s u v ∨ BR s v u → u ∈ B ∧ v ∈ B := by
    rintro s u v (⟨hu, hτ, -⟩ | ⟨hv, hτ, -⟩)
    · exact ⟨hu, by rw [← hτ]; exact (τB s ⟨u, hu⟩).2⟩
    · exact ⟨by rw [← hτ]; exact (τB s ⟨v, hv⟩).2, hv⟩
  have hAA : ∀ s t u v, s ≠ t → AR s u v → ¬ AR t u v ∧ ¬ AR t v u := by
    rintro s t u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ A := by rw [← hτ]; exact (τA s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hA4 s t ⟨u, hu⟩ ⟨v, hv⟩ hst (hntA s ⟨u, hu⟩ hnt) (Subtype.ext hτ)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 (hntA t ⟨u, hu⟩ hntt) (Subtype.ext hτt)
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 (hntA t ⟨v, hv⟩ hntt) (Subtype.ext hτt)
  have hBB : ∀ s t u v, s ≠ t → BR s u v → ¬ BR t u v ∧ ¬ BR t v u := by
    rintro s t u v hst ⟨hu, hτ, hnt⟩
    have hv : v ∈ B := by rw [← hτ]; exact (τB s ⟨u, hu⟩).2
    obtain ⟨k1, k2⟩ := hB4 s t ⟨u, hu⟩ ⟨v, hv⟩ hst (hntB s ⟨u, hu⟩ hnt) (Subtype.ext hτ)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨hu', hτt, hntt⟩ := h
      exact k1 (hntB t ⟨u, hu⟩ hntt) (Subtype.ext hτt)
    · obtain ⟨hv', hτt, hntt⟩ := h
      exact k2 (hntB t ⟨v, hv⟩ hntt) (Subtype.ext hτt)
  have hJm : ∀ s u v, Rj s u v → ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B) := fun s u v h =>
    ExcSys.not_both_of_mem_edges (hJ s).1 hAB hA0 hB0 h.2
  -- the step relation: symmetric, of degree at most two, living on the cycles
  have hEs : ∀ s u v, (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) →
      (AR s v u ∨ AR s u v ∨ BR s v u ∨ BR s u v ∨ Rj s v u) := by
    rintro s u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs s u v h))))
  have hEdeg :=
    fun s x => card_glue_nbrs_le hAB hA0 hB0 (J s) ((hJ s).1) (Rj := Rj s) (fun u v h => h.2) (τA s)
      (hSA s) (hMA s) (τB s) (hSB s) (hMB s) x
  have hEmem : ∀ s, ∀ u v, (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) →
      u ∈ A ∪ B ∪ (A₀ ∪ B₀) := by
    intro s u v h
    rcases h with h | h | h | h | h
    · exact mem_union_left _ (mem_union_left _ (hAm s u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_left _ (hAm s u v (Or.inr h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm s u v (Or.inl h)).1)
    · exact mem_union_left _ (mem_union_right _ (hBm s u v (Or.inr h)).1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      exact ((hJ s).1).mem_of_mem_toList hq (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _))
  have hEmemM : ∀ s, (J s).ℓ = 0 → ∀ u v,
      (AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v) → u ∈ A ∪ A₀ ∨ u ∈ B ∪ B₀ := by
    intro s hl0 u v h
    have hM : IsMES A A₀ B B₀ (J s) := by
      rcases (hJ s).2.2 with h' | h'
      · omega
      · exact h'
    rcases h with h | h | h | h | h
    · exact Or.inl (mem_union_left _ (hAm s u v (Or.inl h)).1)
    · exact Or.inl (mem_union_left _ (hAm s u v (Or.inr h)).1)
    · exact Or.inr (mem_union_left _ (hBm s u v (Or.inl h)).1)
    · exact Or.inr (mem_union_left _ (hBm s u v (Or.inr h)).1)
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      rcases hM.toList_side hq with hq' | hq'
      · exact Or.inl (hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)))
      · exact Or.inr (hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)))
  have hNA3 : 3 ≤ #A := by
    have h1 := card_le_card (hAclA 0)
    rw [hKM.card_A 0] at h1
    have h2 : 3 ≤ m := le_trans (le_max_right _ _) hNm'
    omega
  have hNB3 : 3 ≤ #B := by
    have h1 := card_le_card (hBclB 0)
    rw [hKM.card_B 0] at h1
    have h2 : 3 ≤ m := le_trans (le_max_right _ _) hNm'
    omega
  refine ⟨T, TA, TB, fun s u v => AR s u v ∨ AR s v u ∨ BR s u v ∨ BR s v u ∨ Rj s u v,
    fun s h1 => ⟨((hT s).1 h1).1, fun v => (((hT s).1 h1).2.1 v).mpr (hcover v),
      ((hT s).1 h1).2.2⟩,
    fun s h0 => ⟨((hT s).2 h0).1, ((hT s).2 h0).2.1, ((hT s).2 h0).2.2.2.2.1,
      ((hT s).2 h0).2.2.1, ((hT s).2 h0).2.2.2.1, ((hT s).2 h0).2.2.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_, fun s u v hG he => Or.inr (Or.inr (Or.inr (Or.inr ⟨hG, he⟩))), ?_, ?_⟩
  · rintro s u v (h | h | h | h | h)
    · exact hAadj s u v h
    · exact (hAadj s v u h).symm
    · exact hBadj s u v h
    · exact (hBadj s v u h).symm
    · exact h.1
  · rintro s u v (h | h | h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hRjs s u v h))))
  · intro s t u v hst h1 h2
    rcases h1 with h1 | h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 | h2
    all_goals first
      | exact (hAA s t u v hst h1).1 h2
      | exact (hAA s t u v hst h1).2 h2
      | exact (hAA s t v u hst h1).1 h2
      | exact (hAA s t v u hst h1).2 h2
      | exact (hBB s t u v hst h1).1 h2
      | exact (hBB s t u v hst h1).2 h2
      | exact (hBB s t v u hst h1).1 h2
      | exact (hBB s t v u hst h1).2 h2
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inl h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inl h2)).1
      | exact disjoint_left.mp hAB (hAm s u v (Or.inr h1)).1 (hBm t u v (Or.inr h2)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inl h2)).1 (hBm s u v (Or.inr h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inl h1)).1
      | exact disjoint_left.mp hAB (hAm t u v (Or.inr h2)).1 (hBm s u v (Or.inr h1)).1
      | exact (hJm t u v h2).1 (hAm s u v (Or.inl h1))
      | exact (hJm t u v h2).1 (hAm s u v (Or.inr h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inl h1))
      | exact (hJm t u v h2).2 (hBm s u v (Or.inr h1))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inl h2))
      | exact (hJm s u v h1).1 (hAm t u v (Or.inr h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inl h2))
      | exact (hJm s u v h1).2 (hBm t u v (Or.inr h2))
      | exact hst (hJdisj s t _ h1.2 h2.2)
  · intro s hl0 u v h
    have hM : IsMES A A₀ B B₀ (J s) := by
      rcases (hJ s).2.2 with h' | h'
      · omega
      · exact h'
    rcases h with h | h | h | h | h
    · have := hAm s u v (Or.inl h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hAm s u v (Or.inr h)
      exact Or.inl ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inl h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · have := hBm s u v (Or.inr h)
      exact Or.inr ⟨mem_union_left _ this.1, mem_union_left _ this.2⟩
    · obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp h.2
      rcases hM.toList_side hq with hq' | hq'
      · exact Or.inl ⟨hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)),
          hq' v (mem_of_mem_pathEdges he v (Sym2.mem_mk_right _ _))⟩
      · exact Or.inr ⟨hq' u (mem_of_mem_pathEdges he u (Sym2.mem_mk_left _ _)),
          hq' v (mem_of_mem_pathEdges he v (Sym2.mem_mk_right _ _))⟩
  · rintro s u v (h | h | h | h | h)
    · exact Or.inl (hAm s u v (Or.inl h))
    · exact Or.inl (hAm s u v (Or.inr h))
    · exact Or.inr (Or.inl (hBm s u v (Or.inl h)))
    · exact Or.inr (Or.inl (hBm s u v (Or.inr h)))
    · exact Or.inr (Or.inr h.2)

  · intro s hpos u v
    obtain ⟨h1, h2, h3⟩ := (hT s).1 hpos
    refine glue_exact_ham (hEs s) (fun x => by convert hEdeg s x) h1 h3 ?_
      (fun u v h => (h2 u).mpr (hEmem s u v h)) u v
    rw [length_eq_card_of_nodup_mem h1 h2]
    exact hNA3.trans (card_le_card (fun x hx => mem_union_left _ (mem_union_left _ hx)))
  · intro s hl0 u v
    obtain ⟨a1, a2, b1, b2, a3, b3⟩ := (hT s).2 hl0
    refine glue_exact_two (hEs s) (fun x => by convert hEdeg s x) a1 a3 ?_ b1 b3 ?_ (fun u v h => ?_) u v
    · rw [length_eq_card_of_nodup_mem a1 a2]
      exact hNA3.trans (card_le_card subset_union_left)
    · rw [length_eq_card_of_nodup_mem b1 b2]
      exact hNB3.trans (card_le_card subset_union_left)
    · rcases hEmemM s hl0 u v h with h' | h'
      · exact Or.inl ((a2 u).mpr h')
      · exact Or.inr ((b2 u).mpr h')

end CKLOT
