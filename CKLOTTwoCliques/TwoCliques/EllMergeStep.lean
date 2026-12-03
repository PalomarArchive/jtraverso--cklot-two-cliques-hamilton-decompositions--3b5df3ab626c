/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.EllRemerge

/-!
# One ordered merging step (Lemmas 5.4.5 and 5.4.6 for one path sequence)

`exists_ordered_merge_step`: as `exists_merge_step`, but the merged Hamilton cycle visits a
prescribed list `L` of tails of the path sequence in the order of `L`. Each tail `t` is identified
with its first visit of the merging cluster `S = V_{i+2}` (two or three steps later), and the
merge is done by `exists_ordered_merge_through_pair`. The reserve parameters are those of
`exists_merge_step` except `τ = p/256` and `ν = p³ε/32768` (the ordered Hamilton threshold needs
`64τ ≤ γ`); at most `ν³ m` tails can be prescribed.
-/

@[expose] public section

namespace CKLOT

open Finset
open scoped Classical

universe u

variable {X : Type*}

open OverfullWork.DirectedRobustExpansion in
/-- **One ordered merging step** (Lemmas 5.4.5 and 5.4.6 for one path sequence): the 1-factor `σ` winds around the
cycle of clusters except at the tails of a path sequence with home `i`; if the available reserve
`H''` from `S = V_{i+2}` to `V_{i+3}` has minimum degree `pm/4`, codegrees at most `4p²m` and
relative density `(1 - ε) p` on `ε`-sets, then the arcs of `σ` leaving `S` can be replaced by arcs
of `H''` to obtain a permutation with a single orbit, which visits the prescribed tails `L` of
the path sequence in this order (a cyclic enumeration `T'` contains `L` as a sublist). -/
theorem exists_ordered_merge_step (p ε : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 10240) :
    ∃ N : ℕ, ∀ {X : Type u} [Fintype X] [DecidableEq X] {n m : ℕ} (cl : Fin (n + 1) → Finset X)
      (σ : Equiv.Perm X) (i : Fin (n + 1)) (Tails : Finset X) (H'' : X → X → Prop),
      4 ≤ n + 1 → (∀ t, #(cl t) = m) → (Pairwise fun a b => Disjoint (cl a) (cl b)) →
      (∀ x, ∃ t, x ∈ cl t) → N ≤ m → (16 : ℝ) * m ≤ (1 / 4 * p * m) ^ 2 →
      (∀ x ∈ Tails, x ∈ cl i ∨ x ∈ cl ((finRotate (n + 1)).symm i)) →
      (∀ x t, x ∉ Tails → x ∈ cl t → σ x ∈ cl (finRotate (n + 1) t)) →
      (∀ x ∈ Tails, (σ x ∈ cl i ∨ σ x ∈ cl (finRotate (n + 1) i)) ∧ σ x ∉ Tails) →
      let S := cl (finRotate (n + 1) (finRotate (n + 1) i))
      let T := cl (finRotate (n + 1) (finRotate (n + 1) (finRotate (n + 1) i)))
      (∀ a ∈ S, 1 / 4 * p * m ≤ (#(T.filter (H'' a ·)) : ℝ)) →
      (∀ y ∈ T, 1 / 4 * p * m ≤ (#(S.filter (H'' · y)) : ℝ)) →
      (∀ y ∈ T, ∀ y' ∈ T, y ≠ y' →
        (#(S.filter fun a => H'' a y ∧ H'' a y') : ℝ) ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
        (#(T.filter fun y => H'' a y ∧ H'' a' y) : ℝ) ≤ (p / (1 / 2)) ^ 2 * m) →
      (∀ A ⊆ S, ∀ B ⊆ T, ε * m ≤ (#A : ℝ) → ε * m ≤ (#B : ℝ) →
        (1 - ε) * p * #A * #B ≤ ((∑ y ∈ B, #(A.filter (H'' · y)) : ℕ) : ℝ)) →
      ∀ L : List X, L.Nodup → (∀ t ∈ L, t ∈ Tails) →
        (L.length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * m →
      ∃ τ' : Equiv.Perm X, (∀ x y, τ'.SameCycle x y) ∧ (∀ x ∉ S, τ' x = σ x) ∧
        (∀ x ∈ S, H'' x (τ' x)) ∧
        ∃ T' : List X, T'.Nodup ∧ (∀ v, v ∈ T') ∧ CycChain (fun u w => τ' u = w) T' ∧
          L.Sublist T' := by
  have hp2 : p ^ 2 ≤ 1 := pow_le_one₀ hp.le hp1
  have hp3 : p ^ 3 ≤ p := by
    have : p ^ 3 = p * p ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right hp.le hp2
  have hε1 : ε ≤ 1 := by linarith
  have hpε : p ^ 3 * ε ≤ p * ε := mul_le_mul_of_nonneg_right hp3 hε.le
  have hpε' : p * ε ≤ p := mul_le_of_le_one_right hp.le hε1
  have hpe0 : 0 < p * ε := mul_pos hp hε
  obtain ⟨N, hN⟩ := exists_ordered_merge_through_pair.{u} p ε (1 / 2) (1 / 4)
    (p ^ 3 * ε / 32768) (p / 256) (p / 4) hp hε (by linarith) (by norm_num) (by norm_num)
    (by positivity)
    (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num; linarith)
    (by
      have : (p / 256) * (1 / 4 * p) ^ 2 = p ^ 3 / 4096 := by ring
      rw [this]
      have : p ^ 3 * ε ≤ p ^ 3 := mul_le_of_le_one_right (by positivity) hε1
      linarith)
    (by
      have : (1 - ε) * p * ε = (1 - ε) * (p * ε) := by ring
      rw [this]
      have h1 : (1 / 2) * (p * ε) ≤ (1 - ε) * (p * ε) :=
        mul_le_mul_of_nonneg_right (by linarith) hpe0.le
      linarith)
  refine ⟨max N 1, ?_⟩
  intro X _ _ n m cl σ i Tails H'' hk hcard hdisj hcov hN' hdiag hT hstep htail S T hout hin
    hcod1 hcod2 hdens L hLnd hLT hLlen
  have hnx : ∀ t, finRotate (n + 1) t = t + 1 := finRotate_apply
  have hall := orbit_meets_far (by omega) cl hdisj hcov σ i Tails hT hstep htail
  -- `S` contains no tail, so `σ` maps `S` into `T`
  have hSnot : ∀ b ∈ S, b ∉ Tails := by
    intro b hb hbT
    have hb' : b ∈ cl (i + 1 + 1) := by simpa only [S, hnx] using hb
    rcases hT b hbT with h | h
    · exact fin_add_two_ne (by omega) i (eq_of_mem_cl hdisj hb' h)
    · have h1 := eq_of_mem_cl hdisj hb' h
      have h2 : finRotate (n + 1) (i + 1 + 1) = i := by rw [h1, Equiv.apply_symm_apply]
      rw [hnx] at h2
      exact fin_add_three_ne hk i h2
  have hσST : ∀ b ∈ S, σ b ∈ T := fun b hb => hstep b _ (hSnot b hb) hb
  have hSc : #S = m := hcard _
  have hTc : #T = m := hcard _
  have hinj : Set.InjOn σ ↑S := fun a _ b _ h => σ.injective h
  let D : Digraph S := ⟨fun a b => H'' a (σ b)⟩
  have hSm : (#S : ℝ) = m := by exact_mod_cast hSc
  have hin' : ∀ v : S, 1 / 4 * p * (#S : ℝ) ≤ (inDegree D v : ℝ) := by
    intro v
    have e : inDegree D v = #(S.filter (H'' · (σ v))) := by
      unfold inDegree inNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ v)) using 2
    rw [e, hSm]
    exact hin (σ v) (hσST v v.2)
  have hout' : ∀ v : S, 1 / 4 * p * (#S : ℝ) ≤ (outDegree D v : ℝ) := by
    intro v
    have e : outDegree D v = #(T.filter (H'' v ·)) := by
      unfold outDegree
      convert card_filter_subtype_map σ hσST hinj (hSc.trans hTc.symm) (H'' v) using 2
    rw [e, hSm]
    exact hout v v.2
  have hcI : ∀ x y : S, x ≠ y → (commonInNeighbours D x y : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S := by
    intro x y hxy
    have e : commonInNeighbours D x y = #(S.filter fun a => H'' a (σ x) ∧ H'' a (σ y)) := by
      unfold commonInNeighbours
      convert card_filter_subtype (S := S) (fun a => H'' a (σ x) ∧ H'' a (σ y)) using 2 <;>
        (ext; simp [D])
    rw [e, hSm]
    exact hcod1 (σ x) (hσST x x.2) (σ y) (hσST y y.2)
      (fun h => hxy (Subtype.ext (σ.injective h)))
  have hcO : ∀ x y : S, x ≠ y →
      (commonInNeighbours (reverseArcs D) x y : ℝ) ≤ (p / (1 / 2)) ^ 2 * #S := by
    intro x y hxy
    have e : commonInNeighbours (reverseArcs D) x y =
        #(T.filter fun z => H'' x z ∧ H'' y z) := by
      unfold commonInNeighbours reverseArcs
      convert card_filter_subtype_map σ hσST hinj (hSc.trans hTc.symm)
        (fun z => H'' x z ∧ H'' y z) using 2 <;> (ext; simp [D])
    rw [e, hSm]
    exact hcod2 x x.2 y y.2 (fun h => hxy (Subtype.ext h))
  have hreg : ∀ A B : Finset S, ε * (#S : ℝ) ≤ (#A : ℝ) → ε * (#S : ℝ) ≤ (#B : ℝ) →
      (1 - ε) * p * (#A : ℝ) * (#B : ℝ) ≤ (incidences D A B : ℝ) := by
    intro A B hA hB
    let A' : Finset X := A.map (Function.Embedding.subtype _)
    let B' : Finset X := B.map ⟨fun b : S => σ b, fun a b h => Subtype.ext (σ.injective h)⟩
    have hA' : A' ⊆ S := fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_map.mp hx; exact a.2
    have hB' : B' ⊆ T := fun x hx => by
      obtain ⟨b, -, rfl⟩ := mem_map.mp hx; exact hσST b b.2
    have hcA : #A' = #A := card_map _
    have hcB : #B' = #B := card_map _
    have h := hdens A' hA' B' hB' (by rw [hcA, ← hSm]; exact hA) (by rw [hcB, ← hSm]; exact hB)
    rw [hcA, hcB] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    unfold incidences inNeighbours
    rw [sum_map]
    refine sum_congr rfl fun v _ => ?_
    rw [filter_map, card_map]
    congr 1
  -- the first visit of `S` after each tail
  have hS_def : ∀ x, x ∈ S ↔ x ∈ cl (i + 1 + 1) := fun x => by simp only [S, hnx]
  have hnotS_i : ∀ x ∈ cl i, x ∉ S := fun x hx hxS =>
    fin_add_two_ne (by omega) i (eq_of_mem_cl hdisj ((hS_def x).mp hxS) hx)
  have hnotS_i1 : ∀ x ∈ cl (i + 1), x ∉ S := fun x hx hxS =>
    fin_add_one_ne (by omega) (i + 1) (eq_of_mem_cl hdisj ((hS_def x).mp hxS) hx)
  have hnotT_i1 : ∀ x ∈ cl (i + 1), x ∉ Tails := by
    intro x hx hxT
    rcases hT x hxT with h | h
    · exact fin_add_one_ne (by omega) i (eq_of_mem_cl hdisj hx h)
    · have h1 := eq_of_mem_cl hdisj hx h
      have h2 : finRotate (n + 1) (i + 1) = i := by rw [h1, Equiv.apply_symm_apply]
      rw [hnx] at h2
      exact fin_add_two_ne (by omega) i h2
  let hit : X → X := fun t => if σ t ∈ cl i then σ (σ (σ t)) else σ (σ t)
  have hhit : ∀ t ∈ Tails, hit t ∈ S ∧ ∃ k, (σ^[k] t) = hit t ∧ ∀ j < k, (σ^[j] t) ∉ S := by
    intro t ht
    obtain ⟨h1, h2⟩ := htail t ht
    have ht0 : t ∉ S := fun h => hSnot t h ht
    by_cases hc : σ t ∈ cl i
    · have hs2 : σ (σ t) ∈ cl (i + 1) := by
        have := hstep (σ t) i h2 hc
        rwa [hnx] at this
      have hs3 : σ (σ (σ t)) ∈ S := by
        have := hstep (σ (σ t)) (i + 1) (hnotT_i1 _ hs2) hs2
        rw [hnx] at this
        exact (hS_def _).mpr this
      refine ⟨by simp only [hit, if_pos hc]; exact hs3, 3,
        by show σ (σ (σ t)) = hit t; simp only [hit, if_pos hc], fun j hj => ?_⟩
      rcases j with _ | _ | _ | j
      · exact ht0
      · exact hnotS_i _ hc
      · exact hnotS_i1 _ hs2
      · omega
    · have hc' : σ t ∈ cl (i + 1) := by
        rcases h1 with h | h
        · exact absurd h hc
        · rwa [hnx] at h
      have hs2 : σ (σ t) ∈ S := by
        have := hstep (σ t) (i + 1) h2 hc'
        rw [hnx] at this
        exact (hS_def _).mpr this
      refine ⟨by simp only [hit, if_neg hc]; exact hs2, 2,
        by show σ (σ t) = hit t; simp only [hit, if_neg hc], fun j hj => ?_⟩
      rcases j with _ | _ | j
      · exact ht0
      · exact hnotS_i1 _ hc'
      · omega
  have hhit_inj : ∀ t ∈ Tails, ∀ t' ∈ Tails, hit t = hit t' → t = t' := by
    intro t ht t' ht' h
    have k1 := (htail t ht).2
    have k2 := (htail t' ht').2
    by_cases hc : σ t ∈ cl i <;> by_cases hc' : σ t' ∈ cl i <;>
      simp only [hit, hc, hc', ↓reduceIte] at h
    · exact σ.injective (σ.injective (σ.injective h))
    · exact absurd (by rw [σ.injective (σ.injective h)]; exact ht') k1
    · exact absurd (by rw [← σ.injective (σ.injective h)]; exact ht) k2
    · exact σ.injective (σ.injective h)
  have hS0 : 0 < #S := by
    rw [hSc]
    exact lt_of_lt_of_le Nat.one_pos ((le_max_right N 1).trans hN')
  obtain ⟨s1, hs1⟩ := card_pos.mp hS0
  let s0 : S := ⟨s1, hs1⟩
  let hitS : X → S := fun t => if h : hit t ∈ S then ⟨hit t, h⟩ else s0
  have hhitS : ∀ t ∈ Tails, (hitS t : X) = hit t := fun t ht => by
    simp only [hitS, dif_pos (hhit t ht).1]
  let ps : List (X × S) := L.map fun t => (t, hitS t)
  have hps1 : ps.map Prod.fst = L := by
    simp only [ps, List.map_map]
    conv_rhs => rw [← List.map_id L]
    rfl
  have hps2 : (ps.map Prod.snd).Nodup := by
    simp only [ps, List.map_map]
    refine hLnd.map_on fun t ht t' ht' h => hhit_inj t (hLT t ht) t' (hLT t' ht') ?_
    rw [← hhitS t (hLT t ht), ← hhitS t' (hLT t' ht')]
    exact congrArg Subtype.val h
  have hps3 : (ps.length : ℝ) ≤ (p ^ 3 * ε / 32768) ^ 3 * (#S : ℝ) := by
    simp only [ps, List.length_map]
    rw [hSm]
    exact hLlen
  have hps4 : ∀ q ∈ ps, ∃ k, (σ^[k] q.1) = q.2 ∧ ∀ j < k, (σ^[j] q.1) ∉ S := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    obtain ⟨k, hk1, hk2⟩ := (hhit t (hLT t ht)).2
    refine ⟨k, ?_, hk2⟩
    show (σ^[k] t) = (hitS t : X)
    rw [hk1, hhitS t (hLT t ht)]
  obtain ⟨τ', h1, h2, h3, T', hT1, hT2, hT3, hT4⟩ := hN σ S H'' hall
    (by rw [hSc]; exact (le_max_left _ _).trans hN') (by rw [hSc]; linarith)
    hin' hout' hcI hcO hreg ps hps2 hps3 hps4
  exact ⟨τ', h1, h2, h3, T', hT1, hT2, hT3, hps1 ▸ hT4⟩

end CKLOT
