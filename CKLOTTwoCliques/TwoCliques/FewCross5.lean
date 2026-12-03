/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.FewCross4

/-!
# Properties of the exceptional systems of §3.4

`fcSys_spec`: given matchings `IsFCMatch` and picks `IsFCAsg`, the systems `fcSys` are Hamilton
exceptional systems with `ℓ = 1` (for `s ∈ E`) or matching exceptional systems (for `s ∉ E`)
whose paths follow edges of `Gs`; they are pairwise edge-disjoint, their edges are exactly the
matching edges and the used pick edges, and their vertices are exceptional vertices, matching
vertices or used picks.
-/

@[expose] public section

namespace CKLOT

open Finset OverfullWork.PrunedCore

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem infix_pre {α : Type*} (x u : α) (m post : List α) :
    [x, u] <:+: [x] ++ (u :: m) ++ post := ⟨[], m ++ post, by simp⟩

theorem infix_post {α : Type*} (pre m : List α) (z y : α) (h : m ≠ []) (hz : m.getLast h = z) :
    [z, y] <:+: pre ++ m ++ [y] := by
  obtain ⟨m', hm'⟩ : ∃ m', m = m' ++ [z] := ⟨m.dropLast, by
    rw [← hz]; exact (List.dropLast_append_getLast h).symm⟩
  exact ⟨pre ++ m', [], by simp [hm']⟩

/-- **The systems of §3.4.** -/
theorem fcSys_spec (Gs : SimpleGraph V) [DecidableRel Gs.Adj] {A A₀ B B₀ : Finset V}
    (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B)
    (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀) {E : Finset ι} {M : ι → Bool → V × V}
    (hM : IsFCMatch Gs A A₀ B B₀ E M) {K : ℕ} {clsA clsB : ι → Option (Fin K)}
    {CA CB : Fin K → Finset V} {g : V → ι → Bool → V}
    (hg : IsFCAsg Gs (fcVerts M E) A A₀ B B₀ clsA clsB CA CB (A₀ ∪ B₀) g) {ε₀ : ℝ}
    (hsq : (2 : ℝ) ≤ √ε₀ * Fintype.card V) :
    (∀ s ∈ E, IsHES A A₀ B B₀ ε₀ (Fintype.card V) (fcSys M E A₀ B₀ g s) ∧
      (fcSys M E A₀ B₀ g s).ℓ = 1) ∧
    (∀ s ∉ E, IsMES A A₀ B B₀ (fcSys M E A₀ B₀ g s)) ∧
    (∀ s, ∀ q ∈ (fcSys M E A₀ B₀ g s).paths, Link Gs.Adj q.src q.inner q.tgt) ∧
    (∀ s t, ∀ e ∈ (fcSys M E A₀ B₀ g s).edges, e ∈ (fcSys M E A₀ B₀ g t).edges → s = t) ∧
    (∀ s ∈ E, ∀ c, s((M s c).1, (M s c).2) ∈ (fcSys M E A₀ B₀ g s).edges) ∧
    (∀ v ∈ A₀ ∪ B₀, ∀ s c, FCUsed B₀ (fcVerts M E) v s c →
      s(v, g v s c) ∈ (fcSys M E A₀ B₀ g s).edges) ∧
    (∀ s, ∀ x ∈ (fcSys M E A₀ B₀ g s).verts, x ∈ A₀ ∪ B₀ ∨ x ∈ fcVerts M E s ∨
      ∃ v ∈ A₀ ∪ B₀, ∃ c, FCUsed B₀ (fcVerts M E) v s c ∧ x = g v s c) := by
  set V₀ := A₀ ∪ B₀ with hV₀
  set Q := fcVerts M E with hQ
  have hST : Disjoint (A₀ ∪ A) (B₀ ∪ B) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hA₀B₀, hA₀B⟩,
      disjoint_union_right.mpr ⟨hAB₀, hAB⟩⟩
  have hxA : ∀ s ∈ E, ∀ c, (M s c).1 ∈ A₀ ∪ A := fun s hs c => (hM.mem s hs c).1
  have hyB : ∀ s ∈ E, ∀ c, (M s c).2 ∈ B₀ ∪ B := fun s hs c => (hM.mem s hs c).2.1
  have hQmem : ∀ s ∈ E, ∀ c, (M s c).1 ∈ Q s ∧ (M s c).2 ∈ Q s := by
    intro s hs c
    simp only [hQ, fcVerts, hs, ↓reduceIte]
    cases c <;> simp
  have hQE : ∀ s, ∀ x ∈ Q s, s ∈ E ∧ ∃ c, x = (M s c).1 ∨ x = (M s c).2 := by
    intro s x hx
    simp only [hQ, fcVerts] at hx
    split_ifs at hx with hs
    · simp only [mem_insert, mem_singleton] at hx
      refine ⟨hs, ?_⟩
      rcases hx with h | h | h | h
      exacts [⟨false, Or.inl h⟩, ⟨false, Or.inr h⟩, ⟨true, Or.inl h⟩, ⟨true, Or.inr h⟩]
    · simp at hx
  -- sides
  have hxB₀ : ∀ s ∈ E, ∀ c, (M s c).1 ∉ B₀ := fun s hs c h =>
    disjoint_left.mp hST (hxA s hs c) (mem_union_left _ h)
  have hyA₀ : ∀ s ∈ E, ∀ c, (M s c).2 ∉ A₀ := fun s hs c h =>
    disjoint_left.mp hST (mem_union_left _ h) (hyB s hs c)
  have hgside : ∀ w ∈ V₀, ∀ s c, FCUsed B₀ Q w s c → g w s c ∈ A ∨ g w s c ∈ B := by
    intro w hw s c hu
    have := hg.side w hw s c hu
    split_ifs at this
    · exact Or.inl this
    · exact Or.inr this
  have hgV₀ : ∀ w ∈ V₀, ∀ s c, FCUsed B₀ Q w s c → g w s c ∉ V₀ := by
    intro w hw s c hu h
    rcases hgside w hw s c hu with h' | h' <;> rcases mem_union.mp h with h'' | h''
    · exact disjoint_left.mp hAA₀ h' h''
    · exact disjoint_left.mp hAB₀ h' h''
    · exact disjoint_left.mp hA₀B h'' h'
    · exact disjoint_left.mp hBB₀ h' h''
  have huA : ∀ s ∈ E, ∀ c, FCUsed B₀ Q (M s c).1 s false := fun s hs c =>
    Or.inr (by simp [hxB₀ s hs c])
  have huB : ∀ s ∈ E, ∀ c, (M s c).2 ∈ V₀ → FCUsed B₀ Q (M s c).2 s true := by
    intro s hs c h
    refine Or.inr ?_
    have : (M s c).2 ∈ B₀ := (mem_union.mp h).resolve_left (hyA₀ s hs c)
    simp [this]
  have huoff : ∀ v s c, v ∉ Q s → FCUsed B₀ Q v s c := fun v s c h => Or.inl h
  -- the candidates
  set F := fun s => fcCand M E A₀ B₀ s with hF
  have hne : ∀ s, ∀ p ∈ (F s).paths, p ≠ [] := fun s => fcCand_ne_nil M E A₀ B₀ s
  have hs : ∀ s, ∀ p ∈ (F s).paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀ := by
    intro s p hp u m hpum hm
    subst hm
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨-, c, rfl⟩ | ⟨v, hv, -, rfl⟩ | ⟨v, hv, -, rfl⟩
    · simp at hpum
    · simp only [List.cons.injEq, and_true] at hpum; exact hpum ▸ mem_union_left _ hv
    · simp only [List.cons.injEq, and_true] at hpum; exact hpum ▸ mem_union_right _ hv
  have hint : ∀ s, ∀ p ∈ (F s).paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀ := by
    intro s p hp u m hpum v hv
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨-, c, rfl⟩ | ⟨w, -, -, rfl⟩ | ⟨w, -, -, rfl⟩ <;>
      · simp only [List.cons.injEq] at hpum
        rw [← hpum.2] at hv
        simp at hv
  have hU : ∀ s, ∀ p ∈ (F s).paths, ∀ u m, p = u :: m → (u ∈ V₀ → FCUsed B₀ Q u s false) ∧
      ((u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ →
        FCUsed B₀ Q ((u :: m).getLast (List.cons_ne_nil _ _)) s true) := by
    intro s p hp u m hpum
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, rfl⟩ | ⟨v, -, hvQ, rfl⟩ |
        ⟨v, -, hvQ, rfl⟩
    · simp only [List.cons.injEq] at hpum
      obtain ⟨rfl, rfl⟩ := hpum
      exact ⟨fun _ => huA s hsE c, fun h => by simpa using huB s hsE c (by simpa using h)⟩
    · simp only [List.cons.injEq] at hpum
      obtain ⟨rfl, rfl⟩ := hpum
      exact ⟨fun _ => huoff _ s _ hvQ, fun _ => huoff _ s _ hvQ⟩
    · simp only [List.cons.injEq] at hpum
      obtain ⟨rfl, rfl⟩ := hpum
      exact ⟨fun _ => huoff _ s _ hvQ, fun _ => huoff _ s _ hvQ⟩
  -- the vertices of the candidates
  have hLA : ∀ s, ∀ v ∈ fcLA M E A₀ s, v ∈ A₀ ∧ v ∉ Q s := fun s v hv =>
    mem_sdiff.mp (Finset.mem_toList.mp hv)
  have hLB : ∀ s, ∀ v ∈ fcLB M E B₀ s, v ∈ B₀ ∧ v ∉ Q s := fun s v hv =>
    mem_sdiff.mp (Finset.mem_toList.mp hv)
  have hnd : ∀ s, (F s).verts.Nodup := by
    intro s
    simp only [hF, fcCand_verts]
    refine List.Nodup.append ?_ (List.Nodup.append (nodup_toList _) (nodup_toList _) ?_) ?_
    · split_ifs with hsE
      · have h1 := hM.ne₁ s hsE
        have h2 := hM.ne₂ s hsE
        have hxy : ∀ c c', (M s c).1 ≠ (M s c').2 := fun c c' h =>
          disjoint_left.mp hST (hxA s hsE c) (h ▸ hyB s hsE c')
        have h3 := hxy false false
        have h4 := hxy false true
        have h5 := hxy true false
        have h6 := hxy true true
        exact List.nodup_cons.mpr ⟨by simp [h3, h1, h4], List.nodup_cons.mpr
          ⟨by simp [Ne.symm h5, h2], List.nodup_cons.mpr ⟨by simp [h6], List.nodup_singleton _⟩⟩⟩
      · exact List.nodup_nil
    · intro x hx1 hx2
      exact disjoint_left.mp hA₀B₀ (hLA s x hx1).1 (hLB s x hx2).1
    · intro x hx1 hx2
      have hx : x ∉ Q s := by
        rcases List.mem_append.mp hx2 with h | h
        · exact (hLA s x h).2
        · exact (hLB s x h).2
      split_ifs at hx1 with hsE
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl
        · exact hx (hQmem s hsE false).1
        · exact hx (hQmem s hsE false).2
        · exact hx (hQmem s hsE true).1
        · exact hx (hQmem s hsE true).2
      · simp at hx1
  have hgout : ∀ s, ∀ w ∈ V₀, ∀ b, FCUsed B₀ Q w s b → ∀ p ∈ (F s).paths, g w s b ∉ p := by
    intro s w hw b hu p hp hgp
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, rfl⟩ | ⟨v, hv, -, rfl⟩ |
        ⟨v, hv, -, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hgp
      rcases hgp with h | h
      · exact hg.notQ w hw s b hu (h ▸ (hQmem s hsE c).1)
      · exact hg.notQ w hw s b hu (h ▸ (hQmem s hsE c).2)
    · simp only [List.mem_singleton] at hgp
      exact hgV₀ w hw s b hu (hgp ▸ mem_union_left _ hv)
    · simp only [List.mem_singleton] at hgp
      exact hgV₀ w hw s b hu (hgp ▸ mem_union_right _ hv)
  have hcov : ∀ s, ∀ v ∈ V₀, v ∈ (F s).verts := by
    intro s v hv
    simp only [hF, fcCand_verts, List.mem_append]
    by_cases hvQ : v ∈ Q s
    · obtain ⟨hsE, c, h | h⟩ := hQE s v hvQ <;> left <;> cases c <;> simp [hsE, h]
    · right
      rcases mem_union.mp hv with h | h
      · exact Or.inl (Finset.mem_toList.mpr (mem_sdiff.mpr ⟨h, hvQ⟩))
      · exact Or.inr (Finset.mem_toList.mpr (mem_sdiff.mpr ⟨h, hvQ⟩))
  have hexc : ∀ s, IsExcCover A A₀ B B₀ (fcSys M E A₀ B₀ g s) := by
    intro s
    have hsingle : ∀ v, v ∈ V₀ →
        (extPath V₀ (fun v c => g v s c) v []).src = g v s false ∧
        (extPath V₀ (fun v c => g v s c) v []).tgt = g v s true ∧
        (extPath V₀ (fun v c => g v s c) v []).inner = [v] := by
      intro v hv
      refine ⟨?_, ?_, by simp [extPath]⟩
      · rw [extPath_src (fun _ => hv)]; simp [hv]
      · rw [extPath_tgt (fun _ => hv)]; simp [hv]
    have hsrc : ∀ hsE : s ∈ E, ∀ c, (extPath V₀ (fun v c => g v s c) (M s c).1
        [(M s c).2]).src ∈ A := by
      intro hsE c
      rw [extPath_src (fun h => absurd h (List.cons_ne_nil _ _))]
      split_ifs with h
      · have hA₀ : (M s c).1 ∈ A₀ := (mem_union.mp h).resolve_right (hxB₀ s hsE c)
        have := hg.side _ h s false (huA s hsE c)
        simpa [hA₀] using this
      · rcases mem_union.mp (hxA s hsE c) with h' | h'
        · exact absurd (mem_union_left _ h') h
        · exact h'
    have htgt : ∀ hsE : s ∈ E, ∀ c, (extPath V₀ (fun v c => g v s c) (M s c).1
        [(M s c).2]).tgt ∈ B := by
      intro hsE c
      rw [extPath_tgt (fun h => absurd h (List.cons_ne_nil _ _))]
      simp only [List.getLast_cons_cons, List.getLast_singleton]
      by_cases h : (M s c).2 ∈ V₀
      · simp only [h, ↓reduceIte]
        have := hg.side _ h s true (huB s hsE c h)
        simpa [hyA₀ s hsE c] using this
      · simp only [h, ↓reduceIte]
        rcases mem_union.mp (hyB s hsE c) with h' | h'
        · exact absurd (mem_union_right _ h') h
        · exact h'
    have hjE : ∀ j : Fin (fcSys M E A₀ B₀ g s).ℓ, s ∈ E := fun j => by
      by_contra h
      have := j.2
      simp [fcSys, ExcCand.extend, fcCand, h] at this
    refine ⟨extend_verts_nodup' (fun w b => FCUsed B₀ Q w s b) (hU s) (hs s) (hnd s)
      (hgout s) (fun w hw w' hw' b b' hu hu' h => hg.inj_s s w hw w' hw' b b' hu hu' h),
      ExcCand.extend_inner_mem (hs s) (hint s), ExcCand.extend_cover (hs s) (hcov s),
      fun j => hsrc (hjE j) false, fun j => htgt (hjE j) false, fun j => hsrc (hjE j) true,
      fun j => htgt (hjE j) true, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_⟩
    · obtain ⟨hv, hvQ⟩ := hLA s _ (List.getElem_mem k.2)
      rw [show (fcSys M E A₀ B₀ g s).aa k = extPath V₀ (fun v c => g v s c) ((fcLA M E A₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_left _ hv)).1]
      have := hg.side _ (mem_union_left _ hv) s false (huoff _ s _ hvQ)
      simpa [hv] using this
    · obtain ⟨hv, hvQ⟩ := hLA s _ (List.getElem_mem k.2)
      rw [show (fcSys M E A₀ B₀ g s).aa k = extPath V₀ (fun v c => g v s c) ((fcLA M E A₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_left _ hv)).2.1]
      have := hg.side _ (mem_union_left _ hv) s true (huoff _ s _ hvQ)
      simpa [hv] using this
    · obtain ⟨hv, -⟩ := hLA s _ (List.getElem_mem k.2)
      rw [show (fcSys M E A₀ B₀ g s).aa k = extPath V₀ (fun v c => g v s c) ((fcLA M E A₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_left _ hv)).2.2]; simp
    · obtain ⟨hv, hvQ⟩ := hLB s _ (List.getElem_mem k.2)
      have hvA : _ ∉ A₀ := fun h => disjoint_left.mp hA₀B₀ h hv
      rw [show (fcSys M E A₀ B₀ g s).bb k = extPath V₀ (fun v c => g v s c) ((fcLB M E B₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_right _ hv)).1]
      have := hg.side _ (mem_union_right _ hv) s false (huoff _ s _ hvQ)
      simpa [hvA] using this
    · obtain ⟨hv, hvQ⟩ := hLB s _ (List.getElem_mem k.2)
      have hvA : _ ∉ A₀ := fun h => disjoint_left.mp hA₀B₀ h hv
      rw [show (fcSys M E A₀ B₀ g s).bb k = extPath V₀ (fun v c => g v s c) ((fcLB M E B₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_right _ hv)).2.1]
      have := hg.side _ (mem_union_right _ hv) s true (huoff _ s _ hvQ)
      simpa [hvA] using this
    · obtain ⟨hv, -⟩ := hLB s _ (List.getElem_mem k.2)
      rw [show (fcSys M E A₀ B₀ g s).bb k = extPath V₀ (fun v c => g v s c) ((fcLB M E B₀ s)[(k : ℕ)]'k.2) [] from rfl]
      rw [(hsingle _ (mem_union_right _ hv)).2.2]; simp
  -- the edges
  have hedge : ∀ s, ∀ e ∈ (fcSys M E A₀ B₀ g s).edges,
      (s ∈ E ∧ ∃ c, e = s((M s c).1, (M s c).2)) ∨
        ∃ w ∈ V₀, ∃ c, FCUsed B₀ Q w s c ∧ e = s(w, g w s c) := by
    intro s e he
    obtain ⟨q, hq, he⟩ := ExcSys.mem_edges.mp he
    obtain ⟨p, hp, rfl⟩ := (F s).mem_extend_paths V₀ (fun v c => g v s c) (hne s) hq
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, rfl⟩ | ⟨v, hv, hvQ, rfl⟩ |
        ⟨v, hv, hvQ, rfl⟩
    · have he' : e ∈ pathEdges (extList V₀ (fun v c => g v s c) [(M s c).1, (M s c).2]) := he
      rcases mem_pathEdges_extList (fun h => absurd h (List.cons_ne_nil _ _)) he' with
        h | ⟨h0, rfl⟩ | ⟨h0, rfl⟩
      · simp only [pathEdges, List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inl ⟨hsE, c, h⟩
      · exact Or.inr ⟨_, h0, false, huA s hsE c, Sym2.eq_swap⟩
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at h0 ⊢
        exact Or.inr ⟨_, h0, true, huB s hsE c h0, rfl⟩
    · have he' : e ∈ pathEdges (extList V₀ (fun v c => g v s c) [v]) := he
      rcases mem_pathEdges_extList (fun _ => mem_union_left _ hv) he' with
        h | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [pathEdges] at h
      · exact Or.inr ⟨v, mem_union_left _ hv, false, huoff _ s _ hvQ, Sym2.eq_swap⟩
      · exact Or.inr ⟨v, mem_union_left _ hv, true, huoff _ s _ hvQ, rfl⟩
    · have he' : e ∈ pathEdges (extList V₀ (fun v c => g v s c) [v]) := he
      rcases mem_pathEdges_extList (fun _ => mem_union_right _ hv) he' with
        h | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp [pathEdges] at h
      · exact Or.inr ⟨v, mem_union_right _ hv, false, huoff _ s _ hvQ, Sym2.eq_swap⟩
      · exact Or.inr ⟨v, mem_union_right _ hv, true, huoff _ s _ hvQ, rfl⟩
  -- edges along a candidate path
  have hext : ∀ s, ∀ p ∈ (F s).paths, ∀ e ∈ pathEdges (extList V₀ (fun v c => g v s c) p),
      e ∈ (fcSys M E A₀ B₀ g s).edges := by
    intro s p hp e he
    refine ExcSys.mem_edges.mpr ⟨_, (F s).extend_mem_paths V₀ (fun v c => g v s c) (hne s) hp, ?_⟩
    rwa [extPath_head_tail_toList]
  refine ⟨fun s hsE => ⟨⟨hexc s, by simp [fcSys, ExcCand.extend, fcCand, hsE], ?_⟩, ?_⟩,
    fun s hsE => ⟨hexc s, by simp [fcSys, ExcCand.extend, fcCand, hsE], ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ?_⟩
  · show ((2 * (fcSys M E A₀ B₀ g s).ℓ : ℕ) : ℝ) ≤ √ε₀ * Fintype.card V
    simp only [fcSys, ExcCand.extend, fcCand, hsE, ↓reduceIte]
    simpa using hsq
  · simp [fcSys, ExcCand.extend, fcCand, hsE]
  · intro k v hv
    obtain ⟨hvA, hvQ⟩ := hLA s _ (List.getElem_mem k.2)
    have : (fcSys M E A₀ B₀ g s).aa k =
        extPath V₀ (fun v c => g v s c) ((fcLA M E A₀ s)[(k : ℕ)]'k.2) [] := rfl
    rw [this] at hv
    simp only [extPath, List.mem_singleton] at hv
    exact hv ▸ hvA
  · intro k v hv
    obtain ⟨hvB, hvQ⟩ := hLB s _ (List.getElem_mem k.2)
    have : (fcSys M E A₀ B₀ g s).bb k =
        extPath V₀ (fun v c => g v s c) ((fcLB M E B₀ s)[(k : ℕ)]'k.2) [] := rfl
    rw [this] at hv
    simp only [extPath, List.mem_singleton] at hv
    exact hv ▸ hvB
  -- the paths follow edges of `Gs`
  · intro s q hq
    obtain ⟨p, hp, rfl⟩ := (F s).mem_extend_paths V₀ (fun v c => g v s c) (hne s) hq
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne s p hp)
    show (extList V₀ (fun v c => g v s c) (u :: m)).IsChain Gs.Adj
    obtain ⟨hU1, hU2⟩ := hU s _ hp u m rfl
    refine fc_isChain_extList' (hs s _ hp u m rfl) ?_ (fun hu => (hg.adj u hu s false (hU1 hu)).symm)
      (fun hz => hg.adj _ hz s true (hU2 hz))
    rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, h⟩ | ⟨v, -, -, h⟩ | ⟨v, -, -, h⟩
    · rw [h, List.isChain_pair]; exact (hM.mem s hsE c).2.2
    · rw [h]; exact List.isChain_singleton _
    · rw [h]; exact List.isChain_singleton _
  -- edge-disjointness
  · intro s t e hes het
    rcases hedge s e hes with ⟨hsE, c, rfl⟩ | ⟨w, hw, c, hu, rfl⟩ <;>
      rcases hedge t _ het with ⟨htE, c', h⟩ | ⟨w', hw', c', hu', h⟩
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact (hM.inj s hsE t htE c c' (Prod.ext h1 h2)).1
      · exact absurd (h1 ▸ hyB t htE c') (disjoint_left.mp hST (hxA s hsE c))
    · -- a matching edge is not a pick edge
      exfalso
      have hgs := hg.side w' hw' t c' hu'
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hwA : w' ∈ A₀
        · simp only [hwA, ↓reduceIte] at hgs
          exact disjoint_left.mp hST (mem_union_right _ hgs) (h2 ▸ hyB s hsE c)
        · simp only [hwA, ↓reduceIte] at hgs
          have hwB : w' ∈ B₀ := (mem_union.mp hw').resolve_left hwA
          exact disjoint_left.mp hST (h1 ▸ hxA s hsE c) (mem_union_left _ hwB)
      · by_cases hwA : w' ∈ A₀
        · exact disjoint_left.mp hST (mem_union_left _ hwA) (h2 ▸ hyB s hsE c)
        · simp only [hwA, ↓reduceIte] at hgs
          exact disjoint_left.mp hST (h1 ▸ hxA s hsE c) (mem_union_right _ hgs)
    · exfalso
      have hgs := hg.side w hw s c hu
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hwA : w ∈ A₀
        · simp only [hwA, ↓reduceIte] at hgs
          exact disjoint_left.mp hST (mem_union_right _ hgs) (h2 ▸ hyB t htE c')
        · simp only [hwA, ↓reduceIte] at hgs
          have hwB : w ∈ B₀ := (mem_union.mp hw).resolve_left hwA
          exact disjoint_left.mp hST (h1 ▸ hxA t htE c') (mem_union_left _ hwB)
      · by_cases hwA : w ∈ A₀
        · have : w ∈ B₀ ∪ B := by rw [h1]; exact hyB t htE c'
          exact disjoint_left.mp hST (mem_union_left _ hwA) this
        · simp only [hwA, ↓reduceIte] at hgs
          have : g w s c ∈ A₀ ∪ A := by rw [h2]; exact hxA t htE c'
          exact disjoint_left.mp hST this (mem_union_right _ hgs)
    · rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, -⟩
      · exact (hg.inj_used w hw s c t c' hu hu' h2).1
      · exact absurd (h1 ▸ hw) (hgV₀ w' hw' t c' hu')
  -- the matching edges are edges of the systems
  · intro s hsE c
    refine hext s _ (fcCand_mem_paths_M M E A₀ B₀ s hsE c) _ (fc_mem_pathEdges_of_infix ?_)
    exact infix_extList (fun h => absurd h (List.cons_ne_nil _ _))
  -- the pick edges are edges of the systems
  · intro v hv s c hu
    by_cases hvQ : v ∈ Q s
    · obtain ⟨hsE, c', h | h⟩ := hQE s v hvQ
      · -- `v` is the first vertex of a matching edge, so `v ∈ A₀` and `c = false`
        have hc : c = false := by
          rcases hu with hu | hu
          · exact absurd hvQ hu
          · rw [hu, h, decide_eq_false (hxB₀ s hsE c')]
        subst hc; subst h
        refine hext s _ (fcCand_mem_paths_M M E A₀ B₀ s hsE c') _ ?_
        have := fc_mem_pathEdges_of_infix (l := extList V₀ (fun v c => g v s c)
          [(M s c').1, (M s c').2]) (x := g (M s c').1 s false) (y := (M s c').1) (by
          simp only [extList]
          rw [extPath_toList (fun h => absurd h (List.cons_ne_nil _ _))]
          simp only [endPre, hv, ↓reduceIte]
          exact infix_pre _ _ _ _)
        rwa [Sym2.eq_swap] at this
      · have hvB : v ∈ B₀ := (mem_union.mp hv).resolve_left (h ▸ hyA₀ s hsE c')
        have hc : c = true := by
          rcases hu with hu | hu
          · exact absurd hvQ hu
          · rw [hu]; simp [hvB]
        subst hc; subst h
        refine hext s _ (fcCand_mem_paths_M M E A₀ B₀ s hsE c') _ ?_
        refine fc_mem_pathEdges_of_infix ?_
        simp only [extList]
        rw [extPath_toList (fun h => absurd h (List.cons_ne_nil _ _))]
        simp only [endPost, List.getLast_cons_cons, List.getLast_singleton, hv, ↓reduceIte]
        exact infix_post _ _ _ _ (List.cons_ne_nil _ _) (by simp)
    · have hpath : [v] ∈ (F s).paths := by
        rcases mem_union.mp hv with h | h
        · exact fcCand_mem_paths_A M E A₀ B₀ s h hvQ
        · exact fcCand_mem_paths_B M E A₀ B₀ s h hvQ
      refine hext s _ hpath _ ?_
      have htl : extList V₀ (fun v c => g v s c) [v] = [g v s false, v, g v s true] := by
        simp only [extList]
        rw [extPath_toList (fun _ => hv)]
        simp [endPre, endPost, hv]
      rw [htl]
      cases c
      · rw [Sym2.eq_swap]; simp [pathEdges]
      · simp [pathEdges]
  -- the vertices
  · intro s x hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := (F s).mem_extend_paths V₀ (fun v c => g v s c) (hne s) hq
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne s p hp)
    have hx' : x ∈ extList V₀ (fun v c => g v s c) (u :: m) := hxl
    obtain ⟨hU1, hU2⟩ := hU s _ hp u m rfl
    rcases fc_mem_extList' (hs s _ hp u m rfl) hx' with h | ⟨hu, h⟩ | ⟨hz, h⟩
    · rcases mem_fcCand_paths M E A₀ B₀ s hp with ⟨hsE, c, hpc⟩ | ⟨v, hv, -, hpv⟩ |
          ⟨v, hv, -, hpv⟩
      · rw [hpc] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact Or.inr (Or.inl (hQmem s hsE c).1)
        · exact Or.inr (Or.inl (hQmem s hsE c).2)
      · rw [hpv, List.mem_singleton] at h; exact Or.inl (h ▸ mem_union_left _ hv)
      · rw [hpv, List.mem_singleton] at h; exact Or.inl (h ▸ mem_union_right _ hv)
    · exact Or.inr (Or.inr ⟨u, hu, false, hU1 hu, h⟩)
    · exact Or.inr (Or.inr ⟨_, hz, true, hU2 hz, h⟩)

end CKLOT
