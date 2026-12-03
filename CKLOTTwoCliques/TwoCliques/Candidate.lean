/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import CKLOTTwoCliques.TwoCliques.Exceptional
public import Mathlib.Combinatorics.Hall.Basic

/-!
# Exceptional system candidates (CKLOT, §2.3, Lemma 2.3.2)

An exceptional system candidate `F` (ESC) is a path system with `V₀ ⊆ V(F)`, no edge inside `A`
or inside `B` (ESC1), whose vertices outside `V₀` are endpoints of non-trivial paths (ESC2), and
with at most `√ε₀ n / 2` edges between `A' = A ∪ A₀` and `B' = B ∪ B₀` (ESC3). Its paths are
vertex lists (trivial paths at vertices of `V₀` are allowed), enumerated like those of an
exceptional system (`ExcCand`): `2ℓ` paths from `A'` to `B'` paired as (`pa j`, `pb j`), paths
`aa k` inside `A'` and paths `bb k` inside `B'`. So `b(F) = 2ℓ`; `F` is a HESC if `ℓ > 0` and a
MESC if it has no `A'B'`-edges.

* `countP_le_two_mul_add_crossings`: a path of an ESC has at most `2 |V(P) ∩ V₀| + e_P(A', B')`
  vertices in `A`; hence `|V(F) ∩ A| ≤ 2 |V₀| + e_F(A', B')` (the "in particular" of (ESC3)).
* `exists_excSys_of_candidate` (**Lemma 2.3.2**): if every vertex of `A₀` has `√ε₀ n` neighbours in
  `A` and every vertex of `B₀` has `√ε₀ n` neighbours in `B`, then giving every endpoint in `V₀`
  new neighbours (in `A` for `A₀`, in `B` for `B₀`, all distinct and outside `V(F)`) turns `F`
  into an exceptional system `J ⊇ F` whose new edges lie in `G[A₀, A] + G[B₀, B]`; it is a HES if
  `F` is a HESC (`exists_hes_of_candidate`) and a MES if `F` is a MESC.
* `IsKMPartition`: `(K, m, ε₀)`-partitions; `ExcSys.IsLocalized`, `ExcCand.IsLocalized`:
  `(i, i')`-localized exceptional systems and candidates.
-/

@[expose] public section

namespace CKLOT

open List Finset

variable {α : Type*}

/-! ### Crossing edges of a path -/

section Crossings

variable [DecidableEq α]

/-- The number of edges of the path `p` between `S` and `T`. -/
def crossings (S T : Finset α) : List α → ℕ
  | x :: y :: r => (if (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S) then 1 else 0) + crossings S T (y :: r)
  | _ => 0

/-- A path from `S` to `T` inside `S ∪ T` crosses at least once. -/
theorem one_le_crossings {S T : Finset α} (hST : Disjoint S T) :
    ∀ (r : List α) (x : α), x ∈ S → (∀ v ∈ r, v ∈ S ∨ v ∈ T) →
      (∀ z ∈ (x :: r).getLast?, z ∈ T) → 1 ≤ crossings S T (x :: r)
  | [], x, hx, _, hl => by
    exact absurd (hl x (by simp)) (Finset.disjoint_left.mp hST hx)
  | y :: r, x, hx, hr, hl => by
    rw [crossings]
    rcases hr y (by simp) with hy | hy
    · have := one_le_crossings hST r y hy (fun v hv => hr v (by simp [hv]))
        (fun z hz => hl z (by simpa [List.getLast?_cons_cons] using hz))
      omega
    · simp [hx, hy]

/-- A path without crossings that starts in `S` stays in `S`. -/
theorem mem_of_crossings_eq_zero {S T : Finset α} :
    ∀ (r : List α) (x : α), x ∈ S → (∀ v ∈ r, v ∈ S ∨ v ∈ T) → crossings S T (x :: r) = 0 →
      ∀ v ∈ x :: r, v ∈ S
  | [], x, hx, _, _ => by simpa using hx
  | y :: r, x, hx, hr, h0 => by
    rw [crossings] at h0
    have hy : y ∈ S := by
      rcases hr y (by simp) with hy | hy
      · exact hy
      · simp [hx, hy] at h0
    have ih := mem_of_crossings_eq_zero r y hy (fun v hv => hr v (by simp [hv])) (by omega)
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hx
    · exact ih v hv

/-- A path of an exceptional system candidate has at most `2 |V(P) ∩ V₀| + e_P(S, T)` vertices
in `A`. -/
theorem countP_le_two_mul_add_crossings {A V₀ S T : Finset α} (hAV : Disjoint A V₀)
    (p : List α) (hne : p ≠ []) (hint : ∀ v ∈ p.tail.dropLast, v ∈ V₀)
    (hsing : ∀ v, p = [v] → v ∈ V₀) (hin : p.IsChain fun u v => ¬ (u ∈ A ∧ v ∈ A))
    (hcross : ∀ u ∈ p, ∀ v ∈ p, u ∈ A → v ∉ A → v ∉ V₀ → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    p.countP (· ∈ A) ≤ 2 * p.countP (· ∈ V₀) + crossings S T p := by
  have hnA : ∀ v ∈ V₀, v ∉ A := fun v hv hA => Finset.disjoint_left.mp hAV hA hv
  match p, hne, hint, hsing, hin, hcross with
  | [v], _, _, hsing, _, _ =>
    have hv := hsing v rfl
    simp [hnA v hv]
  | [u, v], _, _, _, hin, hcross =>
    have huv : ¬ (u ∈ A ∧ v ∈ A) := List.isChain_pair.mp hin
    have hsymm : ∀ x y, ((x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)) →
        ((y ∈ S ∧ x ∈ T) ∨ (y ∈ T ∧ x ∈ S)) := by
      intro x y h; rcases h with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    simp only [crossings, List.countP_cons, List.countP_nil, decide_eq_true_eq]
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact absurd ⟨hu, hv⟩ huv
    · by_cases hv0 : v ∈ V₀
      · (simp [hu, hv, hv0]; split_ifs <;> omega)
      · have := hcross u (by simp) v (by simp) hu hv hv0
        simp [hu, hv, this]
    · by_cases hu0 : u ∈ V₀
      · (simp [hu, hv, hu0]; split_ifs <;> omega)
      · have := hsymm _ _ (hcross v (by simp) u (by simp) hv hu hu0)
        simp [hu, hv, this]
    · simp [hu, hv]
  | u :: w :: x :: r, _, hint, _, _, _ =>
    have hw : w ∈ V₀ := hint w (by simp)
    have hdl : ∀ y ∈ (w :: x :: r).dropLast, y ∉ A := fun y hy =>
      hnA y (hint y (by simpa using hy))
    have hA : (w :: x :: r).countP (· ∈ A) ≤ 1 := by
      have hsplit := List.dropLast_append_getLast (List.cons_ne_nil w (x :: r))
      rw [← hsplit, List.countP_append, List.countP_eq_zero.mpr (by simpa using hdl)]
      simp only [List.countP_singleton]
      split <;> omega
    have hV : 1 ≤ (w :: x :: r).countP (· ∈ V₀) := by
      rw [List.countP_cons]; simp [hw]
    rw [List.countP_cons, List.countP_cons (l := w :: x :: r)]
    split <;> split <;> omega

/-- Summing a pointwise inequality over a list of paths. -/
theorem sum_map_le_two_mul_add {β : Type*} (L : List β) (a b c : β → ℕ)
    (h : ∀ p ∈ L, a p ≤ 2 * b p + c p) :
    (L.map a).sum ≤ 2 * (L.map b).sum + (L.map c).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    omega

end Crossings

/-! ### Exceptional system candidates -/

/-- The paths of an exceptional system candidate, as vertex lists (see the module docstring). -/
structure ExcCand (α : Type*) where
  ℓ : ℕ
  pa : Fin ℓ → List α
  pb : Fin ℓ → List α
  na : ℕ
  aa : Fin na → List α
  nb : ℕ
  bb : Fin nb → List α

namespace ExcCand

variable (F : ExcCand α)

/-- All paths. -/
def paths : List (List α) := ofFn F.pa ++ ofFn F.pb ++ ofFn F.aa ++ ofFn F.bb

/-- The vertices of `F`. -/
def verts : List α := F.paths.flatten

/-- `e_F(S, T)`. -/
def eCross [DecidableEq α] (S T : Finset α) : ℕ := (F.paths.map (crossings S T)).sum

theorem mem_paths_pa (j : Fin F.ℓ) : F.pa j ∈ F.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))

theorem mem_paths_pb (j : Fin F.ℓ) : F.pb j ∈ F.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem mem_paths_aa (k : Fin F.na) : F.aa k ∈ F.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inl (Or.inr ⟨k, rfl⟩)

theorem mem_paths_bb (k : Fin F.nb) : F.bb k ∈ F.paths := by
  simp only [paths, List.mem_append, List.mem_ofFn]; exact Or.inr ⟨k, rfl⟩

end ExcCand

/-- `F` is an exceptional system candidate with parameter `ε₀` ((ESC1)–(ESC4) of the memoir, with
the paths enumerated as in `ExcCand`). -/
structure IsESC [DecidableEq α] (A A₀ B B₀ : Finset α) (ε₀ : ℝ) (n : ℕ) (F : ExcCand α) :
    Prop where
  nodup : F.verts.Nodup
  ne_nil : ∀ p ∈ F.paths, p ≠ []
  sub : ∀ p ∈ F.paths, ∀ v ∈ p, v ∈ A ∪ A₀ ∪ (B ∪ B₀)
  cover : ∀ v ∈ A₀ ∪ B₀, v ∈ F.verts
  inner_mem : ∀ p ∈ F.paths, ∀ v ∈ p.tail.dropLast, v ∈ A₀ ∪ B₀
  single : ∀ p ∈ F.paths, ∀ v, p = [v] → v ∈ A₀ ∪ B₀
  no_inside : ∀ p ∈ F.paths, p.IsChain fun u v => ¬ (u ∈ A ∧ v ∈ A) ∧ ¬ (u ∈ B ∧ v ∈ B)
  pa_head : ∀ j, ∀ v ∈ (F.pa j).head?, v ∈ A ∪ A₀
  pa_last : ∀ j, ∀ v ∈ (F.pa j).getLast?, v ∈ B ∪ B₀
  pb_head : ∀ j, ∀ v ∈ (F.pb j).head?, v ∈ A ∪ A₀
  pb_last : ∀ j, ∀ v ∈ (F.pb j).getLast?, v ∈ B ∪ B₀
  aa_head : ∀ k, ∀ v ∈ (F.aa k).head?, v ∈ A ∪ A₀
  aa_last : ∀ k, ∀ v ∈ (F.aa k).getLast?, v ∈ A ∪ A₀
  bb_head : ∀ k, ∀ v ∈ (F.bb k).head?, v ∈ B ∪ B₀
  bb_last : ∀ k, ∀ v ∈ (F.bb k).getLast?, v ∈ B ∪ B₀
  cross : (F.eCross (A ∪ A₀) (B ∪ B₀) : ℝ) ≤ √ε₀ * n / 2

/-! ### Extending the endpoints in `V₀` -/

section Extension

variable [DecidableEq α] (V₀ : Finset α) (g : α → Bool → α)

/-- The extension of the path `u :: m`: an endpoint `w ∈ V₀` gets the new neighbour `g w false`
(at the start) or `g w true` (at the end). -/
def extPath (u : α) : List α → JPath α
  | [] => ⟨g u false, [u], g u true⟩
  | w :: m₁ =>
    ⟨if u ∈ V₀ then g u false else u,
      (if u ∈ V₀ then [u] else []) ++ (w :: m₁).dropLast ++
        (if (w :: m₁).getLast (List.cons_ne_nil _ _) ∈ V₀ then
          [(w :: m₁).getLast (List.cons_ne_nil _ _)] else []),
      if (w :: m₁).getLast (List.cons_ne_nil _ _) ∈ V₀ then
        g ((w :: m₁).getLast (List.cons_ne_nil _ _)) true
      else (w :: m₁).getLast (List.cons_ne_nil _ _)⟩

/-- The new vertex before the path. -/
def endPre (u : α) : List α := if u ∈ V₀ then [g u false] else []

/-- The new vertex after the path. -/
def endPost (z : α) : List α := if z ∈ V₀ then [g z true] else []

variable {V₀ g}

theorem extPath_toList {u : α} {m : List α} (hs : m = [] → u ∈ V₀) :
    (extPath V₀ g u m).toList =
      endPre V₀ g u ++ (u :: m) ++ endPost V₀ g ((u :: m).getLast (List.cons_ne_nil _ _)) := by
  cases m with
  | nil =>
    have hu := hs rfl
    simp [extPath, JPath.toList, endPre, endPost, hu]
  | cons w m₁ =>
    have hz : (u :: w :: m₁).getLast (List.cons_ne_nil _ _) =
        (w :: m₁).getLast (List.cons_ne_nil _ _) := List.getLast_cons _
    rw [hz]
    set z := (w :: m₁).getLast (List.cons_ne_nil _ _) with hzdef
    set dl := (w :: m₁).dropLast with hdl
    have hd : w :: m₁ = dl ++ [z] := (List.dropLast_append_getLast _).symm
    simp only [extPath, JPath.toList, endPre, endPost]
    rw [← hzdef, ← hdl]
    conv_rhs => rw [hd]
    by_cases hu : u ∈ V₀ <;> by_cases hzV : z ∈ V₀ <;> simp [hu, hzV]

theorem extPath_inner_sub {u : α} {m : List α} (hs : m = [] → u ∈ V₀)
    (hint : ∀ v ∈ m.dropLast, v ∈ V₀) :
    ∀ v ∈ (extPath V₀ g u m).inner, v ∈ V₀ ∧ v ∈ u :: m := by
  cases m with
  | nil =>
    intro v hv
    simp only [extPath, List.mem_singleton] at hv
    subst hv
    exact ⟨hs rfl, by simp⟩
  | cons w m₁ =>
    intro v hv
    simp only [extPath, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · split at hv
      · simp only [List.mem_singleton] at hv; subst hv; exact ⟨‹_›, by simp⟩
      · simp at hv
    · exact ⟨hint v hv, List.mem_cons_of_mem _ (List.dropLast_subset _ hv)⟩
    · split at hv
      · simp only [List.mem_singleton] at hv; subst hv
        exact ⟨‹_›, List.mem_cons_of_mem _ (List.getLast_mem _)⟩
      · simp at hv

theorem mem_extPath_inner {u : α} {m : List α} (hs : m = [] → u ∈ V₀) {v : α}
    (hv : v ∈ u :: m) (hv0 : v ∈ V₀) : v ∈ (extPath V₀ g u m).inner := by
  cases m with
  | nil =>
    simp only [List.mem_singleton] at hv
    subst hv
    simp [extPath]
  | cons w m₁ =>
    simp only [extPath, List.mem_append]
    rcases List.mem_cons.mp hv with rfl | hv
    · left; left; simp [hv0]
    · have hd := List.dropLast_append_getLast (List.cons_ne_nil w m₁)
      rw [← hd, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · left; right; exact hv
      · right; subst hv; simp [hv0]

theorem extPath_src {u : α} {m : List α} (hs : m = [] → u ∈ V₀) :
    (extPath V₀ g u m).src = if u ∈ V₀ then g u false else u := by
  cases m with
  | nil => simp [extPath, hs rfl]
  | cons w m₁ => rfl

theorem extPath_tgt {u : α} {m : List α} (hs : m = [] → u ∈ V₀) :
    (extPath V₀ g u m).tgt = if (u :: m).getLast (List.cons_ne_nil _ _) ∈ V₀ then
      g ((u :: m).getLast (List.cons_ne_nil _ _)) true
    else (u :: m).getLast (List.cons_ne_nil _ _) := by
  cases m with
  | nil => simp [extPath, hs rfl]
  | cons w m₁ => simp [extPath]

theorem extPath_inner_ne_nil {u : α} {m : List α} (h : ∀ w, m = [w] → u ∈ V₀ ∨ w ∈ V₀) :
    (extPath V₀ g u m).inner ≠ [] := by
  match m, h with
  | [], _ => simp [extPath]
  | [w], h =>
    rcases h w rfl with hu | hw
    · simp [extPath, hu]
    · simp [extPath, hw]
  | w :: x :: r, _ => simp [extPath]

/-- The extended path as a vertex list (empty for the empty list). -/
def extList (V₀ : Finset α) (g : α → Bool → α) : List α → List α
  | [] => []
  | u :: m => (extPath V₀ g u m).toList

theorem extPath_head_tail_toList (p : List α) (h : p ≠ []) :
    (extPath V₀ g (p.head h) p.tail).toList = extList V₀ g p := by
  cases p with
  | nil => exact absurd rfl h
  | cons u m => rfl

theorem mem_extList {u : α} {m : List α} (hs : m = [] → u ∈ V₀) {x : α}
    (hx : x ∈ extList V₀ g (u :: m)) :
    x ∈ u :: m ∨ ∃ w ∈ u :: m, w ∈ V₀ ∧ ∃ b, x = g w b := by
  simp only [extList] at hx
  rw [extPath_toList hs] at hx
  simp only [List.mem_append, endPre, endPost] at hx
  rcases hx with (hx | hx) | hx
  · split_ifs at hx with hu
    · simp only [List.mem_singleton] at hx
      exact Or.inr ⟨u, by simp, hu, false, hx⟩
    · simp at hx
  · exact Or.inl hx
  · split_ifs at hx with hz
    · simp only [List.mem_singleton] at hx
      exact Or.inr ⟨_, List.getLast_mem _, hz, true, hx⟩
    · simp at hx

theorem nodup_extList {u : α} {m : List α} (hs : m = [] → u ∈ V₀) (hnd : (u :: m).Nodup)
    (hout : ∀ w ∈ V₀, ∀ b, g w b ∉ u :: m)
    (hinj : ∀ w ∈ V₀, ∀ w' ∈ V₀, g w false ≠ g w' true) :
    (extList V₀ g (u :: m)).Nodup := by
  simp only [extList]
  rw [extPath_toList hs]
  have hpre : (endPre V₀ g u).Nodup := by unfold endPre; split_ifs <;> simp
  have hpost : (endPost V₀ g ((u :: m).getLast (List.cons_ne_nil _ _))).Nodup := by
    unfold endPost; split_ifs <;> simp
  refine List.Nodup.append (List.Nodup.append hpre hnd ?_) hpost ?_
  · intro x hx1 hx2
    unfold endPre at hx1
    split_ifs at hx1 with hu
    · simp only [List.mem_singleton] at hx1
      subst hx1
      exact hout u hu false hx2
    · simp at hx1
  · intro x hx1 hx2
    unfold endPost at hx2
    split_ifs at hx2 with hz
    · simp only [List.mem_singleton] at hx2
      subst hx2
      rcases List.mem_append.mp hx1 with hx1 | hx1
      · unfold endPre at hx1
        split_ifs at hx1 with hu
        · simp only [List.mem_singleton] at hx1
          exact hinj u hu _ hz hx1.symm
        · simp at hx1
      · exact hout _ hz true hx1
    · simp at hx2

theorem isChain_extList {R : α → α → Prop} {u : α} {m : List α} (hs : m = [] → u ∈ V₀)
    (hc : (u :: m).IsChain R) (hR : ∀ w ∈ V₀, ∀ b, R (g w b) w ∧ R w (g w b)) :
    (extList V₀ g (u :: m)).IsChain R := by
  simp only [extList]
  rw [extPath_toList hs, List.isChain_append, List.isChain_append]
  refine ⟨⟨?_, hc, ?_⟩, ?_, ?_⟩
  · unfold endPre; split_ifs <;> simp
  · intro x hx y hy
    unfold endPre at hx
    split_ifs at hx with hu
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact (hR u hu false).1
    · simp at hx
  · unfold endPost; split_ifs <;> simp
  · intro x hx y hy
    unfold endPost at hy
    split_ifs at hy with hz
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rw [getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      subst hx
      exact (hR _ hz true).2
    · simp at hy

theorem infix_extList {u : α} {m : List α} (hs : m = [] → u ∈ V₀) :
    (u :: m) <:+: extList V₀ g (u :: m) := by
  simp only [extList]
  rw [extPath_toList hs]
  exact ⟨_, _, rfl⟩

end Extension

/-! ### Choosing the new neighbours (Hall's theorem) -/

/-- Every vertex `w ∈ V₀` gets two new neighbours `g w false`, `g w true` (in `A` if `w ∈ A₀`, in
`B` if `w ∈ B₀`), outside `U` and all distinct, provided that vertices of `A₀` (of `B₀`) have at
least `|U ∩ A| + 2 |V₀|` neighbours in `A` (at least `|U ∩ B| + 2 |V₀|` in `B`). -/
theorem exists_endpoint_choice [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {A A₀ B B₀ : Finset α} (hA₀B₀ : Disjoint A₀ B₀) (U : Finset α)
    (hA : ∀ w ∈ A₀, (U.filter (· ∈ A)).card + 2 * (A₀ ∪ B₀).card ≤
      OverfullWork.PrunedCore.neighboursIn G A w)
    (hB : ∀ w ∈ B₀, (U.filter (· ∈ B)).card + 2 * (A₀ ∪ B₀).card ≤
      OverfullWork.PrunedCore.neighboursIn G B w) :
    ∃ g : α → Bool → α,
      (∀ w ∈ A₀ ∪ B₀, ∀ w' ∈ A₀ ∪ B₀, ∀ b b', g w b = g w' b' → w = w' ∧ b = b') ∧
      (∀ w ∈ A₀ ∪ B₀, ∀ b, G.Adj w (g w b) ∧ g w b ∉ U) ∧
      (∀ w ∈ A₀, ∀ b, g w b ∈ A) ∧ (∀ w ∈ B₀, ∀ b, g w b ∈ B) := by
  classical
  set V₀ := A₀ ∪ B₀ with hV₀
  let t : {w // w ∈ V₀} × Bool → Finset α := fun i =>
    if i.1.1 ∈ A₀ then ((G.neighborFinset i.1.1).filter (· ∈ A)) \ (U.filter (· ∈ A))
    else ((G.neighborFinset i.1.1).filter (· ∈ B)) \ (U.filter (· ∈ B))
  have hcard : Fintype.card ({w // w ∈ V₀} × Bool) = 2 * V₀.card := by
    simp [Fintype.card_prod, mul_comm]
  have ht : ∀ i, 2 * V₀.card ≤ (t i).card := by
    rintro ⟨⟨w, hw⟩, b⟩
    simp only [t]
    split_ifs with h
    · have h1 := hA w h
      have h2 := Finset.le_card_sdiff (U.filter (· ∈ A)) ((G.neighborFinset w).filter (· ∈ A))
      unfold OverfullWork.PrunedCore.neighboursIn at h1
      omega
    · have hwB : w ∈ B₀ := by
        rcases Finset.mem_union.mp hw with hw | hw
        · exact absurd hw h
        · exact hw
      have h1 := hB w hwB
      have h2 := Finset.le_card_sdiff (U.filter (· ∈ B)) ((G.neighborFinset w).filter (· ∈ B))
      unfold OverfullWork.PrunedCore.neighboursIn at h1
      omega
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · calc s.card ≤ Fintype.card ({w // w ∈ V₀} × Bool) := Finset.card_le_univ s
        _ = 2 * V₀.card := hcard
        _ ≤ (t x).card := ht x
        _ ≤ (s.biUnion t).card := Finset.card_le_card (Finset.subset_biUnion_of_mem t hx))
  have hmem : ∀ w (hw : w ∈ V₀) b, G.Adj w (f (⟨w, hw⟩, b)) ∧ f (⟨w, hw⟩, b) ∉ U ∧
      (w ∈ A₀ → f (⟨w, hw⟩, b) ∈ A) ∧ (w ∈ B₀ → f (⟨w, hw⟩, b) ∈ B) := by
    intro w hw b
    have h := hft (⟨w, hw⟩, b)
    simp only [t] at h
    split_ifs at h with hA₀
    · simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h
      refine ⟨h.1.1, fun hU => h.2 ⟨hU, h.1.2⟩, fun _ => h.1.2, fun hB₀ => ?_⟩
      exact absurd hB₀ (Finset.disjoint_left.mp hA₀B₀ hA₀)
    · simp only [Finset.mem_sdiff, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at h
      exact ⟨h.1.1, fun hU => h.2 ⟨hU, h.1.2⟩, fun h' => absurd h' hA₀, fun _ => h.1.2⟩
  refine ⟨fun w b => if hw : w ∈ V₀ then f (⟨w, hw⟩, b) else w, ?_, ?_, ?_, ?_⟩
  · intro w hw w' hw' b b' h
    simp only [hw, hw', ↓reduceDIte] at h
    have := hf h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
    exact this
  · intro w hw b
    simp only [hw, ↓reduceDIte]
    exact ⟨(hmem w hw b).1, (hmem w hw b).2.1⟩
  · intro w hw b
    have hw' : w ∈ V₀ := Finset.mem_union_left _ hw
    simp only [hw', ↓reduceDIte]
    exact (hmem w hw' b).2.2.1 hw
  · intro w hw b
    have hw' : w ∈ V₀ := Finset.mem_union_right _ hw
    simp only [hw', ↓reduceDIte]
    exact (hmem w hw' b).2.2.2 hw

/-! ### Counting the vertices of a candidate in `A` -/

/-- `|V(F) ∩ X| ≤ 2 |V₀| + e_F(S, T)` for a family of paths as in an exceptional system
candidate (applied with `X = A` and `X = B`). -/
theorem card_filter_flatten_le [DecidableEq α] (L : List (List α)) (hnd : L.flatten.Nodup)
    {X V₀ S T : Finset α} (hXV : Disjoint X V₀)
    (h : ∀ p ∈ L, p ≠ [] ∧ (∀ v ∈ p.tail.dropLast, v ∈ V₀) ∧ (∀ v, p = [v] → v ∈ V₀) ∧
      p.IsChain (fun u v => ¬ (u ∈ X ∧ v ∈ X)) ∧
      ∀ u ∈ p, ∀ v ∈ p, u ∈ X → v ∉ X → v ∉ V₀ → (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    (L.flatten.toFinset.filter (· ∈ X)).card ≤ 2 * V₀.card + (L.map (crossings S T)).sum := by
  have e1 : (L.flatten.toFinset.filter (· ∈ X)).card = L.flatten.countP (· ∈ X) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  have e2 : L.flatten.countP (· ∈ V₀) ≤ V₀.card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    apply Finset.card_le_card
    intro v hv
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hv
    exact hv.2
  rw [e1, List.countP_flatten]
  have := sum_map_le_two_mul_add L (List.countP fun x => decide (x ∈ X))
    (List.countP fun x => decide (x ∈ V₀))
    (crossings S T) fun p hp =>
      countP_le_two_mul_add_crossings hXV p (h p hp).1 (h p hp).2.1 (h p hp).2.2.1
        (h p hp).2.2.2.1 (h p hp).2.2.2.2
  rw [List.countP_flatten] at e2
  omega

/-! ### Lemma 2.3.2 -/

theorem crossings_comm [DecidableEq α] (S T : Finset α) :
    ∀ p : List α, crossings S T p = crossings T S p
  | x :: y :: r => by
    have h : ((x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S)) ↔ ((x ∈ T ∧ y ∈ S) ∨ (x ∈ S ∧ y ∈ T)) :=
      or_comm
    simp only [crossings, h, crossings_comm S T (y :: r)]
  | [] => rfl
  | [_] => rfl

/-- Edges of `G[A₀, A] + G[B₀, B]`. -/
def NewEdge (G : SimpleGraph α) (A A₀ B B₀ : Finset α) (u v : α) : Prop :=
  G.Adj u v ∧ ((u ∈ A₀ ∧ v ∈ A) ∨ (u ∈ A ∧ v ∈ A₀) ∨ (u ∈ B₀ ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ B₀))

namespace ExcCand

variable [DecidableEq α] (F : ExcCand α) (V₀ : Finset α) (g : α → Bool → α)
  (hne : ∀ p ∈ F.paths, p ≠ [])

/-- The exceptional system obtained from `F` by extending every path (`extPath`). -/
def extend : ExcSys α :=
  ⟨F.ℓ, fun j => extPath V₀ g ((F.pa j).head (hne _ (F.mem_paths_pa j))) (F.pa j).tail,
    fun j => extPath V₀ g ((F.pb j).head (hne _ (F.mem_paths_pb j))) (F.pb j).tail,
    F.na, fun k => extPath V₀ g ((F.aa k).head (hne _ (F.mem_paths_aa k))) (F.aa k).tail,
    F.nb, fun k => extPath V₀ g ((F.bb k).head (hne _ (F.mem_paths_bb k))) (F.bb k).tail⟩

theorem extend_paths_map :
    (F.extend V₀ g hne).paths.map JPath.toList = F.paths.map (extList V₀ g) := by
  simp only [ExcSys.paths, ExcCand.paths, extend, List.map_append, List.map_ofFn,
    Function.comp_def, extPath_head_tail_toList]

theorem mem_extend_paths {q : JPath α} (hq : q ∈ (F.extend V₀ g hne).paths) :
    ∃ p, ∃ hp : p ∈ F.paths, q = extPath V₀ g (p.head (hne p hp)) p.tail := by
  simp only [ExcSys.paths, extend, List.mem_append, List.mem_ofFn] at hq
  rcases hq with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact ⟨_, F.mem_paths_pa j, rfl⟩
  · exact ⟨_, F.mem_paths_pb j, rfl⟩
  · exact ⟨_, F.mem_paths_aa k, rfl⟩
  · exact ⟨_, F.mem_paths_bb k, rfl⟩

theorem extend_mem_paths {p : List α} (hp : p ∈ F.paths) :
    extPath V₀ g (p.head (hne p hp)) p.tail ∈ (F.extend V₀ g hne).paths := by
  have hp' := hp
  simp only [ExcCand.paths, List.mem_append, List.mem_ofFn] at hp'
  rcases hp' with ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact (F.extend V₀ g hne).mem_paths_pa j
  · exact (F.extend V₀ g hne).mem_paths_pb j
  · exact (F.extend V₀ g hne).mem_paths_aa k
  · exact (F.extend V₀ g hne).mem_paths_bb k

variable {F V₀ g hne}

/-- The extension has no repeated vertices if `F` has none and the new endpoints are distinct and
outside `F`. -/
theorem extend_verts_nodup (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    (hnd : F.verts.Nodup) (hgout : ∀ w ∈ V₀, ∀ b, ∀ p ∈ F.paths, g w b ∉ p)
    (hginj : ∀ w ∈ V₀, ∀ w' ∈ V₀, ∀ b b', g w b = g w' b' → w = w' ∧ b = b') :
    (F.extend V₀ g hne).verts.Nodup := by
  have hFnd := hnd
  unfold ExcCand.verts at hFnd
  rw [List.nodup_flatten] at hFnd
  show ((F.extend V₀ g hne).paths.map JPath.toList).flatten.Nodup
  rw [ExcCand.extend_paths_map, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    exact nodup_extList (hs _ hp u m rfl) (hFnd.1 _ hp)
      (fun w hw b => hgout w hw b _ hp)
      (fun w hw w' hw' h => absurd (hginj w hw w' hw' false true h).2 (by decide))
  · rw [List.pairwise_map]
    refine hFnd.2.imp_of_mem fun {p q} hp hq hpq => ?_
    intro x hx1 hx2
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    obtain ⟨u', m', rfl⟩ := List.exists_cons_of_ne_nil (hne q hq)
    rcases mem_extList (hs _ hp u m rfl) hx1 with h1 | ⟨w, hw, hw0, b, rfl⟩ <;>
      rcases mem_extList (hs _ hq u' m' rfl) hx2 with h2 | ⟨w', hw', hw0', b', h2⟩
    · exact hpq h1 h2
    · subst h2
      exact hgout w' hw0' b' _ hp h1
    · exact hgout w hw0 b _ hq h2
    · obtain ⟨rfl, -⟩ := hginj w hw0 w' hw0' b b' h2
      exact hpq hw hw'

/-- Interior vertices of the extension lie in `V₀` and in the original path. -/
theorem extend_inner_sub (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    (hint : ∀ p ∈ F.paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀) {p : List α}
    (hp : p ∈ F.paths) :
    ∀ v ∈ (extPath V₀ g (p.head (hne p hp)) p.tail).inner, v ∈ V₀ ∧ v ∈ p := by
  intro v hv
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
  exact extPath_inner_sub (hs _ hp u m rfl) (hint _ hp u m rfl) v hv

theorem extend_inner_mem (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    (hint : ∀ p ∈ F.paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀) :
    ∀ q ∈ (F.extend V₀ g hne).paths, ∀ v ∈ q.inner, v ∈ V₀ := by
  intro q hq v hv
  obtain ⟨p, hp, rfl⟩ := F.mem_extend_paths V₀ g hne hq
  exact (extend_inner_sub hs hint hp v hv).1

/-- Every vertex of `V₀` covered by `F` is an interior vertex of the extension. -/
theorem extend_cover (hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀)
    (hcov : ∀ v ∈ V₀, v ∈ F.verts) : ∀ v ∈ V₀, ∃ q ∈ (F.extend V₀ g hne).paths, v ∈ q.inner := by
  intro v hv
  obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp (hcov v hv)
  refine ⟨_, F.extend_mem_paths V₀ g hne hl, ?_⟩
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne l hl)
  exact mem_extPath_inner (hs _ hl u m rfl) hvl hv

end ExcCand

/-- **Lemma 2.3.2.** Let `0 ≤ ε₀ ≤ 1/64`, let `A, A₀, B, B₀` be disjoint with `|A₀ ∪ B₀| ≤ ε₀ n`,
and suppose that every vertex of `A₀` has at least `√ε₀ n` neighbours in `A` and every vertex of
`B₀` at least `√ε₀ n` neighbours in `B`. Let `F` be an exceptional system candidate whose paths
follow `Rf`. Then there is an exceptional cover `J` (with the same `ℓ`, so `b(F)` `AB`-paths, and
`2ℓ ≤ √ε₀ n`) whose paths follow `F` and edges of `G[A₀, A] + G[B₀, B]` and contain the paths of
`F`. If `F` is a matching exceptional system candidate, then `J` is a matching exceptional
system. -/
theorem exists_excSys_of_candidate [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) {A A₀ B B₀ : Finset α}
    (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B)
    (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card α)
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card α ≤ OverfullWork.PrunedCore.neighboursIn G A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card α ≤ OverfullWork.PrunedCore.neighboursIn G B v)
    {F : ExcCand α} (hF : IsESC A A₀ B B₀ ε₀ (Fintype.card α) F)
    {Rf : α → α → Prop} (hRf : ∀ p ∈ F.paths, p.IsChain Rf) :
    ∃ J : ExcSys α, IsExcCover A A₀ B B₀ J ∧ J.ℓ = F.ℓ ∧
      ((2 * J.ℓ : ℕ) : ℝ) ≤ √ε₀ * Fintype.card α ∧
      (∀ q ∈ J.paths, Link (fun u v => Rf u v ∨ NewEdge G A A₀ B B₀ u v) q.src q.inner q.tgt) ∧
      (∀ p ∈ F.paths, ∃ q ∈ J.paths, p <:+: q.toList) ∧
      (F.eCross (A ∪ A₀) (B ∪ B₀) = 0 → IsMES A A₀ B B₀ J) := by
  set V₀ := A₀ ∪ B₀ with hV₀def
  set n := Fintype.card α with hn
  set S := A ∪ A₀ with hSdef
  set T := B ∪ B₀ with hTdef
  have hST : Disjoint S T := by
    simp only [S, T, Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hAB, hA₀B⟩, hAB₀, hA₀B₀⟩
  have hne := hF.ne_nil
  have hs : ∀ p ∈ F.paths, ∀ u m, p = u :: m → m = [] → u ∈ V₀ := by
    intro p hp u m hpum hm
    subst hpum; subst hm
    exact hF.single _ hp u rfl
  have hint : ∀ p ∈ F.paths, ∀ u m, p = u :: m → ∀ v ∈ m.dropLast, v ∈ V₀ := by
    intro p hp u m hpum v hv
    subst hpum
    exact hF.inner_mem _ hp v hv
  have hsub : ∀ p ∈ F.paths, ∀ v ∈ p, v ∈ S ∨ v ∈ T := by
    intro p hp v hv
    have := hF.sub p hp v hv
    simp only [S, T, Finset.mem_union] at this ⊢
    tauto
  -- counting the vertices of `F` in `A` and in `B`
  have hcA : (F.verts.toFinset.filter (· ∈ A)).card ≤ 2 * V₀.card + F.eCross S T := by
    refine card_filter_flatten_le F.paths hF.nodup (Finset.disjoint_union_right.mpr ⟨hAA₀, hAB₀⟩)
      fun p hp => ⟨hne p hp, hF.inner_mem p hp, hF.single p hp,
        (hF.no_inside p hp).imp fun u v h => h.1, ?_⟩
    intro u _ v hv hu hvA hv0
    left
    refine ⟨Finset.mem_union_left _ hu, ?_⟩
    have := hF.sub p hp v hv
    simp only [V₀, T, Finset.mem_union] at this hv0 ⊢
    tauto
  have hcB : (F.verts.toFinset.filter (· ∈ B)).card ≤ 2 * V₀.card + F.eCross S T := by
    refine card_filter_flatten_le F.paths hF.nodup
      (Finset.disjoint_union_right.mpr ⟨hA₀B.symm, hBB₀⟩)
      fun p hp => ⟨hne p hp, hF.inner_mem p hp, hF.single p hp,
        (hF.no_inside p hp).imp fun u v h => h.2, ?_⟩
    intro u _ v hv hu hvB hv0
    right
    refine ⟨Finset.mem_union_left _ hu, ?_⟩
    have := hF.sub p hp v hv
    simp only [V₀, S, Finset.mem_union] at this hv0 ⊢
    tauto
  -- the numbers
  have hsq : √ε₀ ≤ 1 / 8 := by nlinarith [Real.sq_sqrt hε₀, Real.sqrt_nonneg ε₀]
  have key : 4 * ε₀ ≤ √ε₀ / 2 := by
    nlinarith [Real.mul_self_sqrt hε₀, Real.sqrt_nonneg ε₀]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hkey : 4 * ε₀ * n ≤ √ε₀ / 2 * n := mul_le_mul_of_nonneg_right key hn0
  have hcr : (F.eCross S T : ℝ) ≤ √ε₀ * n / 2 := hF.cross
  have hbound : ∀ c : ℕ, c ≤ 2 * V₀.card + F.eCross S T →
      ((c + 2 * V₀.card : ℕ) : ℝ) ≤ √ε₀ * n := by
    intro c hc
    have hc' : (c : ℝ) ≤ 2 * V₀.card + F.eCross S T := by exact_mod_cast hc
    push_cast
    linarith
  obtain ⟨g, hginj, hgadj, hgA, hgB⟩ := exists_endpoint_choice G hA₀B₀ F.verts.toFinset
    (fun w hw => by exact_mod_cast (hbound _ hcA).trans (hdA w hw))
    (fun w hw => by exact_mod_cast (hbound _ hcB).trans (hdB w hw))
  have hgout : ∀ w ∈ V₀, ∀ b, ∀ p ∈ F.paths, g w b ∉ p := fun w hw b p hp hgp =>
    (hgadj w hw b).2 (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨p, hp, hgp⟩))
  -- sides of the new endpoints
  have sideA : ∀ x b, x ∈ S → (if x ∈ V₀ then g x b else x) ∈ A := by
    intro x b hx
    split_ifs with hx0
    · have hxA₀ : x ∈ A₀ := by
        rcases Finset.mem_union.mp hx0 with h | h
        · exact h
        · rcases Finset.mem_union.mp hx with h' | h'
          · exact absurd h (Finset.disjoint_left.mp hAB₀ h')
          · exact absurd h (Finset.disjoint_left.mp hA₀B₀ h')
      exact hgA x hxA₀ b
    · rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact absurd (Finset.mem_union_left _ h) hx0
  have sideB : ∀ x b, x ∈ T → (if x ∈ V₀ then g x b else x) ∈ B := by
    intro x b hx
    split_ifs with hx0
    · have hxB₀ : x ∈ B₀ := by
        rcases Finset.mem_union.mp hx0 with h | h
        · rcases Finset.mem_union.mp hx with h' | h'
          · exact absurd h' (Finset.disjoint_left.mp hA₀B h)
          · exact absurd h' (Finset.disjoint_left.mp hA₀B₀ h)
        · exact h
      exact hgB x hxB₀ b
    · rcases Finset.mem_union.mp hx with h | h
      · exact h
      · exact absurd (Finset.mem_union_right _ h) hx0
  -- per-path facts about the extension
  have hsrc : ∀ (Y Z : Finset α), (∀ x b, x ∈ Z → (if x ∈ V₀ then g x b else x) ∈ Y) →
      ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.head?, v ∈ Z) →
        (extPath V₀ g (p.head (hne p hp)) p.tail).src ∈ Y := by
    intro Y Z side p hp hh
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).src ∈ Y
    rw [extPath_src (hs _ hp u m rfl)]
    exact side u false (hh u rfl)
  have htgt : ∀ (Y Z : Finset α), (∀ x b, x ∈ Z → (if x ∈ V₀ then g x b else x) ∈ Y) →
      ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.getLast?, v ∈ Z) →
        (extPath V₀ g (p.head (hne p hp)) p.tail).tgt ∈ Y := by
    intro Y Z side p hp hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).tgt ∈ Y
    rw [extPath_tgt (hs _ hp u m rfl)]
    exact side _ true (hl _ (List.getLast?_eq_some_getLast (List.cons_ne_nil u m)))
  have hinne : ∀ (Y Z : Finset α), (∀ x ∈ Z, x ∉ Y → x ∈ V₀) →
      (∀ p ∈ F.paths, p.IsChain fun u v => ¬ (u ∈ Y ∧ v ∈ Y)) →
      ∀ p (hp : p ∈ F.paths), (∀ v ∈ p.head?, v ∈ Z) → (∀ v ∈ p.getLast?, v ∈ Z) →
        (extPath V₀ g (p.head (hne p hp)) p.tail).inner ≠ [] := by
    intro Y Z hZ hnoY p hp hh hl
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extPath V₀ g u m).inner ≠ []
    apply extPath_inner_ne_nil
    intro w hmw
    subst hmw
    have hu : u ∈ Z := hh u rfl
    have hw : w ∈ Z := hl w rfl
    have hc := List.isChain_pair.mp (hnoY _ hp)
    by_cases huY : u ∈ Y
    · exact Or.inr (hZ w hw fun hwY => hc ⟨huY, hwY⟩)
    · exact Or.inl (hZ u hu huY)
  have hinsub : ∀ p (hp : p ∈ F.paths),
      ∀ v ∈ (extPath V₀ g (p.head (hne p hp)) p.tail).inner, v ∈ V₀ ∧ v ∈ p :=
    fun p hp => ExcCand.extend_inner_sub hs hint hp
  -- the exceptional cover
  have hcover : IsExcCover A A₀ B B₀ (F.extend V₀ g hne) := by
    refine ⟨?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun k => ?_,
      fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · exact ExcCand.extend_verts_nodup hs hF.nodup hgout hginj
    · exact ExcCand.extend_inner_mem hs hint
    · exact ExcCand.extend_cover hs hF.cover
    · exact hsrc A S sideA _ (F.mem_paths_pa j) (hF.pa_head j)
    · exact htgt B T sideB _ (F.mem_paths_pa j) (hF.pa_last j)
    · exact hsrc A S sideA _ (F.mem_paths_pb j) (hF.pb_head j)
    · exact htgt B T sideB _ (F.mem_paths_pb j) (hF.pb_last j)
    · exact hsrc A S sideA _ (F.mem_paths_aa k) (hF.aa_head k)
    · exact htgt A S sideA _ (F.mem_paths_aa k) (hF.aa_last k)
    · refine hinne A S (fun x hx hxA => ?_) (fun p hp => (hF.no_inside p hp).imp fun u v h => h.1)
        _ (F.mem_paths_aa k) (hF.aa_head k) (hF.aa_last k)
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxA
      · exact Finset.mem_union_left _ h
    · exact hsrc B T sideB _ (F.mem_paths_bb k) (hF.bb_head k)
    · exact htgt B T sideB _ (F.mem_paths_bb k) (hF.bb_last k)
    · refine hinne B T (fun x hx hxB => ?_) (fun p hp => (hF.no_inside p hp).imp fun u v h => h.2)
        _ (F.mem_paths_bb k) (hF.bb_head k) (hF.bb_last k)
      rcases Finset.mem_union.mp hx with h | h
      · exact absurd h hxB
      · exact Finset.mem_union_right _ h
  -- `2ℓ ≤ e_F(A', B')`
  have hab : 2 * F.ℓ ≤ F.eCross S T := by
    have h1 : ∀ p ∈ F.paths, (∀ v ∈ p.head?, v ∈ S) → (∀ v ∈ p.getLast?, v ∈ T) →
        1 ≤ crossings S T p := by
      intro p hp hh hl
      obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
      exact one_le_crossings hST m u (hh u rfl)
        (fun v hv => hsub _ hp v (List.mem_cons_of_mem _ hv)) hl
    simp only [ExcCand.eCross, ExcCand.paths, List.map_append, List.sum_append, List.map_ofFn,
      List.sum_ofFn, Function.comp_apply]
    have ha : ∑ _j : Fin F.ℓ, 1 ≤ ∑ j, crossings S T (F.pa j) :=
      Finset.sum_le_sum fun j _ => h1 _ (F.mem_paths_pa j) (hF.pa_head j) (hF.pa_last j)
    have hb : ∑ _j : Fin F.ℓ, 1 ≤ ∑ j, crossings S T (F.pb j) :=
      Finset.sum_le_sum fun j _ => h1 _ (F.mem_paths_pb j) (hF.pb_head j) (hF.pb_last j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at ha hb
    omega
  refine ⟨F.extend V₀ g hne, hcover, rfl, ?_, ?_, ?_, ?_⟩
  · have : ((2 * F.ℓ : ℕ) : ℝ) ≤ F.eCross S T := by exact_mod_cast hab
    have hsn : 0 ≤ √ε₀ * n := mul_nonneg (Real.sqrt_nonneg _) hn0
    show ((2 * F.ℓ : ℕ) : ℝ) ≤ √ε₀ * n
    linarith
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := F.mem_extend_paths V₀ g hne hq
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    show (extList V₀ g (u :: m)).IsChain _
    refine isChain_extList (hs _ hp u m rfl) ((hRf _ hp).imp fun a b h => Or.inl h) ?_
    intro w hw b
    have hadj := (hgadj w hw b).1
    rcases Finset.mem_union.mp hw with hwA | hwB
    · have hg := hgA w hwA b
      exact ⟨Or.inr ⟨hadj.symm, Or.inr (Or.inl ⟨hg, hwA⟩)⟩, Or.inr ⟨hadj, Or.inl ⟨hwA, hg⟩⟩⟩
    · have hg := hgB w hwB b
      exact ⟨Or.inr ⟨hadj.symm, Or.inr (Or.inr (Or.inr ⟨hg, hwB⟩))⟩,
        Or.inr ⟨hadj, Or.inr (Or.inr (Or.inl ⟨hwB, hg⟩))⟩⟩
  · intro p hp
    refine ⟨_, F.extend_mem_paths V₀ g hne hp, ?_⟩
    obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (hne p hp)
    exact infix_extList (hs _ hp u m rfl)
  · intro h0
    have hz : ∀ p ∈ F.paths, crossings S T p = 0 := fun p hp =>
      List.sum_eq_zero_iff.mp h0 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    refine ⟨hcover, ?_, fun k v hv => ?_, fun k v hv => ?_⟩
    · show F.ℓ = 0
      have : F.eCross S T = 0 := h0
      omega
    · obtain ⟨hv0, hvp⟩ := hinsub _ (F.mem_paths_aa k) v hv
      have hp := F.mem_paths_aa k
      obtain ⟨u, m, hum⟩ := List.exists_cons_of_ne_nil (hne _ hp)
      have hu : u ∈ S := hF.aa_head k u (by rw [hum]; rfl)
      have hall := mem_of_crossings_eq_zero m u hu
        (fun x hx => hsub _ hp x (by rw [hum]; exact List.mem_cons_of_mem _ hx))
        (by rw [← hum]; exact hz _ hp)
      have hvS := hall v (by rw [← hum]; exact hvp)
      rcases Finset.mem_union.mp hv0 with h | h
      · exact h
      · rcases Finset.mem_union.mp hvS with h' | h'
        · exact absurd h (Finset.disjoint_left.mp hAB₀ h')
        · exact absurd h (Finset.disjoint_left.mp hA₀B₀ h')
    · obtain ⟨hv0, hvp⟩ := hinsub _ (F.mem_paths_bb k) v hv
      have hp := F.mem_paths_bb k
      obtain ⟨u, m, hum⟩ := List.exists_cons_of_ne_nil (hne _ hp)
      have hu : u ∈ T := hF.bb_head k u (by rw [hum]; rfl)
      have hall := mem_of_crossings_eq_zero (S := T) (T := S) m u hu
        (fun x hx => (hsub _ hp x (by rw [hum]; exact List.mem_cons_of_mem _ hx)).symm)
        (by rw [← crossings_comm, ← hum]; exact hz _ hp)
      have hvT := hall v (by rw [← hum]; exact hvp)
      rcases Finset.mem_union.mp hv0 with h | h
      · rcases Finset.mem_union.mp hvT with h' | h'
        · exact absurd h' (Finset.disjoint_left.mp hA₀B h)
        · exact absurd h' (Finset.disjoint_left.mp hA₀B₀ h)
      · exact h

/-- Lemma 2.3.2 for a Hamilton exceptional system candidate (`ℓ > 0`): the result is a Hamilton
exceptional system. -/
theorem exists_hes_of_candidate [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₀' : ε₀ ≤ 1 / 64) {A A₀ B B₀ : Finset α}
    (hAA₀ : Disjoint A A₀) (hAB : Disjoint A B) (hAB₀ : Disjoint A B₀) (hA₀B : Disjoint A₀ B)
    (hA₀B₀ : Disjoint A₀ B₀) (hBB₀ : Disjoint B B₀)
    (hV₀ : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card α)
    (hdA : ∀ v ∈ A₀, √ε₀ * Fintype.card α ≤ OverfullWork.PrunedCore.neighboursIn G A v)
    (hdB : ∀ v ∈ B₀, √ε₀ * Fintype.card α ≤ OverfullWork.PrunedCore.neighboursIn G B v)
    {F : ExcCand α} (hF : IsESC A A₀ B B₀ ε₀ (Fintype.card α) F) (hpos : 0 < F.ℓ)
    {Rf : α → α → Prop} (hRf : ∀ p ∈ F.paths, p.IsChain Rf) :
    ∃ J : ExcSys α, IsHES A A₀ B B₀ ε₀ (Fintype.card α) J ∧ J.ℓ = F.ℓ ∧
      (∀ q ∈ J.paths, Link (fun u v => Rf u v ∨ NewEdge G A A₀ B B₀ u v) q.src q.inner q.tgt) ∧
      (∀ p ∈ F.paths, ∃ q ∈ J.paths, p <:+: q.toList) := by
  obtain ⟨J, hJ, hℓ, h3, hl, hinf, -⟩ := exists_excSys_of_candidate G hε₀ hε₀' hAA₀ hAB hAB₀
    hA₀B hA₀B₀ hBB₀ hV₀ hdA hdB hF hRf
  exact ⟨J, ⟨hJ, hℓ ▸ hpos, h3⟩, hℓ, hl, hinf⟩

/-! ### `(K, m, ε₀)`-partitions and localized exceptional systems -/

/-- A `(K, m, ε₀)`-partition of the vertex set: clusters `Acl i`, `Bcl i` (`i < K`, indexed from
`1` in the memoir) of size `m` and exceptional sets `A₀`, `B₀` with `|A₀ ∪ B₀| ≤ ε₀ n`. -/
structure IsKMPartition [Fintype α] [DecidableEq α] (K m : ℕ) (ε₀ : ℝ) (A₀ B₀ : Finset α)
    (Acl Bcl : Fin K → Finset α) : Prop where
  card_A : ∀ i, (Acl i).card = m
  card_B : ∀ i, (Bcl i).card = m
  disj_A : Pairwise fun i j => Disjoint (Acl i) (Acl j)
  disj_B : Pairwise fun i j => Disjoint (Bcl i) (Bcl j)
  disj_AB : ∀ i j, Disjoint (Acl i) (Bcl j)
  disj_A_exc : ∀ i, Disjoint (Acl i) (A₀ ∪ B₀)
  disj_B_exc : ∀ i, Disjoint (Bcl i) (A₀ ∪ B₀)
  disj_exc : Disjoint A₀ B₀
  cover : ∀ v, v ∈ A₀ ∨ v ∈ B₀ ∨ ∃ i, v ∈ Acl i ∨ v ∈ Bcl i
  card_exc : ((A₀ ∪ B₀).card : ℝ) ≤ ε₀ * Fintype.card α

/-- The union `A = A₁ ∪ ⋯ ∪ A_K` of a family of clusters. -/
def clusterUnion [DecidableEq α] {K : ℕ} (C : Fin K → Finset α) : Finset α :=
  Finset.univ.biUnion C

/-- `J` is `(i, i')`-localized: `V(J) ⊆ V₀ ∪ A_i ∪ B_{i'}`. -/
def ExcSys.IsLocalized [DecidableEq α] (J : ExcSys α) (A₀ B₀ Ai Bi' : Finset α) : Prop :=
  ∀ v ∈ J.verts, v ∈ A₀ ∪ B₀ ∪ Ai ∪ Bi'

/-- `F` is `(i, i')`-localized: `V(F) ⊆ V₀ ∪ A_i ∪ B_{i'}`. -/
def ExcCand.IsLocalized [DecidableEq α] (F : ExcCand α) (A₀ B₀ Ai Bi' : Finset α) : Prop :=
  ∀ v ∈ F.verts, v ∈ A₀ ∪ B₀ ∪ Ai ∪ Bi'

end CKLOT
