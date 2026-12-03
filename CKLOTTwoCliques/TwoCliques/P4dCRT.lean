/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

@[expose] public section

/-!
# Theorem 1.3.3: divisibility of the degrees (gap G5 of `P4D_PLAN.md`)

Lemma 2.7.3 (and 2.7.4, 2.7.5) is applied twice in the proof of Theorem 1.3.3, and each time it
needs `D = p + 2K²L` exactly: first with `K = K₁L` and `p = n̂ = 2ñ + D % 2` (the degree of the
graph `H'₁` of Lemma 2.6.3), then with `K = K₂` and `p = n̂ + 2|J_rob|`. The parameter `ñ` of
Lemma 2.6.3 is free (`ε₀ n + 1 ≤ ñ`, `100 ñ ≤ n`, …) and is chosen once `|J_rob|` is known:

* `exists_odd_prime_ge`: an odd prime `K₂ = 2K' + 1` with `K' ≥ b` (`K₂` must be odd for
  Lemma 2.5.4 and coprime to `K₁L`);
* `coprime_sq_of_prime_gt`: `(K₁L)²` and `K₂²` are coprime when `K₂` is a prime `> K₁L`;
* `exists_crt_window`: by the Chinese remainder theorem there is `ñ` in any window
  `[lo, lo + M₁M₂)` with `M₁ ∣ h - ñ` and `M₂ ∣ h - ñ - J` (`h = ⌊D/2⌋`, `J = |J_rob|`);
* `degree_split_of_dvd`: then `D = (2ñ + D % 2) + 2·M·((h - ñ)/M)` (first application,
  `M = (K₁L)²`) and `D = (2ñ + D % 2) + 2J + 2·M·((h - ñ - J)/M)` (second application, `M = K₂²`).
-/

namespace CKLOT

/-- There are arbitrarily large odd primes `2K' + 1`. -/
theorem exists_odd_prime_ge (b : ℕ) : ∃ K' : ℕ, b ≤ K' ∧ (2 * K' + 1).Prime := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (2 * b + 3)
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      rcases hpp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
    · exact h
  refine ⟨(p - 1) / 2, by omega, ?_⟩
  have : 2 * ((p - 1) / 2) + 1 = p := by omega
  rw [this]
  exact hpp

/-- `(K₁L)²` and `K₂²` are coprime when `K₂` is a prime larger than `K₁L > 0`. -/
theorem coprime_sq_of_prime_gt {a q : ℕ} (ha : 0 < a) (hq : q.Prime) (haq : a < q) :
    Nat.Coprime (a ^ 2) (q ^ 2) := by
  have h : Nat.Coprime a q := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    intro hdvd
    have := Nat.le_of_dvd ha hdvd
    omega
  exact Nat.Coprime.pow 2 2 h

/-- **Chinese remainder window.** For coprime positive `M₁, M₂` and any `lo`, if
`lo + M₁M₂ + J ≤ h` there is `ñ ∈ [lo, lo + M₁M₂)` with `M₁ ∣ h - ñ` and `M₂ ∣ h - ñ - J`. -/
theorem exists_crt_window {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hco : Nat.Coprime M₁ M₂)
    (lo h J : ℕ) (hJ : lo + M₁ * M₂ + J ≤ h) :
    ∃ ñ : ℕ, lo ≤ ñ ∧ ñ < lo + M₁ * M₂ ∧ M₁ ∣ h - ñ ∧ M₂ ∣ h - ñ - J := by
  set k := (Nat.chineseRemainder hco (h % M₁) ((h - J) % M₂) : ℕ) with hk
  have hk1 : k ≡ h % M₁ [MOD M₁] := (Nat.chineseRemainder hco _ _).2.1
  have hk2 : k ≡ (h - J) % M₂ [MOD M₂] := (Nat.chineseRemainder hco _ _).2.2
  have hM : 0 < M₁ * M₂ := Nat.mul_pos hM₁ hM₂
  -- the representative of `k` modulo `M₁M₂` in `[lo, lo + M₁M₂)`
  set r := (k + (M₁ * M₂ - lo % (M₁ * M₂))) % (M₁ * M₂) with hr
  set ñ := lo + r with hñ
  have hrlt : r < M₁ * M₂ := Nat.mod_lt _ hM
  have hñk : ñ ≡ k [MOD M₁ * M₂] := by
    have hlo : lo % (M₁ * M₂) < M₁ * M₂ := Nat.mod_lt _ hM
    rw [hñ, hr]
    unfold Nat.ModEq
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : lo + (k + (M₁ * M₂ - lo % (M₁ * M₂))) =
        k + (M₁ * M₂) * (lo / (M₁ * M₂) + 1) := by
      have := Nat.div_add_mod lo (M₁ * M₂)
      have h2 : lo % (M₁ * M₂) ≤ M₁ * M₂ := hlo.le
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [this, Nat.add_mul_mod_self_left]
  have h1 : ñ ≡ h [MOD M₁] := by
    have a := (Nat.ModEq.of_mul_right M₂ hñk).trans hk1
    exact a.trans (Nat.mod_modEq h M₁)
  have h2 : ñ ≡ h - J [MOD M₂] := by
    have a := (Nat.ModEq.of_mul_left M₁ hñk).trans hk2
    exact a.trans (Nat.mod_modEq (h - J) M₂)
  refine ⟨ñ, by omega, by omega, ?_, ?_⟩
  · exact (Nat.modEq_iff_dvd' (by omega)).mp h1
  · have : h - ñ - J = (h - J) - ñ := by omega
    rw [this]
    exact (Nat.modEq_iff_dvd' (by omega)).mp h2

/-- The degree identities needed by Lemma 2.7.3: if `M ∣ D/2 - ñ - J` and `ñ + J ≤ D/2`, then
`D = (2ñ + D % 2) + 2J + 2·M·((D/2 - ñ - J)/M)`. -/
theorem degree_split_of_dvd {D ñ J M : ℕ} (hle : ñ + J ≤ D / 2) (hdvd : M ∣ D / 2 - ñ - J) :
    D = (2 * ñ + D % 2) + 2 * J + 2 * M * ((D / 2 - ñ - J) / M) := by
  obtain ⟨c, hc⟩ := hdvd
  have h2 := Nat.div_add_mod D 2
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp only [zero_mul] at hc
    simp only [mul_zero, zero_mul, Nat.div_zero, add_zero]
    omega
  · have hq : (D / 2 - ñ - J) / M = c := by rw [hc, Nat.mul_div_cancel_left c hM]
    rw [hq, show 2 * M * c = 2 * (M * c) by ring]
    omega

end CKLOT
