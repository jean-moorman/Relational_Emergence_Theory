/-
Copyright (c) 2026 RET program. GPL-3.0.

# GenerationThresholdIsDiscriminantFive — generation is not assumed; it has a THRESHOLD in the
  derived arena, and that threshold is `Δ = 5`

## The import being removed

Premise A of the arena chain read: *"Generation requires a HYPERBOLIC flow — positive
entropy / a genuine strict contraction. Zero-entropy rotation is gluing, not generation."* That is
the gluing/generating split stated in dynamical-systems vocabulary and **assumed**: hyperbolicity
is put in by hand, so the arena is asked only *which* hyperbolic element, never *whether* one is
needed. `GenerativeRateForcedEndToEnd` carries it forward as an explicit open hypothesis.

The assumption is unnecessary. The derived arena already partitions itself, and the partition is
read off one derived quantity — the discriminant `Δ = t² − 4d` of the arena's own characteristic
equation (`MinimalGenerativeDiscriminantIsFive`, where `t : ℤ` and `d = ±1` are both derived from
`GL₂(ℤ)` upstream):

  * **`Δ ≤ 4`** — every real multiplier is `±1` (`root_unit_of_disc_le_four`). Orbit length
    `log|λ| = 0` (`orbit_length_zero_of_disc_le_four`): the element returns or sits at the
    parabolic boundary. It carries **no native prime** — `GPNStrongNativePrimes` builds content
    out of primitive closed orbits, and a length-`0` orbit is not one (`systole_pos`).
  * **`Δ ≥ 5`** — expansion, positive orbit length: content.

and the two regimes are separated by a genuine gap, because `Δ ∈ {1,2,3}` is **unachievable** in
the arena at all (`disc_ne_one_two_three`).

## The threshold

`generation_threshold_is_five`: `Δ = 5` is the **least** discriminant at which the derived arena
admits any expansion. Below it there is no generation to be had — not "we chose the hyperbolic
elements", but *there are none*. At it, expansion first appears, at `(t,d) = (1,−1)` with
multiplier `φ` and at `(t,d) = (3,+1)` with multiplier `φ²` — the half-return and its square.

So hyperbolicity is not a premise. What the self-relation must supply is only that it **actualizes
a distinction** — Move 5, a derived theorem of Q1, not a dynamical hypothesis — and the arena then
forces where that can happen: nowhere below `Δ = 5`.

## What this removes

Hyperbolicity as an input. `1 < |λ|` and `Δ ≥ 5` are equivalent, both directions proved, so
generation is not supposed of the dynamics — it is what the arena permits, and only from `Δ = 5`
upward. Elliptic and parabolic elements have orbit length `0` and carry no native prime.

## Verification

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.MinimalGenerativeDiscriminantIsFive
import Mathlib.Tactic

namespace RET.Convergence.GenerationThresholdIsDiscriminantFive

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.MinimalGenerativeDiscriminantIsFive

/-! ## §1 — Below the threshold: no expansion exists -/

/-- **at `Δ ≤ 4` every real multiplier is `±1`.** With `d = +1`, `Δ ≤ 4` gives `t² ≤ 8`, and
a real root needs `Δ ≥ 0` i.e. `t² ≥ 4`, so `|t| = 2` and `λ = ±1`. With `d = −1`, `Δ = t² + 4 ≤ 4`
gives `t = 0` and `λ² = 1`. Either way: no expansion is available. -/
theorem root_unit_of_disc_le_four {lam : ℝ} {t d : ℤ} (hd : d = 1 ∨ d = -1)
    (hchar : lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0) (hdisc : disc t d ≤ 4) :
    lam = 1 ∨ lam = -1 := by
  -- the branch separation is the discriminant
  have hsep : (2 * lam - (t : ℝ)) ^ 2 = ((disc t d : ℤ) : ℝ) := by
    unfold disc; push_cast; nlinarith [hchar]
  have hnonneg : (0 : ℤ) ≤ disc t d := by
    have : (0 : ℝ) ≤ ((disc t d : ℤ) : ℝ) := by rw [← hsep]; positivity
    exact_mod_cast this
  rcases hd with rfl | rfl
  · -- d = +1 : 0 ≤ t² − 4 ≤ 4, so t² = 4 forces |t| = 2 and a double root ±1
    unfold disc at hnonneg hdisc
    have ht : t ^ 2 = 4 ∨ t ^ 2 = 5 ∨ t ^ 2 = 6 ∨ t ^ 2 = 7 ∨ t ^ 2 = 8 := by omega
    have ht4 : t = 2 ∨ t = -2 := by
      have hb : -3 < t ∧ t < 3 := by
        constructor <;> [(by_contra hc; push_neg at hc; nlinarith);
                         (by_contra hc; push_neg at hc; nlinarith)]
      obtain ⟨hl, hr⟩ := hb
      interval_cases t <;> omega
    rcases ht4 with rfl | rfl
    · left; push_cast at hchar; nlinarith [hchar, sq_nonneg (lam - 1)]
    · right; push_cast at hchar; nlinarith [hchar, sq_nonneg (lam + 1)]
  · -- d = −1 : t² + 4 ≤ 4 forces t = 0, so λ² = 1
    unfold disc at hdisc
    have ht0 : t = 0 := by nlinarith [sq_nonneg t]
    subst ht0
    push_cast at hchar
    have hsq : lam ^ 2 = 1 := by linarith
    have h1 : (lam - 1) * (lam + 1) = 0 := by nlinarith [hsq]
    rcases mul_eq_zero.mp h1 with h | h
    · left; linarith
    · right; linarith

/-- **below the threshold the orbit length is `0`.** `log|λ| = 0`: the element returns or
sits at the parabolic boundary, and carries no primitive closed orbit of positive length — hence
no native prime (`GPNStrongNativePrimes.systole_pos`). -/
theorem orbit_length_zero_of_disc_le_four {lam : ℝ} {t d : ℤ} (hd : d = 1 ∨ d = -1)
    (hchar : lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0) (hdisc : disc t d ≤ 4) :
    Real.log |lam| = 0 := by
  rcases root_unit_of_disc_le_four hd hchar hdisc with rfl | rfl <;> simp

/-! ## §2 — Expansion forces `Δ ≥ 5` -/

/-- **any expanding multiplier forces `Δ ≥ 5`.** The contrapositive of §1: hyperbolicity is
not assumed, it is *equivalent* to being at or above the threshold. -/
theorem expansion_forces_disc_ge_five {lam : ℝ} {t d : ℤ} (hd : d = 1 ∨ d = -1)
    (hchar : lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0) (hexp : 1 < |lam|) :
    5 ≤ disc t d := by
  by_contra hcon
  push_neg at hcon
  have h4 : disc t d ≤ 4 := by omega
  rcases root_unit_of_disc_le_four hd hchar h4 with rfl | rfl <;> simp at hexp

/-! ## §3 — The arena skips `Δ ∈ {1,2,3}` entirely -/

private theorem sq_ne_of_five_to_eight {t : ℤ} (h5 : 5 ≤ t ^ 2) (h8 : t ^ 2 ≤ 8) : False := by
  have hb : -3 < t ∧ t < 3 := by
    constructor <;> [(by_contra hc; push_neg at hc; nlinarith);
                     (by_contra hc; push_neg at hc; nlinarith)]
  obtain ⟨hl, hr⟩ := hb
  interval_cases t <;> norm_num at h5

/-- **no arena element has discriminant `1`, `2` or `3`.** With `d = +1` these need
`t² ∈ {5,6,7}`; with `d = −1` they need `t² < 0`. So the two regimes are separated by a genuine
gap: the achievable discriminants jump from `≤ 4` straight to `5`. -/
theorem disc_ne_one_two_three (t d : ℤ) (hd : d = 1 ∨ d = -1) :
    disc t d ≠ 1 ∧ disc t d ≠ 2 ∧ disc t d ≠ 3 := by
  unfold disc
  rcases hd with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      exact sq_ne_of_five_to_eight (by linarith) (by linarith)
  · refine ⟨?_, ?_, ?_⟩ <;> intro h <;> nlinarith [sq_nonneg t]

/-! ## §4 — The threshold -/

/-- **`Δ = 5` is the threshold of generation.**

* below it (`Δ ≤ 4`) the arena admits **no** expansion at all — every real multiplier is `±1`,
  orbit length `0`, no native prime;
* the arena skips `Δ ∈ {1,2,3}` entirely;
* at `Δ = 5` expansion first appears — at `(t,d) = (1,−1)` with multiplier `φ`, and at
  `(t,d) = (3,+1)` with multiplier `φ²`.

So hyperbolicity is not a premise about the dynamics. It is what the arena permits, and only from
`Δ = 5` upward. -/
theorem generation_threshold_is_five :
    (∀ (lam : ℝ) (t d : ℤ), (d = 1 ∨ d = -1) →
        lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0 → disc t d ≤ 4 → Real.log |lam| = 0) ∧
    (∀ (lam : ℝ) (t d : ℤ), (d = 1 ∨ d = -1) →
        lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0 → 1 < |lam| → 5 ≤ disc t d) ∧
    (∀ t d : ℤ, (d = 1 ∨ d = -1) → disc t d ≠ 1 ∧ disc t d ≠ 2 ∧ disc t d ≠ 3) ∧
    (Generative phi 1 (-1) ∧ disc 1 (-1) = 5) ∧
    (Generative (phi ^ 2) 3 1 ∧ disc 3 1 = 5) :=
  ⟨fun _ _ _ hd hc h4 => orbit_length_zero_of_disc_le_four hd hc h4,
   fun _ _ _ hd hc he => expansion_forces_disc_ge_five hd hc he,
   fun t d hd => disc_ne_one_two_three t d hd,
   ⟨halfReturn_generative, by unfold disc; norm_num⟩,
   ⟨fullReturn_generative, by unfold disc; norm_num⟩⟩

/-! ## Axiom footprint -/

#print axioms generation_threshold_is_five
#print axioms root_unit_of_disc_le_four
#print axioms orbit_length_zero_of_disc_le_four
#print axioms expansion_forces_disc_ge_five
#print axioms disc_ne_one_two_three

end RET.Convergence.GenerationThresholdIsDiscriminantFive
