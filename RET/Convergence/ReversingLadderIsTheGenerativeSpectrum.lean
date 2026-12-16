/-
Copyright (c) 2026 RET program. GPL-3.0.

# ReversingLadderIsTheGenerativeSpectrum — the orientation-reversing ladder `Δ = t²+4`, its
  multipliers, and why it is not observed directly: what is observed is its square

## The two ladders are one equation

`MinimalGenerativeDiscriminantIsFive` derives the arena — `GL₂(ℤ)`, integer trace `t`, orientation
`d = ±1` (the character `e^{iπk}`), multiplier `λ > 1` solving `λ² − tλ + d = 0`. Dividing by `λ`:

  > `λ + d·λ⁻¹ = t`        (`ladder_equation`)

so the orientation character is *literally the sign* in the ladder equation, and the two sectors are
not two structures but one equation at the character's two values:

  | sector | `d` | equation | trace floor | `Δ = t² − 4d` | first rungs |
  |---|---|---|---|---|---|
  | reversing (outward) | `−1` | `λ − λ⁻¹ = t` | `t ≥ 1` | `t² + 4` | `5, 8, 13, 20, …` |
  | preserving (downward) | `+1` | `λ + λ⁻¹ = t` | `t ≥ 3` | `t² − 4` | `5, 12, 21, 32, …` |

The trace floors are `MinimalGenerativeDiscriminantIsFive.trace_pos_of_det_neg_one` and
`trace_ge_three_of_det_one`, and they are the content of `SalemTemplateTwoFaced`: the reversing face
generates at any nonzero trace, the preserving face only past its own threshold.

## The reversing multipliers

Every rung is inhabited (`revMultiplier_generative`): `λ_rev(t) = (t + √(t²+4))/2`, generative for
every `t ≥ 1`. The first three are `φ`, `1 + √2`, `(3 + √13)/2` — the family whose defining relation
is `λ = t + λ⁻¹`, the reversing ladder's own recursion.

## Why it has no direct reading, and what the reading is

The reversing ladder is the **outward** leg (`CouplingLegsAndAmbientFaces`,
`CouplingOutwardLegInstantiation`: `outwardAt ℓ = −e^ℓ`, negative at every radial length), so by the
sign rule a positive observable magnitude cannot sit on it. That is why no observable spectrum was
ever found for it: there cannot be one. What is observed is its square (`outwardAt_sq`:
`outward² = downward`).

## ⚠ Which sense of "generative" (disambiguation, 2026-09-03)

`Generative lam t d` here is `MinimalGenerativeDiscriminantIsFive`'s predicate — *an expanding
hyperbolic element of the arena*, `λ > 1` solving `λ² − tλ + d = 0`. That is a property of a
**multiplier**, and it is the sense this module's title and theorem names use throughout.

It is **not** the sense in which the programme decides what generates. That is positional:
`OnlyTheCascadeGenerates.generative_iff_integration` decides generation over the seven couplings by
where a coupling's forward step lands, with `deposit_alone_is_decisive` carrying the uniqueness — and
it selects the integration cascade, whose leg is the **return**. `CouplingLegsAndAmbientFaces`
retracted the identification of the outward leg with the generator on 2026-09-03: both legs are
non-idempotent and both expand, so no multiplier property distinguishes them.

Nothing in this module changes — its content is the reversing sector of the arena's multiplier
spectrum, a real and separate object. The prose below no longer calls that sector "the generative
leg", so the two senses stay apart.

Squaring is computed here rather than asserted (`square_is_preserving`): if `λ` is reversing with
trace `t`, then `λ²` is **preserving** with trace `t² + 2`, and the discriminant scales by `t²`
(`square_disc_scales`: `Δ(t²+2, +1) = t²·Δ(t, −1)`). At the bottom rung `t = 1` this is exactly the
shipped pair of minimizers `(1,−1)` and `(3,+1)` — one object at its two orientation faces, `φ` and
`φ²`, `Δ = 5` both times.

The map is **not onto**: the preserving traces reached by squaring are `t² + 2 ∈ {3, 6, 11, 18, …}`,
so preserving rungs such as `t = 4` (`Δ = 12`, multiplier `2 + √3` — the glueball ladder's second
rung) are not the square of any reversing element. The observable ladder is strictly richer than the
image of the generative one.

## The gap's edge is the reversing ladder's second rung

`MinimalGenerativeDiscriminantIsFive.disc_gap` puts the arena's discriminant spectrum at
`{5} ∪ [8,∞)` but does not say what sits at `8`. It is `t = 2` on the **reversing** ladder, and only
there: no preserving element has `Δ = 8` (`preserving_never_eight` — its rungs step `5 → 12`). So the
edge of the shipped gap is attained on the reversing leg alone, and the gap `{6,7}` is the interval
between the reversing ladder's first two rungs.

That `8` is also the Cayley–Dickson cap dimension and the Hopf tower's cap `π_8ˢ` is recorded here as
a computed coincidence — `8 = 2² + 4` is an output of the ladder, and the modules that fix the cap
(`Adams`/Hurwitz content, `NavierStokesEtaNuCascadeExtension.cascade_dimension_capped`) are not used
in any proof below. Whether the two `8`s are one object is not settled by this module.

## Verification

0-sorry, 0-new-axiom, no `native_decide`; every capstone `{propext, Classical.choice, Quot.sound}`.

-/

import RET.Convergence.MinimalGenerativeDiscriminantIsFive
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.ReversingLadderIsTheGenerativeSpectrum

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.MinimalGenerativeDiscriminantIsFive

/-! ## §1 — the two ladders are one equation, at the orientation character's two values -/

/-- **The ladder equation.** Dividing the characteristic equation by `λ`: the orientation character
is the sign in `λ + d·λ⁻¹ = t`. The reversing and preserving ladders are this one equation at
`d = −1` and `d = +1`. -/
theorem ladder_equation {lam : ℝ} {t d : ℤ} (h : Generative lam t d) :
    lam + (d : ℝ) / lam = (t : ℝ) := by
  obtain ⟨-, hlam, hchar⟩ := h
  have hne : lam ≠ 0 := by linarith
  field_simp
  linarith [hchar]

/-- The reversing sector's discriminant: `Δ = t² + 4`. -/
theorem disc_reversing (t : ℤ) : disc t (-1) = t ^ 2 + 4 := by unfold disc; ring

/-- The preserving sector's discriminant: `Δ = t² − 4`. -/
theorem disc_preserving (t : ℤ) : disc t 1 = t ^ 2 - 4 := by unfold disc; ring

/-! ## §2 — every reversing rung is inhabited -/

/-- The reversing ladder's multiplier at rung `t`. -/
noncomputable def revMultiplier (t : ℤ) : ℝ := ((t : ℝ) + Real.sqrt ((t : ℝ) ^ 2 + 4)) / 2

private theorem sqrt_sq_rev (t : ℤ) : Real.sqrt ((t : ℝ) ^ 2 + 4) ^ 2 = (t : ℝ) ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

private theorem sqrt_rev_ge_two (t : ℤ) : (2 : ℝ) ≤ Real.sqrt ((t : ℝ) ^ 2 + 4) := by
  have h : Real.sqrt 4 ≤ Real.sqrt ((t : ℝ) ^ 2 + 4) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((t : ℝ))])
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith [h, h4.symm.le, h4.ge]

/-- **Every rung of the reversing ladder is inhabited.** For each trace `t ≥ 1` the multiplier
`(t + √(t²+4))/2` is a generative element of the arena with orientation `−1`. So the reversing ladder
is a genuine spectrum, not a formal expression. -/
theorem revMultiplier_generative {t : ℤ} (ht : 1 ≤ t) : Generative (revMultiplier t) t (-1) := by
  have hs := sqrt_sq_rev t
  have hge := sqrt_rev_ge_two t
  have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  refine ⟨Or.inr rfl, ?_, ?_⟩
  · unfold revMultiplier; linarith
  · unfold revMultiplier; push_cast; nlinarith [hs]

/-- The bottom rung is the golden multiplier. -/
theorem revMultiplier_one : revMultiplier 1 = phi := by
  unfold revMultiplier phi; norm_num

/-- The second rung is `1 + √2`. -/
theorem revMultiplier_two : revMultiplier 2 = 1 + Real.sqrt 2 := by
  unfold revMultiplier
  have h : Real.sqrt (((2 : ℤ) : ℝ) ^ 2 + 4) = 2 * Real.sqrt 2 := by
    rw [show (((2 : ℤ) : ℝ) ^ 2 + 4) = 4 * 2 by norm_num,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h]; push_cast; ring

/-- The reversing ladder's first three discriminants: `5, 8, 13`. -/
theorem revLadder_first_rungs :
    disc 1 (-1) = 5 ∧ disc 2 (-1) = 8 ∧ disc 3 (-1) = 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold disc; norm_num)

/-! ## §3 — squaring carries the reversing ladder into the preserving one -/

/-- **The square of a reversing element is a preserving element of trace `t² + 2`.** This is
`outward² = downward` computed on the arena: the reversing leg's square is the observable leg. -/
theorem square_is_preserving {lam : ℝ} {t : ℤ} (h : Generative lam t (-1)) :
    Generative (lam ^ 2) (t ^ 2 + 2) 1 := by
  obtain ⟨-, hlam, hchar⟩ := h
  push_cast at hchar
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · nlinarith [hlam]
  · push_cast
    linear_combination (lam ^ 2 + (t : ℝ) * lam - 1) * hchar

/-- **Squaring scales the discriminant by `t²`.** The branch separation `√Δ` is multiplied by the
trace. -/
theorem square_disc_scales (t : ℤ) : disc (t ^ 2 + 2) 1 = t ^ 2 * disc t (-1) := by
  unfold disc; ring

/-- **At the bottom rung this is the shipped pair of minimizers.** `t = 1` reversing squares to
`t = 3` preserving, both at `Δ = 5` — `φ` and `φ²`, one object at its two orientation faces. -/
theorem bottom_rung_is_the_minimizer_pair :
    (1 : ℤ) ^ 2 + 2 = 3 ∧ disc 1 (-1) = 5 ∧ disc 3 1 = 5 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> (unfold disc; norm_num)

/-- **Squaring is not onto the preserving ladder.** Trace `4` — the glueball ladder's second rung,
`Δ = 12`, multiplier `2 + √3` — is not `t² + 2` for any integer `t`, so it is the square of no
reversing element. The observable ladder is strictly richer than the generative one's image. -/
theorem square_not_onto : ¬ ∃ t : ℤ, t ^ 2 + 2 = 4 := by
  rintro ⟨t, ht⟩
  have h2 : t ^ 2 = 2 := by omega
  have hlo : -1 ≤ t := by nlinarith [sq_nonneg (t + 2), h2]
  have hhi : t ≤ 1 := by nlinarith [sq_nonneg (t - 2), h2]
  interval_cases t <;> omega

/-! ## §4 — the gap's edge is the reversing ladder's second rung -/

/-- **No preserving element has `Δ = 8`.** Its rungs step `5 → 12`: the trace floor is `3`, and
`t² − 4 = 8` has no integer solution. -/
theorem preserving_never_eight {lam : ℝ} {t : ℤ} (h : Generative lam t 1) : disc t 1 ≠ 8 := by
  obtain ⟨-, hlam, hchar⟩ := h
  have h3 := trace_ge_three_of_det_one hlam hchar
  unfold disc
  intro hc
  have ht2 : t ^ 2 = 12 := by omega
  rcases eq_or_lt_of_le h3 with heq | hlt
  · rw [← heq] at ht2; norm_num at ht2
  · nlinarith [ht2, hlt]

/-- **The edge of the arena's discriminant gap is attained on the reversing leg alone.**
`disc_gap` puts the spectrum at `{5} ∪ [8,∞)`; the value `8` is the reversing ladder's second rung
and is reached by no preserving element. So `{6,7}` is exactly the interval between the reversing
ladder's first two rungs. -/
theorem gap_edge_is_reversing_second_rung :
    disc 2 (-1) = 8 ∧ Generative (revMultiplier 2) 2 (-1) ∧
    (∀ (lam : ℝ) (t : ℤ), Generative lam t 1 → disc t 1 ≠ 8) := by
  refine ⟨by unfold disc; norm_num, revMultiplier_generative (by norm_num), ?_⟩
  intro lam t h
  exact preserving_never_eight h

/-! ## §5 — Capstone -/

/-- **The reversing ladder is the generative spectrum.**

* the two ladders are one equation `λ + d·λ⁻¹ = t` at the orientation character's two values;
* the reversing sector's discriminant is `t² + 4`, every rung inhabited by
  `(t + √(t²+4))/2` for `t ≥ 1`, the first three being `φ`, `1 + √2`, `(3 + √13)/2`;
* squaring carries reversing trace `t` to preserving trace `t² + 2` and scales `Δ` by `t²` — the
  reversing leg observed through `outward² = downward` — and at the bottom rung this is the shipped
  minimizer pair `φ`, `φ²`;
* squaring is not onto: the observable ladder is strictly richer;
* the edge of the shipped discriminant gap, `Δ = 8`, is the reversing ladder's second rung and is
  reached by no preserving element. -/
theorem reversing_ladder_is_the_generative_spectrum :
    (∀ (lam : ℝ) (t d : ℤ), Generative lam t d → lam + (d : ℝ) / lam = (t : ℝ)) ∧
    (∀ t : ℤ, disc t (-1) = t ^ 2 + 4) ∧
    (∀ t : ℤ, 1 ≤ t → Generative (revMultiplier t) t (-1)) ∧
    (revMultiplier 1 = phi ∧ revMultiplier 2 = 1 + Real.sqrt 2) ∧
    (∀ (lam : ℝ) (t : ℤ), Generative lam t (-1) → Generative (lam ^ 2) (t ^ 2 + 2) 1) ∧
    (∀ t : ℤ, disc (t ^ 2 + 2) 1 = t ^ 2 * disc t (-1)) ∧
    (¬ ∃ t : ℤ, t ^ 2 + 2 = 4) ∧
    (disc 2 (-1) = 8 ∧ ∀ (lam : ℝ) (t : ℤ), Generative lam t 1 → disc t 1 ≠ 8) :=
  ⟨fun _ _ _ h => ladder_equation h,
   disc_reversing,
   fun _ ht => revMultiplier_generative ht,
   ⟨revMultiplier_one, revMultiplier_two⟩,
   fun _ _ h => square_is_preserving h,
   square_disc_scales,
   square_not_onto,
   ⟨by unfold disc; norm_num, fun _ _ h => preserving_never_eight h⟩⟩

/-! ## Axiom footprint -/

#print axioms ladder_equation
#print axioms revMultiplier_generative
#print axioms square_is_preserving
#print axioms square_disc_scales
#print axioms preserving_never_eight
#print axioms gap_edge_is_reversing_second_rung
#print axioms reversing_ladder_is_the_generative_spectrum

end RET.Convergence.ReversingLadderIsTheGenerativeSpectrum
