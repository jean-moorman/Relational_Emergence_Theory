/-
Copyright (c) 2026 RET program. GPL-3.0.

# MinimalGenerativeDiscriminantIsFive — `5` is the minimal discriminant of a generative element
  of the derived arena, attained at the half-return and at its square

## The reframe: no fields, no units, no rings of integers

A first attempt at "why `√5`" characterized the object as *a unit of a real quadratic order*
(`ε = (a+b√D)/2` with `a² − Db² = ±4`) and cited that characterization. That is an import dressed
as a derivation: it makes classical algebraic number theory the source of the structure, when RET
has no need of `ℚ(√D)`, of `O_D`, or of units at all. The `5` is then read off an imported field
discriminant rather than derived.

RET's derived object is the **arena**. `GenerativeLinearityForcing` derives, from GPN-strong, that
the generative dynamics is linear and lattice-preserving — a toral automorphism, i.e. an element
of `GL₂(ℤ)`. From the arena alone:

  * its determinant is a unit of `ℤ`, hence `d = ±1`   (`GLTwoZMinimalGenerativeMultiplier.det_unit_two_valued`)
  * its trace is an integer `t`                         (an integer matrix)
  * its multiplier solves `λ² − t·λ + d = 0`            (the characteristic equation)

so the **discriminant `Δ = t² − 4d` is derived, not imported** — it is the discriminant of the
arena's own characteristic equation, and `d` is the orientation character
(`OrientationBinaryAndSystoleDoubling.halfTurn_eq_orient`: `d = e^{iπk}`).

## The result

Over generative elements of the arena (`λ > 1` — expanding, positive entropy):

  * `generative_disc_ge_five` — `Δ ≥ 5`, always;
  * `disc_eq_five_iff` — equality **exactly** at `(t,d) = (1,−1)` and `(t,d) = (3,+1)`;
  * `disc_gap` — no generative element has `Δ ∈ {6,7}`: the spectrum is `{5} ∪ [8,∞)`.

The two minimizers are the **half-return** and **its square** — one object at its two orientation
faces (`EulerFormulaReturnAndDiscriminant.squared_sector_same_discriminant`,
`trace_three_from_halfTurn`). So `5` is not merely minimal; within the arena it is
*over-determined*, reached from both sectors, and isolated by a gap.

And `√Δ` is the branch separation: `(2λ − t)² = Δ` (`branch_separation_sq_eq_disc`), so at the
minimum `(2φ − 1)² = 5` — the identity arrived at independently by
`Sqrt5GenerativeChromaticConvergence.phi_minus_route_sq_eq_five`, there from `φ² = φ + 1`. Two
routes, one value.

## What the classical vocabulary was doing

"Ranging over real quadratic fields" is "ranging over the arena's conjugacy classes" — a unit of a
real quadratic order is exactly the multiplier of a lattice automorphism in an integral basis. So
the arena statement is not weaker than the cross-field one; the field-theoretic reading is its
**convergent shadow** (Principle VII: state the content in RET's vocabulary, let the classical
object be the shadow). `ℚ(√5)` is what the minimal generative element generates — an output, not
an input. Nothing below mentions a field.

## Verification

0-sorry, standard trio, no `native_decide`. Every hypothesis is derived upstream (`d = ±1`, `t : ℤ`,
the characteristic equation) or is generativity itself (`λ > 1`, expanding / positive entropy).
-/

import RET.Convergence.GLTwoZMinimalGenerativeMultiplier
import Mathlib.Tactic

namespace RET.Convergence.MinimalGenerativeDiscriminantIsFive

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.GLTwoZMinimalGenerativeMultiplier

/-! ## §1 — A generative element of the derived arena -/

/-- A **generative element** of the arena: an expanding multiplier `λ > 1` solving the
characteristic equation `λ² − tλ + d = 0` of a `GL₂(ℤ)` element — integer trace `t`, orientation
`d = ±1`. Every ingredient is derived upstream; nothing here is a characterization imported from
field theory. -/
def Generative (lam : ℝ) (t d : ℤ) : Prop :=
  (d = 1 ∨ d = -1) ∧ 1 < lam ∧ lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0

/-- The **discriminant** of the arena's characteristic equation. -/
def disc (t d : ℤ) : ℤ := t ^ 2 - 4 * d

/-! ## §2 — The discriminant IS the branch separation, squared -/

/-- **`(2λ − t)² = Δ`.** Completing the square on the characteristic equation: the
discriminant is the squared separation of the two branches. So `√Δ` is not an imported surd — it
is how far apart the arena's two branches sit. -/
theorem branch_separation_sq_eq_disc {lam : ℝ} {t d : ℤ} (h : Generative lam t d) :
    (2 * lam - (t : ℝ)) ^ 2 = (disc t d : ℝ) := by
  obtain ⟨-, -, hchar⟩ := h
  unfold disc
  push_cast
  nlinarith [hchar]

/-! ## §3 — Trace bounds, from generativity alone -/

/-- **in the orientation-reversing sector, generativity forces `t ≥ 1`.** From
`t·λ = λ² − 1 > 0` and `λ > 0`. (`t = 0` would give `λ = 1`: an involution, entropy `0`.) -/
theorem trace_pos_of_det_neg_one {lam : ℝ} {t : ℤ} (hlam : 1 < lam)
    (hchar : lam ^ 2 - (t : ℝ) * lam + ((-1 : ℤ) : ℝ) = 0) : 1 ≤ t := by
  have hlam0 : (0 : ℝ) < lam := by linarith
  push_cast at hchar
  have ht : (0 : ℝ) < (t : ℝ) := by nlinarith [hchar, hlam, hlam0]
  have : (0 : ℤ) < t := by exact_mod_cast ht
  omega

/-- **in the orientation-preserving sector, generativity forces `t ≥ 3`.** From
`t = λ + 1/λ > 2`, integral. -/
theorem trace_ge_three_of_det_one {lam : ℝ} {t : ℤ} (hlam : 1 < lam)
    (hchar : lam ^ 2 - (t : ℝ) * lam + ((1 : ℤ) : ℝ) = 0) : 3 ≤ t := by
  have hlam0 : (0 : ℝ) < lam := by linarith
  push_cast at hchar
  have ht : (2 : ℝ) < (t : ℝ) := by nlinarith [hchar, hlam, hlam0]
  have : (2 : ℤ) < t := by exact_mod_cast ht
  omega

/-! ## §4 — `Δ ≥ 5`, with the equality cases -/

/-- **the minimal discriminant of a generative element is `5`.** In the
orientation-reversing sector `Δ = t² + 4 ≥ 5` (since `t ≥ 1`); in the orientation-preserving
sector `Δ = t² − 4 ≥ 5` (since `t ≥ 3`). -/
theorem generative_disc_ge_five {lam : ℝ} {t d : ℤ} (h : Generative lam t d) :
    5 ≤ disc t d := by
  obtain ⟨hd, hlam, hchar⟩ := h
  unfold disc
  rcases hd with rfl | rfl
  · have := trace_ge_three_of_det_one hlam hchar; nlinarith [this]
  · have := trace_pos_of_det_neg_one hlam hchar; nlinarith [this]

/-- **equality holds EXACTLY at the half-return `(1,−1)` and at its square `(3,+1)`.**
The minimum is reached from both orientation sectors — one object at its two faces. -/
theorem disc_eq_five_iff {lam : ℝ} {t d : ℤ} (h : Generative lam t d) :
    disc t d = 5 ↔ (t = 1 ∧ d = -1) ∨ (t = 3 ∧ d = 1) := by
  obtain ⟨hd, hlam, hchar⟩ := h
  constructor
  · intro hfive
    unfold disc at hfive
    rcases hd with rfl | rfl
    · have h3 := trace_ge_three_of_det_one hlam hchar
      right; refine ⟨?_, rfl⟩; nlinarith [hfive, h3]
    · have h1 := trace_pos_of_det_neg_one hlam hchar
      left; refine ⟨?_, rfl⟩; nlinarith [hfive, h1]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (unfold disc; norm_num)

/-- **the minimum is isolated: no generative element has `Δ ∈ {6,7}`.** The discriminant
spectrum of the arena is `{5} ∪ [8, ∞)`. -/
theorem disc_gap {lam : ℝ} {t d : ℤ} (h : Generative lam t d) :
    disc t d = 5 ∨ 8 ≤ disc t d := by
  obtain ⟨hd, hlam, hchar⟩ := h
  unfold disc
  rcases hd with rfl | rfl
  · have h3 := trace_ge_three_of_det_one hlam hchar
    rcases eq_or_lt_of_le h3 with heq | hlt
    · left; rw [← heq]; norm_num
    · right; nlinarith [hlt]
  · have h1 := trace_pos_of_det_neg_one hlam hchar
    rcases eq_or_lt_of_le h1 with heq | hlt
    · left; rw [← heq]; norm_num
    · right; nlinarith [hlt]

/-! ## §5 — The minimizers are inhabited, and `√5` is their branch separation -/

/-- **the half-return `(t,d) = (1,−1)` is generative**, with multiplier `φ`. -/
theorem halfReturn_generative : Generative phi 1 (-1) := by
  refine ⟨Or.inr rfl, one_lt_phi, ?_⟩
  push_cast
  nlinarith [phi_sq]

/-- **its square `(t,d) = (3,+1)` is generative**, with multiplier `φ²`. -/
theorem fullReturn_generative : Generative (phi ^ 2) 3 1 := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · nlinarith [one_lt_phi]
  · push_cast
    nlinarith [phi_sq]

/-- **`√5` is the branch separation of the minimal generative element**: `(2φ − 1)² = 5`.
Independently reached, from `φ² = φ + 1`, by
`Sqrt5GenerativeChromaticConvergence.phi_minus_route_sq_eq_five`. -/
theorem sqrt_five_is_minimal_branch_separation : (2 * phi - 1) ^ 2 = 5 := by
  have h := branch_separation_sq_eq_disc halfReturn_generative
  unfold disc at h
  push_cast at h
  linarith [h]

/-! ## §6 — Capstone -/

/-- **`5` is the minimal discriminant of the derived arena's generative elements.**

* the arena, its integer trace and its `±1` orientation are derived from GPN-strong upstream, so
  the discriminant `Δ = t² − 4d` is RET's own — no field, no order, no unit;
* `Δ ≥ 5` for every generative element, with equality exactly at `(1,−1)` and `(3,+1)` — the
  half-return and its square, one object at its two orientation faces;
* the minimum is isolated: the discriminant spectrum is `{5} ∪ [8,∞)`;
* `√5` is that minimal element's branch separation, `(2φ − 1)² = 5`.

`ℚ(√5)` is what this generates; it is an output of the derivation, never an input. -/
theorem minimal_generative_discriminant_is_five :
    (∀ (lam : ℝ) (t d : ℤ), Generative lam t d → 5 ≤ disc t d) ∧
    (∀ (lam : ℝ) (t d : ℤ), Generative lam t d →
        (disc t d = 5 ↔ (t = 1 ∧ d = -1) ∨ (t = 3 ∧ d = 1))) ∧
    (∀ (lam : ℝ) (t d : ℤ), Generative lam t d → disc t d = 5 ∨ 8 ≤ disc t d) ∧
    (Generative phi 1 (-1) ∧ Generative (phi ^ 2) 3 1) ∧
    ((2 * phi - 1) ^ 2 = 5) ∧
    (∀ (lam : ℝ) (t d : ℤ), Generative lam t d → (2 * lam - (t : ℝ)) ^ 2 = (disc t d : ℝ)) :=
  ⟨fun _ _ _ h => generative_disc_ge_five h,
   fun _ _ _ h => disc_eq_five_iff h,
   fun _ _ _ h => disc_gap h,
   ⟨halfReturn_generative, fullReturn_generative⟩,
   sqrt_five_is_minimal_branch_separation,
   fun _ _ _ h => branch_separation_sq_eq_disc h⟩

/-! ## Axiom footprint -/

#print axioms minimal_generative_discriminant_is_five
#print axioms generative_disc_ge_five
#print axioms disc_eq_five_iff
#print axioms disc_gap
#print axioms branch_separation_sq_eq_disc
#print axioms sqrt_five_is_minimal_branch_separation
#print axioms halfReturn_generative

end RET.Convergence.MinimalGenerativeDiscriminantIsFive
