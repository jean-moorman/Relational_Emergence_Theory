/-
Copyright (c) 2026 RET program. GPL-3.0.

# GLTwoZMinimalGenerativeMultiplier — `φ` is the minimal generative multiplier in the
  DERIVED arena `GL₂(ℤ)`; `φ²` is the minimum only after an underived narrowing to `SL₂`

`GenerativeLinearityForcing` derives, from GPN-strong, that the generative dynamics is linear
and lattice-preserving — hence a toral automorphism, i.e. an element of **`GL₂(ℤ)`**. Its own
docstring then takes one further step, *"det=+1 ⇒ `SL₂(ℤ)`"*, which is not derived: nothing in
the forcing chain selects `det = +1` at the **generator**. `OrientationBinaryAndSystoleDoubling`
shows `det = +1` is what the *closure* selects — it arises as the square of the half-return, whose
own orientation is `det = −1 = e^{iπ}`.

This module computes the minimality over the arena that is actually derived.

## The two sectors

`GL₂(ℤ)` has `det ∈ {±1}` (the units of `ℤ`), so a generative (hyperbolic, spectral radius
`λ > 1`) element satisfies `λ² − tλ + d = 0` with `t : ℤ` and `d = ±1`:

  * **`d = +1` (reciprocal / Salem sector).** The conjugate is `1/λ`, so `t = λ + 1/λ > 2`; `t`
    integral forces `t ≥ 3` and hence `λ ≥ φ²` (`GenerativeRateMinimality.eigenvalue_ge_phiSq`,
    generalized by `SalemSystoleMinimalityTemplate`). This is the sector the substrate's existing
    minimality modules live in.
  * **`d = −1` (the half-turn sector).** The conjugate is `−1/λ`, so `t = λ − 1/λ`; `t = 0` forces
    `λ = 1` (non-generative, `trace_zero_forces_non_generative`), so `t ≥ 1` and hence `λ ≥ φ`.

**The minimum over the derived arena is `φ`** (`gl2z_minimal_generative_multiplier`), attained in
the `det = −1` sector at `|t| = 1` — the half-return. The `SL₂` narrowing raises the minimum from
`φ` to `φ²` (`sl2_narrowing_raises_minimum`), which is exactly the orientation closure: `φ² = φ`
squared, `trace 3 = 1² − 2·(−1)`, same discriminant `5`
(`EulerFormulaReturnAndDiscriminant.squared_sector_same_discriminant`).

So `φ` is not the minimum *of a sector we narrowed to*; it is the minimum of the arena GPN-strong
actually forces, and `φ²` — the systole's multiplier — is its closure.

## Verification

0-sorry, standard trio, no `native_decide`.

`φ` is the minimum of the arena GPN-strong forces, attained at `(t,d) = (1,−1)`; `φ²` is that same
element closed. `SalemSystoleMinimalityTemplate`'s higher cascade levels (McMullen's Coxeter traces,
Lehmer) are a separate track and are unaffected.
-/

import RET.Convergence.EulerFormulaReturnAndDiscriminant
import RET.Convergence.GenerativeRateMinimality
import Mathlib.Tactic

namespace RET.Convergence.GLTwoZMinimalGenerativeMultiplier

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — The arena: `det` is a unit of `ℤ`, hence `±1` -/

/-- **`GL₂(ℤ)` has `det = ±1`.** The determinant of a lattice automorphism is a unit of
`ℤ`. This is the whole of the orientation freedom the derived arena carries. -/
theorem det_unit_two_valued (d : ℤ) (hd : IsUnit d) : d = 1 ∨ d = -1 :=
  Int.isUnit_iff.mp hd

/-! ## §2 — `ψ < 0`: the half-return reverses the contracting direction -/

/-- **the conjugate branch is NEGATIVE.** `ψ = (1−√5)/2 < 0`: the half-return's second
branch points the other way. This is the mirrored landing, as a sign rather than as prose —
`det = −1` reverses the contracting eigendirection, while the full return (`ψ² > 0`) does not. -/
theorem psi_neg : psi < 0 := by
  unfold psi
  have h : (2 : ℝ) < Real.sqrt 5 := by
    have : Real.sqrt 4 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at this
  linarith

/-- **the full return does NOT reverse it**: `ψ² > 0`. The mirror is undone by squaring. -/
theorem psi_sq_pos : 0 < psi ^ 2 := by
  have := psi_neg; nlinarith [this]

/-! ## §3 — The half-turn sector (`d = −1`) -/

/-- **trace `0` is non-generative in the half-turn sector.** If `λ² − 0·λ − 1 = 0` with
`λ > 0` then `λ = 1`: an involution, spectral radius `1`, entropy `0`. So a generative element
has `t ≠ 0`. -/
theorem trace_zero_forces_non_generative (lam : ℝ) (hpos : 0 < lam)
    (hchar : lam ^ 2 - (0 : ℝ) * lam - 1 = 0) : lam = 1 := by
  have h : lam ^ 2 = 1 := by linarith
  nlinarith [h, hpos]

/-- **a generative element of the half-turn sector has trace `≥ 1`.** If `t ≤ 0` then
`λ² = tλ + 1 ≤ 1`, contradicting `λ > 1`. -/
theorem halfTurn_sector_trace_pos (lam : ℝ) (t : ℤ) (hlam : 1 < lam)
    (hchar : lam ^ 2 - (t : ℝ) * lam - 1 = 0) : 1 ≤ t := by
  by_contra hcon
  push_neg at hcon
  have ht0 : (t : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp (by omega : t < 0 + 1)
  nlinarith [hchar, hlam]

/-- **the half-turn sector's minimum is `φ`.** Any generative element with `det = −1` has
spectral radius at least `φ`. The proof is the factorization
`(λ − φ)(λ − ψ) = λ² − λ − 1 ≥ 0` with `λ − ψ > 0`. -/
theorem halfTurn_sector_ge_phi (lam : ℝ) (t : ℤ) (hlam : 1 < lam)
    (hchar : lam ^ 2 - (t : ℝ) * lam - 1 = 0) : phi ≤ lam := by
  have ht1 : 1 ≤ t := halfTurn_sector_trace_pos lam t hlam hchar
  have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
  -- λ² = tλ + 1 ≥ λ + 1
  have hge : lam ^ 2 - lam - 1 ≥ 0 := by nlinarith [hchar, hlam, ht1']
  -- (λ − φ)(λ − ψ) = λ² − λ − 1
  have hfac : (lam - phi) * (lam - psi) = lam ^ 2 - lam - 1 := by
    have h1 := phi_add_psi
    have h2 := phi_mul_psi
    nlinarith [h1, h2]
  have hpsi : lam - psi > 0 := by have := psi_neg; linarith
  nlinarith [hfac, hge, hpsi]

/-! ## §4 — The reciprocal sector (`d = +1`) -/

/-- **the reciprocal sector's minimum is `φ²`.** With `det = +1` the trace is
`λ + 1/λ > 2`, integral, hence `≥ 3`; then `GenerativeRateMinimality.eigenvalue_ge_phiSq`. -/
theorem reciprocal_sector_ge_phiSq (lam : ℝ) (t : ℤ) (hlam : 1 < lam)
    (hchar : lam ^ 2 - (t : ℝ) * lam + 1 = 0) : phi ^ 2 ≤ lam := by
  have hlam0 : (0 : ℝ) < lam := by linarith
  -- t = λ + 1/λ > 2
  have ht2 : (2 : ℝ) < (t : ℝ) := by
    have hid : (t : ℝ) * lam = lam ^ 2 + 1 := by linarith
    nlinarith [hid, hlam, hlam0]
  have ht3 : (3 : ℤ) ≤ t := by
    have : (2 : ℤ) < t := by exact_mod_cast ht2
    omega
  have ht3' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  exact GenerativeRateMinimality.eigenvalue_ge_phiSq lam (t : ℝ) ht3' hlam (by linarith [hchar])

/-! ## §5 — The minimum over the derived arena -/

/-- **`φ` is the minimal generative multiplier over `GL₂(ℤ)`.** For any orientation
`d = ±1` and integral trace `t`, a generative (`λ > 1`) element has spectral radius at least `φ`.
The bound is `φ` in the half-turn sector and the strictly larger `φ²` in the reciprocal sector. -/
theorem gl2z_minimal_generative_multiplier (lam : ℝ) (t d : ℤ) (hd : d = 1 ∨ d = -1)
    (hlam : 1 < lam) (hchar : lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0) : phi ≤ lam := by
  rcases hd with h | h
  · subst h
    have h1 : lam ^ 2 - (t : ℝ) * lam + 1 = 0 := by push_cast at hchar ⊢; linarith
    have := reciprocal_sector_ge_phiSq lam t hlam h1
    nlinarith [one_lt_phi, this]
  · subst h
    have h1 : lam ^ 2 - (t : ℝ) * lam - 1 = 0 := by push_cast at hchar ⊢; linarith
    exact halfTurn_sector_ge_phi lam t hlam h1

/-- **the bound is ATTAINED, at the half-return.** `φ` itself solves the `(t,d) = (1,−1)`
characteristic equation, so `φ` is the minimum, not merely a lower bound. -/
theorem phi_attained_at_halfReturn : phi ^ 2 - (1 : ℝ) * phi - 1 = 0 := by
  have := phi_sq; linarith

/-- **the `SL₂` narrowing raises the minimum from `φ` to `φ²`.** `φ` is generative and
sits in `GL₂(ℤ)`, but `φ < φ²`: restricting to `det = +1` at the generator discards the true
minimum. The discarded element is exactly the half-return. -/
theorem sl2_narrowing_raises_minimum : phi < phi ^ 2 := by
  nlinarith [one_lt_phi]

/-! ## §6 — Capstone -/

/-- **`φ` is the minimum over the derived arena; `φ²` is its orientation closure.**

* `GL₂(ℤ)` carries `det = ±1` — the whole orientation freedom;
* in the reciprocal sector (`det = +1`) the minimum is `φ²`; in the half-turn sector
  (`det = −1`) it is `φ`, and `trace 0` there is non-generative;
* so the minimum over the arena GPN-strong forces is `φ`, attained at `(t,d) = (1,−1)`;
* the `SL₂` narrowing raises it to `φ²` — which is that same element, closed. -/
theorem gl2z_minimal_generative_capstone :
    (∀ d : ℤ, IsUnit d → d = 1 ∨ d = -1) ∧
    (∀ lam : ℝ, ∀ t : ℤ, 1 < lam → lam ^ 2 - (t : ℝ) * lam - 1 = 0 → phi ≤ lam) ∧
    (∀ lam : ℝ, ∀ t : ℤ, 1 < lam → lam ^ 2 - (t : ℝ) * lam + 1 = 0 → phi ^ 2 ≤ lam) ∧
    (∀ lam : ℝ, ∀ t d : ℤ, (d = 1 ∨ d = -1) → 1 < lam →
        lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0 → phi ≤ lam) ∧
    (phi ^ 2 - (1 : ℝ) * phi - 1 = 0) ∧
    (phi < phi ^ 2) ∧
    (psi < 0 ∧ 0 < psi ^ 2) :=
  ⟨det_unit_two_valued, halfTurn_sector_ge_phi, reciprocal_sector_ge_phiSq,
   gl2z_minimal_generative_multiplier, phi_attained_at_halfReturn, sl2_narrowing_raises_minimum,
   ⟨psi_neg, psi_sq_pos⟩⟩

/-! ## Axiom footprint -/

#print axioms gl2z_minimal_generative_capstone
#print axioms gl2z_minimal_generative_multiplier
#print axioms halfTurn_sector_ge_phi
#print axioms reciprocal_sector_ge_phiSq
#print axioms trace_zero_forces_non_generative
#print axioms phi_attained_at_halfReturn
#print axioms psi_neg

end RET.Convergence.GLTwoZMinimalGenerativeMultiplier
