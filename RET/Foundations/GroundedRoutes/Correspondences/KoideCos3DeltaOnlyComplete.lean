/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# KoideCos3DeltaOnlyComplete — the phase enters the WHOLE spectrum only via cos(3δ), for ANY amplitude
  (the complete tightening of `KoideClosedPhase`'s derived content; independent of the value of δ)

`KoideClosedPhase` derives (REAL) `amp_product` — that the *product* of the lepton (`√2`) amplitudes is
`−1/2 + (√2/2)cos(3δ)` — and fixes the value `3δ = 2/3` from the native binary phase
(`KoideClosedPhase.closedPhase_eq_binaryPhase`, `TheClosedPhaseIsTheBinaryOverTheTrinarySquared`). This
module tightens the "only via `cos(3δ)`" half, independently of the value: it works the matter-sector self-relation as ONE content
(the three ℤ/3-rotated amplitudes `√m_a = 1 + r·cos(δ+2πa/3)`, the self-relation's `m = (√m)²`), for an
**arbitrary** amplitude `r` (so it covers leptons `r=√2`, the half-integer/neutrino and quark sectors,
all at once), and shows the phase `δ` enters the entire spectrum **only** through the single invariant
`cos(3δ)` — completely, not just in the product:

* `amp_e1` — the first symmetric function `Σ√m = 3` is **δ-independent and r-independent** (forced by
  `z3_cos_sum`: `Σcos = 0`);
* `amp_e2` — the second `Σ_{a<b}√m_a√m_b = 3 − (3/4)r²` is **δ-independent** (forced by `Σ_{a<b}cos·cos =
  −3/4`, from `Σcos=0`, `Σcos²=3/2`);
* `mass_sum` — the masses themselves: `Σm = Σ(√m)² = 3 + (3/2)r²` is **δ-independent** (the power sum is
  too);
* `amp_e3` — the third `∏√m = 1 − (3/4)r² + (r³/4)cos(3δ)` carries the ONLY δ-dependence, **solely via
  `cos(3δ)`** (forced by `cos_z3_product`: `∏cos = cos(3δ)/4`).

So of the three data that fix the amplitudes (`Σ√m`, `Σm`, `∏√m`), **two are entirely δ-independent and
only the product depends on δ — and only through `cos(3δ)`.** Hence (`phase_enters_only_via_cos3delta`)
the whole mass spectrum depends on `δ` only through `cos(3δ)`, for every sector. This is the matter-sector
self-relation's phase content reduced to one number, derived — with no discrete↔spectral match and no
value of `δ`. The specific value of `cos(3δ)` is supplied separately by `KoideClosedPhase.closedPhase`.

## REAL vs READING

REAL (0-sorry): `amp_e1`, `amp_e2`, `amp_e3`, `mass_sum` (the three symmetric functions + the mass power
sum, for arbitrary `r`); `e1_e2_delta_independent` + `e3_depends_only_on_cos3delta` +
`phase_enters_only_via_cos3delta` (the completeness statement); `recovers_amp_product` (`r=√2`
specializes `amp_e3` to the shipped lepton `amp_product`).

Not used here: the value `3δ = 2/3`, which `KoideClosedPhase` proves of its native closed phase
(`closedPhase_eq`). This module only tightens the "only via cos(3δ)" half.
-/

import RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation
import RET.Foundations.GroundedRoutes.Correspondences.KoideClosedPhase

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.KoideCos3DeltaOnlyComplete

open RET.Foundations.GroundedRoutes.Correspondences.KoideZ3Rotation (z3_cos_sum z3_cos_sq_sum)
open RET.Foundations.GroundedRoutes.Correspondences.KoideClosedPhase (cos_z3_product)

/-! ## §0 — the three ℤ/3-rotated amplitudes (one self-relational content) -/

/-- The `a`-th Koide amplitude `√m_a = 1 + r·cos(δ + 2πa/3)` (the self-relation's amplitude at generation
`a`, amplitude `r`). The masses are `m_a = (√m_a)²` (the self-relation `x(x)=x`). -/
noncomputable def amp (r δ θa : ℝ) : ℝ := 1 + r * Real.cos (δ + θa)

/-- The pairwise-cosine sum `Σ_{a<b} cos·cos = −3/4`, from `Σcos=0`, `Σcos²=3/2`. -/
theorem cos_pairs (δ : ℝ) :
    Real.cos δ * Real.cos (δ + 2 * Real.pi / 3)
      + Real.cos (δ + 2 * Real.pi / 3) * Real.cos (δ + 4 * Real.pi / 3)
      + Real.cos δ * Real.cos (δ + 4 * Real.pi / 3) = -(3 / 4) := by
  nlinarith [z3_cos_sum δ, z3_cos_sq_sum δ]

/-! ## §1 — the three elementary symmetric functions of the amplitudes (arbitrary `r`) -/

/-- **REAL — `Σ√m = 3`, δ-INDEPENDENT and r-independent.** The first symmetric function of the
amplitudes is `3` for every phase and amplitude (forced by `Σcos = 0`). -/
theorem amp_e1 (r δ : ℝ) :
    amp r δ 0 + amp r δ (2 * Real.pi / 3) + amp r δ (4 * Real.pi / 3) = 3 := by
  unfold amp
  have h := z3_cos_sum δ
  simp only [add_zero] at *
  linear_combination r * h

/-- **REAL — `Σ_{a<b}√m_a√m_b = 3 − (3/4)r²`, δ-INDEPENDENT.** The second symmetric function carries no
phase dependence at all. -/
theorem amp_e2 (r δ : ℝ) :
    amp r δ 0 * amp r δ (2 * Real.pi / 3)
      + amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
      + amp r δ 0 * amp r δ (4 * Real.pi / 3)
    = 3 - (3 / 4) * r ^ 2 := by
  unfold amp
  have hs := z3_cos_sum δ
  have hp := cos_pairs δ
  simp only [add_zero] at *
  linear_combination (2 * r) * hs + r ^ 2 * hp

/-- **REAL — `∏√m = 1 − (3/4)r² + (r³/4)cos(3δ)`: the ONLY phase dependence, solely via `cos(3δ)`.** The
third symmetric function is the unique place `δ` enters, and it enters only through `cos(3δ)`. -/
theorem amp_e3 (r δ : ℝ) :
    amp r δ 0 * amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
    = 1 - (3 / 4) * r ^ 2 + (r ^ 3 / 4) * Real.cos (3 * δ) := by
  unfold amp
  have hs := z3_cos_sum δ
  have hp := cos_pairs δ
  have hprod := cos_z3_product δ
  simp only [add_zero] at *
  linear_combination r * hs + r ^ 2 * hp + r ^ 3 * hprod

/-- **REAL — `Σm = 3 + (3/2)r²`, δ-INDEPENDENT.** The masses `m_a = (√m_a)²`; their sum carries no phase
dependence (the power sum `e1² − 2e2`). -/
theorem mass_sum (r δ : ℝ) :
    amp r δ 0 ^ 2 + amp r δ (2 * Real.pi / 3) ^ 2 + amp r δ (4 * Real.pi / 3) ^ 2
    = 3 + (3 / 2) * r ^ 2 := by
  unfold amp
  have hs := z3_cos_sum δ
  have hsq := z3_cos_sq_sum δ
  simp only [add_zero] at *
  linear_combination (2 * r) * hs + r ^ 2 * hsq

/-! ## §2 — completeness: the phase enters only via `cos(3δ)` -/

/-- **REAL — `Σ√m` and `Σ_{a<b}` are phase-INDEPENDENT.** For any two phases with the same amplitude, the
first two symmetric functions agree (they don't see `δ` at all). -/
theorem e1_e2_delta_independent (r δ δ' : ℝ) :
    (amp r δ 0 + amp r δ (2 * Real.pi / 3) + amp r δ (4 * Real.pi / 3)
      = amp r δ' 0 + amp r δ' (2 * Real.pi / 3) + amp r δ' (4 * Real.pi / 3)) ∧
    (amp r δ 0 * amp r δ (2 * Real.pi / 3) + amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
        + amp r δ 0 * amp r δ (4 * Real.pi / 3)
      = amp r δ' 0 * amp r δ' (2 * Real.pi / 3) + amp r δ' (2 * Real.pi / 3) * amp r δ' (4 * Real.pi / 3)
        + amp r δ' 0 * amp r δ' (4 * Real.pi / 3)) :=
  ⟨by rw [amp_e1, amp_e1], by rw [amp_e2, amp_e2]⟩

/-- **REAL — `∏√m` depends on `δ` ONLY through `cos(3δ)`.** If two phases have equal `cos(3δ)`, the
product (hence the only phase-carrying datum) agrees. -/
theorem e3_depends_only_on_cos3delta (r δ δ' : ℝ) (h : Real.cos (3 * δ) = Real.cos (3 * δ')) :
    amp r δ 0 * amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
    = amp r δ' 0 * amp r δ' (2 * Real.pi / 3) * amp r δ' (4 * Real.pi / 3) := by
  rw [amp_e3, amp_e3, h]

/-- **REAL (capstone) — the whole spectrum depends on `δ` only via `cos(3δ)`.** If `cos(3δ) = cos(3δ')`
then all three amplitude symmetric functions (and so the masses, their sum, their product) agree: the
phase enters the matter-sector self-relation solely through `cos(3δ)`, for any amplitude `r`. Derived —
no value of `δ` used, no discrete↔spectral match. -/
theorem phase_enters_only_via_cos3delta (r δ δ' : ℝ) (h : Real.cos (3 * δ) = Real.cos (3 * δ')) :
    (amp r δ 0 + amp r δ (2 * Real.pi / 3) + amp r δ (4 * Real.pi / 3)
      = amp r δ' 0 + amp r δ' (2 * Real.pi / 3) + amp r δ' (4 * Real.pi / 3)) ∧
    (amp r δ 0 * amp r δ (2 * Real.pi / 3) + amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
        + amp r δ 0 * amp r δ (4 * Real.pi / 3)
      = amp r δ' 0 * amp r δ' (2 * Real.pi / 3) + amp r δ' (2 * Real.pi / 3) * amp r δ' (4 * Real.pi / 3)
        + amp r δ' 0 * amp r δ' (4 * Real.pi / 3)) ∧
    (amp r δ 0 * amp r δ (2 * Real.pi / 3) * amp r δ (4 * Real.pi / 3)
      = amp r δ' 0 * amp r δ' (2 * Real.pi / 3) * amp r δ' (4 * Real.pi / 3)) :=
  ⟨(e1_e2_delta_independent r δ δ').1, (e1_e2_delta_independent r δ δ').2,
   e3_depends_only_on_cos3delta r δ δ' h⟩

/-! ## §3 — consistency: `r=√2` recovers the shipped lepton `amp_product` -/

/-- **REAL — at `r = √2` (the lepton sector) the general `amp_e3` is the shipped `amp_product`.**
`1 − (3/4)·2 + (2√2/4)cos(3δ) = −1/2 + (√2/2)cos(3δ)`. -/
theorem recovers_amp_product (δ : ℝ) :
    amp (Real.sqrt 2) δ 0 * amp (Real.sqrt 2) δ (2 * Real.pi / 3) * amp (Real.sqrt 2) δ (4 * Real.pi / 3)
    = -(1 / 2) + Real.sqrt 2 / 2 * Real.cos (3 * δ) := by
  rw [amp_e3]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    rw [this, h2]
  rw [h2, h3]; ring

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** For an ARBITRARY amplitude `r`, the three symmetric functions of the
   ℤ/3-rotated amplitudes are `amp_e1 = 3` (δ-, r-independent), `amp_e2 = 3 − (3/4)r²` (δ-independent),
   `amp_e3 = 1 − (3/4)r² + (r³/4)cos(3δ)` (only δ-dependence, via cos(3δ)); `mass_sum = 3 + (3/2)r²`
   (δ-independent). Forced by the shipped ℤ/3 identities (`z3_cos_sum`, `z3_cos_sq_sum`,
   `cos_z3_product`) via `linear_combination`. The completeness capstone
   `phase_enters_only_via_cos3delta` shows the whole spectrum depends on `δ` only through `cos(3δ)`, for
   every sector; `recovers_amp_product` checks `r=√2` reproduces the shipped lepton product.

2. **What this tightens (the native side).** `KoideClosedPhase` had the *product* depend on `cos(3δ)`;
   here ALL of the matter-sector self-relation's symmetric data is pinned: two functions entirely
   phase-independent, the third solely `cos(3δ)`, for any amplitude — so the neutrino/half-integer and
   quark sectors are covered by the one derivation. One self-relational content; no discrete↔spectral
   match; the value `3δ = 2/3` is `KoideClosedPhase`'s (a separate matter).

3. **Scope.** 0-sorry; the value of `cos(3δ)` is not computed here.
   Authored in `Correspondences`; 0-new-axiom; NO `native_decide`.
-/

#print axioms amp_e1
#print axioms amp_e2
#print axioms amp_e3
#print axioms mass_sum
#print axioms phase_enters_only_via_cos3delta
#print axioms recovers_amp_product

end RET.Foundations.GroundedRoutes.Correspondences.KoideCos3DeltaOnlyComplete
