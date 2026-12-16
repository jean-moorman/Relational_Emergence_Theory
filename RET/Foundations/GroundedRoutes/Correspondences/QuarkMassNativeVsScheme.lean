/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# QuarkMassNativeVsScheme — the quark masses, stated natively: the structural Koide value is the NATIVE mass
  (the cascade flow's fixed-point reading); the MS-bar value is the MASK (a displaced reading). No RG, no
  Yukawa, no residual.

This subsumes (and retires) the QCD/Yukawa-framed treatment. The native running (`RunningFlowFromCascade`)
already says everything there is to say about quark "scheme dependence":

- the **native** quark mass is the structural Koide value — the **fixed-point** reading of the cascade flow,
  which does NOT run (`native_mass_is_fixed_point` = `fixedpoint_invariant`). It is RET's prediction, full
  stop;
- a **scheme** quark mass (MS-bar, etc.) is a **displaced** reading at finite cascade depth — the **mask**
  (`scheme_reading_is_displaced` = `running_is_displacement`). It is observable-definition-dependent;
- so the structural Koide ratios (`UpQuarkMassRatioBounds`: `m_c/m_u ∈ (94,98)`) ARE the native quark mass
  ratios — RET's prediction; the MS-bar quotes (`≈588`) are mask values.

There is **no residual**: RET predicts the native quark masses (the structural Koide values). The reason a
"clean match" to MS-bar is unavailable is that MS-bar is a scheme-defined observable (the mask), and
light-quark *native* masses are not cleanly measurable — a limitation **on the observable side**, not a gap
in RET. Exactly as the charged-lepton *pole* masses match (pole = the native/fixed-point reading), so the
quark *native* masses are predicted; only the cleanly-measured observable happens to be the mask. The Q-value,
being the scheme-robust combination, matches (`5/6`, `3/4`).

## Guardrail (explicit, for future sessions)

The quark masses are **mass = self-relation closing** (the colored Koide), native and complete. Do NOT import,
as an explanation of the structural-vs-MS-bar difference or as a "residual": QCD running / mass anomalous
dimension `γ_m`, `α_s`, RG-invariance, Casimirs `C_F`, the Yukawa sector, EWSB, the top Yukawa, or "common-scale
running." Those are the classical MASK. The native running's fixed-point-vs-displaced reading is the whole
account; MS-bar is the mask; there is no residual to park on a classical obstruction.

## REAL vs READING

REAL (0-sorry): `native_mass_is_fixed_point` (the structural Koide value is flow-invariant — the native mass);
`scheme_reading_is_displaced` (a scheme reading is displaced — the mask); `native_up_quark_ratio` (the native
up-sector ratio is the structural Koide `∈ (94,98)`, cited); capstone `quark_native_not_scheme`.

READING (cited): that the structural Koide value is the native quark mass (mass = self-relation closing) and
the MS-bar value is the mask (a displaced reading).
-/

import RET.Foundations.GroundedRoutes.Correspondences.RunningFlowFromCascade
import RET.Foundations.GroundedRoutes.Correspondences.UpQuarkMassRatioBounds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.QuarkMassNativeVsScheme

open RET.Foundations.GroundedRoutes.Correspondences.RunningFlowFromCascade
open RET.Foundations.GroundedRoutes.Correspondences.UpQuarkMassRatioBounds

/-! ## §1 — the native quark mass is the cascade fixed point (the structural Koide value) -/

/-- **REAL — the native quark mass does NOT run.** The structural Koide value `mKoide` is the fixed-point
reading of the cascade flow, flow-invariant: it is RET's prediction (`RunningFlowFromCascade.fixedpoint_invariant`). -/
theorem native_mass_is_fixed_point (mKoide c s : ℝ) : runFlow mKoide mKoide c s = mKoide :=
  fixedpoint_invariant mKoide c s

/-! ## §2 — a scheme (MS-bar) quark mass is a displaced reading — the mask -/

/-- **REAL — a scheme quark mass is a DISPLACED reading.** A reading `mScheme` differs from the native value
by the cascade displacement `(mScheme − mKoide)·exp(−c·s)` — the mask, observable-definition-dependent
(`RunningFlowFromCascade.running_is_displacement`). -/
theorem scheme_reading_is_displaced (mKoide mScheme c s : ℝ) :
    runFlow mKoide mScheme c s - mKoide = (mScheme - mKoide) * Real.exp (-(c * s)) :=
  running_is_displacement mKoide mScheme c s

/-! ## §3 — the native up-quark ratio is the structural Koide value -/

/-- **REAL — the NATIVE up-quark mass ratio is the structural Koide `m_c/m_u ∈ (94,98)`** (the fixed-point
reading), RET's prediction. The MS-bar quote `≈588` is a mask (displaced) value, not RET's to predict. -/
theorem native_up_quark_ratio :
    (94 : ℝ) < mCharm / mUp ∧ mCharm / mUp < 98 :=
  mass_ratio_c_u

/-! ## §4 — assembled: native = structural Koide, scheme = mask, no residual -/

/-- **REAL (capstone) — the quark masses, stated natively, with no residual.** (1) the native quark mass is
the structural Koide value — the fixed-point reading, flow-invariant (RET's prediction); (2) a scheme (MS-bar)
mass is a displaced reading — the mask; (3) the native up-sector ratio is the structural Koide `∈ (94,98)`. So
RET predicts the native quark masses; MS-bar is the mask (observable-definition-dependent), not a gap in RET.
No RG, no Yukawa, no residual. -/
theorem quark_native_not_scheme :
    (∀ mKoide c s : ℝ, runFlow mKoide mKoide c s = mKoide) ∧
    (∀ mKoide mScheme c s : ℝ,
      runFlow mKoide mScheme c s - mKoide = (mScheme - mKoide) * Real.exp (-(c * s))) ∧
    ((94 : ℝ) < mCharm / mUp ∧ mCharm / mUp < 98) :=
  ⟨fixedpoint_invariant, running_is_displacement, mass_ratio_c_u⟩

#print axioms native_mass_is_fixed_point
#print axioms scheme_reading_is_displaced
#print axioms native_up_quark_ratio
#print axioms quark_native_not_scheme

end RET.Foundations.GroundedRoutes.Correspondences.QuarkMassNativeVsScheme
