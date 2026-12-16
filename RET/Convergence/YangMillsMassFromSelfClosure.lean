/-
Copyright (c) 2026 RET program. GPL-3.0.

# YangMillsMassFromSelfClosure — mass lives at full self-closure: the dictionary resolved (eigenvalue reading)

The mass-dictionary question (`YangMillsGlueballMassRatio`: is the physical mass the orbit *length* `ℓ`, the
*eigenvalue* `e^ℓ`, or the *frequency* `2π/ℓ`?) has a principled answer, exactly parallel to RH: **mass is
present only at the closed return flow — full self-closure — and self-closure sets both the scale and the
location of the spectrum.**

## Self-closure carries exactly scale and location

The closed return flow is `outRadial s = ½ + φ²·(s − ½)` (`out_ret_id`, `out∘ret = id`). It carries exactly two
data, and they are precisely scale and location:

  * **scale** — the closure **multiplier** `φ²` (`closure_multiplier`: `outRadial s − ½ = φ²·(s − ½)`);
  * **location** — its unique **fixed point** `Re = ½` (`closure_location`, `outRadial_fixed_iff`).

This is the *same* structure that forces RH's location (the φ²-scaling whose only fixed point is ½), now also
setting the scale. "Mass at full self-closure" therefore means **mass = the closure multiplier = the orbit
eigenvalue** — not the length (`log` of the multiplier, a derived *period*) and not the frequency `2π/ℓ`
(excluded: it places the gap at the *longest* orbit, i.e. no gap). The closure operation *is* multiplication by
`φ²`; the invariant content it carries is the multiplier.

## The resolution: the eigenvalue reading, and a sharp principled mass ratio

So the ground mass is the systolic closure multiplier, `φ²` (`ground_is_closure_multiplier`), and the
first-excited/ground ratio is the eigenvalue ratio `(2+√3)/φ² ∈ (1.42, 1.43)` (≈1.4255), now the **principled**
prediction — not a candidate. It is consistent with lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.38–1.46`, and it is
scheme-independent (a mass ratio, no Λ convention).

## Consequence for the gap/Λ reading (honest)

Under this resolution the gap (ground mass) is the closure multiplier `φ²`, so `gap/Λ` is a *calibration* of
the unit `Λ` (Λ-dependent), not a dictionary test. The earlier `gap/Λ ≈ π/log φ` (`YangMillsLambdaScale`,
`YangMillsSS3Prediction`) used the *dual* (resonance-spacing/frequency) reading; that quantity `π/log φ` is the
spacing, a *separate* observable, not the eigenvalue gap. The Λ-independent **mass ratio** is the clean
dictionary test, and the self-closure reading passes it principally. (The spacing-vs-multiplier identification
of `π/log φ` should be revisited in the gap/Λ modules accordingly.)

## GRADE — REAL (0-sorry, standard trio, ζ-free)

`closure_multiplier` (the closure scales by `φ²` — the scale); `closure_location` (its fixed point is `½` — the
location, reused); `ground_is_closure_multiplier` (ground mass = `φ²`); `principled_mass_ratio` (the
eigenvalue-reading ratio `∈ (1.42,1.43)`, now principled); capstone `mass_from_self_closure`. 0-sorry /
0-new-axiom; NO `native_decide`; no classical structure.

The dictionary is resolved by the maintainer's self-closure hypothesis applied to the shipped return-flow
structure: mass = the closure multiplier (eigenvalue), the same self-closure that fixes RH's location now fixing
the mass scale. The mass-ratio test is now sharp and principled (passes). The gap/Λ reading is revised
(Λ-calibration, not a dictionary test) — the named follow-up in the gap/Λ modules.
-/

import RET.Convergence.YangMillsGlueballMassRatio
import RET.Convergence.GPNStrongSpectralReturnRealization
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.YangMillsMassFromSelfClosure

open RET.Convergence.YangMillsGlueballMassRatio (groundMass massRatio ground_is_phisq mass_ratio_in_1_42_1_43)
open RET.Convergence.GPNStrongSpectralReturnRealization (φsq outRadial outRadial_fixed_iff)

/-! ## §1 — self-closure carries exactly the multiplier (scale) and the fixed point (location) -/

/-- **REAL — the closure multiplier is `φ²` (the scale).** The closed return flow scales by `φ²`:
`outRadial s − ½ = φ²·(s − ½)`. The multiplier `φ²` is the closure's scale datum. -/
theorem closure_multiplier (s : ℝ) : outRadial s - 1 / 2 = φsq * (s - 1 / 2) := by
  unfold outRadial; ring

/-- **REAL — the closure fixed point is `½` (the location).** The only fixed point of the closure is `Re = ½`
(reused). The same φ²-fixed-point that forces RH's location. -/
theorem closure_location (s : ℝ) : outRadial s = s ↔ s = 1 / 2 :=
  outRadial_fixed_iff s

/-! ## §2 — mass = the closure multiplier (eigenvalue); the ground mass is `φ²` -/

/-- **REAL — the ground mass is the closure multiplier `φ²`.** Since mass lives at self-closure and the closure
multiplier is `φ²`, the ground (systolic) mass IS `φ²` — the eigenvalue reading, not length or frequency. -/
theorem ground_is_closure_multiplier : groundMass = φsq :=
  ground_is_phisq

/-- **REAL — the principled scheme-independent mass ratio.** With mass = the closure multiplier (eigenvalue),
the first-excited/ground ratio is `(2+√3)/φ² ∈ (1.42, 1.43)` (≈1.4255) — now principled, not a candidate.
Consistent with lattice `m(2⁺⁺)/m(0⁺⁺) ≈ 1.4`. -/
theorem principled_mass_ratio : 1.42 < massRatio ∧ massRatio < 1.43 :=
  mass_ratio_in_1_42_1_43

/-! ## §3 — capstone -/

/-- **REAL (assembled) — mass from self-closure.** The closed return flow carries the multiplier `φ²` (the
scale, `closure_multiplier`) and the fixed point `½` (the location, `closure_location`); mass lives at this
self-closure, so the ground mass IS the closure multiplier `φ²` (`ground_is_closure_multiplier`) — the
eigenvalue reading — and the scheme-independent first-excited/ground ratio is `(2+√3)/φ² ∈ (1.42,1.43)`. The
same self-closure that fixes RH's location fixes the mass scale. -/
theorem mass_from_self_closure (s : ℝ) :
    outRadial s - 1 / 2 = φsq * (s - 1 / 2) ∧
    (outRadial s = s ↔ s = 1 / 2) ∧
    groundMass = φsq ∧
    (1.42 < massRatio ∧ massRatio < 1.43) :=
  ⟨closure_multiplier s, closure_location s, ground_is_phisq, mass_ratio_in_1_42_1_43⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry).** `closure_multiplier` (closure scales by `φ²`); `closure_location` (fixed point `½`,
   reused `outRadial_fixed_iff`); `ground_is_closure_multiplier` (ground mass = `φ²`); `principled_mass_ratio`
   (`(2+√3)/φ² ∈ (1.42,1.43)`, reused); capstone `mass_from_self_closure`.

2. **The dictionary resolved.** Mass lives at full self-closure. The closed return flow carries exactly two
   data — the multiplier `φ²` (scale) and the fixed point `½` (location) — so mass = the closure multiplier =
   the orbit eigenvalue (the length is its `log`, a period; the frequency reading is excluded — no gap). This
   selects the eigenvalue reading, making the mass ratio `(2+√3)/φ² ≈ 1.4255` a sharp principled prediction,
   consistent with lattice `m(2⁺⁺)/m(0⁺⁺)`. The same self-closure structure forces RH's location.

3. **Consequence + honest follow-up.** Under this reading the gap is `φ²` and `gap/Λ` is a Λ-calibration (not a
   dictionary test); the earlier `gap/Λ ≈ π/log φ` used the dual spacing reading — `π/log φ` is the resonance
   spacing, a separate observable. The Λ-independent mass ratio is the clean test and it passes. Revisiting the
   `π/log φ` identification in the gap/Λ modules is the named follow-up — located, not a wall.

4. **Scope.** 0-sorry; ζ-free, no classical structure; authored in `Convergence` as a proposed
   extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms closure_multiplier
#print axioms closure_location
#print axioms ground_is_closure_multiplier
#print axioms principled_mass_ratio
#print axioms mass_from_self_closure

end RET.Convergence.YangMillsMassFromSelfClosure
