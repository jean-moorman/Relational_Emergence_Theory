/-
Copyright (c) 2026 RET program. GPL-3.0.

# HopfVibrationAssignmentClosure — the fermion sector assignment (charge-component `d` ↔ split-index
  `j`) FULLY FORCED by the canonical Hopf vibration (the Reeb flow's dynamical vs static components)

The Koide sector data collapses to one integer `j ∈ {0,1,2,3}` (`k = (3+j)/2`, `Q = (7+j)/12`,
`ModeCountFromEtaLift`). Two quantum numbers label the four fermion types — the charge-component
`d` (charge `= d/3`, `HopfChargeColorMode`) and the split-index `j` — and they order DIFFERENTLY
(a 3-cycle fixing the neutrino). This module forces the whole assignment, and hence the permutation,
from the **canonical Hopf vibration**: the Reeb flow of the η Hopf fibration `S¹ → S³ → S²`.

## The forcing (one formula)

The Reeb flow acts on the four components of the η fibration:

  * **null** (dim 0) — the degenerate point: STATIC;
  * **fiber `S¹`** (dim 1) — the ORBIT the flow rotates: DYNAMICAL;
  * **base `S²`** (dim 2) — the orbit-SPACE it projects to: DYNAMICAL;
  * **total `S³`** (dim 3) — the undifferentiated whole: STATIC.

Three ingredients, each Reeb/Hopf-native:

1. `d` = component dimension; **colored ⟺ dynamical ⟺ `d ∈ {1,2}`** (the flow's fiber/base, not the
   static ends); charge `= d/3` (`HopfChargeColorMode.chargeOfComponent`).
2. **color half-modes = dimension** (derived, not fit): the shipped increment `(3/2)|Q| = (3/2)(d/3)
   = d/2` in `k` is exactly `d` half-modes (`1/2` each) — and only if dynamical.
3. **massive democratic singlet = [non-empty]**: absent only at the null point (the bare η-floor
   `k = 3/2`), present elsewhere (`+1/2`, the equipartition base `k = 2`).

Assembled: **`j = [non-empty] + [dynamical]·d`**, `k = (3+j)/2`, `Q = (7+j)/12`. This COMPUTES the whole
`{charge, j, colored, k, Q}` table with no per-sector input, and yields:

  * **colored ⟺ `k > 2`** — the equipartition ceiling: static/η content caps at the base `k=2`; only
    the Reeb-dynamical color mode exceeds it (`colored_iff_k_gt_two`);
  * **the `d ↔ j` 3-cycle fixing the null/neutrino** — `d` orders by dimension `{0,1,2,3}` while `j`
    stacks colorless-below-colored, so the middle-dimension colored (`d∈{1,2}`) sit at the top split
    indices (`j∈{2,3}`) and the extremal colorless (`d∈{0,3}`) at the bottom (`j∈{0,1}`)
    (`dim_j_permutation`).

Coherence (that the closure is real): `fiber + base = total` (`1+2=3`) ⟹ the two quark charges sum to
the lepton charge (`1/3 + 2/3 = 1`) AND their color half-modes sum to the total dimension (`1+2=3`).
**Color is the Reeb flow differentiating the undifferentiated total `S³` into orbit ⊕ orbit-space**;
the colorless sectors are the empty point and the whole-before-differentiation.

## REAL vs READING

REAL (0-sorry, no `native_decide`): all the arithmetic — `j_values`, `k_values`, `Q_values`,
`charge_values`, `colored_iff_k_gt_two`, `dim_j_permutation`, `differentiation_coherence`,
`charge_matches_shipped`, `assignment_closure`. These are exact facts about the dimensions `{0,1,2,3}`,
the formula `j = [non-empty] + [dynamical]·d`, and `k=(3+j)/2`, `Q=(7+j)/12`.

READING (the RET identifications, not Lean claims): that the four components ARE {ν, up, down, charged
lepton}; that **colored = Reeb-dynamical** (fiber/base) and colorless = static (null/total); that the
color half-modes ARE the dynamical dimension; that the massive singlet is the non-empty content. These
are the canonical-Hopf-vibration content; the arithmetic is the skeleton.
-/

import RET.Foundations.GroundedRoutes.Correspondences.HopfChargeColorMode
import Mathlib.Tactic

set_option linter.unusedVariables false

open RET.Foundations.GroundedRoutes.Correspondences

namespace RET.Convergence.HopfVibrationAssignmentClosure

/-- The four components of the η Hopf fibration `S¹ → S³ → S²`. -/
inductive Component
  | null | fiber | base | total
  deriving DecidableEq, Repr

open Component

/-- The **dimension** `d` of each component = the charge quantum: null 0, fiber 1, base 2, total 3. -/
def dim : Component → ℕ
  | null => 0 | fiber => 1 | base => 2 | total => 3

/-- **Dynamical** ⟺ the Reeb flow acts on it: it ROTATES the fiber (the orbit) and PROJECTS to the base
(the orbit-space). The null point and the undifferentiated total `S³` are the STATIC ends. -/
def dynamical : Component → Bool
  | fiber => true | base => true | _ => false

/-- **Colored** = dynamical (the Reeb-differentiated fiber/base); colorless = static (null/total). -/
def colored : Component → Bool := dynamical

/-- The massive democratic singlet is present iff the component is NON-EMPTY (not the null point). -/
def hasSinglet : Component → Bool
  | null => false | _ => true

/-- The color content in **half-modes** = the component's dimension IF dynamical, else 0. (Derived: the
shipped color increment `(3/2)|Q| = (3/2)(dim/3) = dim/2` in `k` is `dim` half-modes, only when
dynamical.) -/
def colorHalfModes : Component → ℕ
  | c => if dynamical c then dim c else 0

/-- The **split index** `j` (degeneracy-breaking depth): one increment for the massive singlet, plus
the color half-modes. `j = [hasSinglet] + colorHalfModes`. -/
def j : Component → ℕ
  | c => (if hasSinglet c then 1 else 0) + colorHalfModes c

/-- The **mode count** `k = (3 + j)/2` (the bare η-lift floor `3/2` plus `j` half-steps). -/
def k : Component → ℚ := fun c => (3 + (j c : ℚ)) / 2

/-- The **Koide ratio** `Q = (2 + k)/6 = (7 + j)/12`. -/
def Q : Component → ℚ := fun c => (2 + k c) / 6

/-- The **electric charge** `= dim/3` (the η Hopf-component fraction, `HopfChargeColorMode`). -/
def charge : Component → ℚ := fun c => (dim c : ℚ) / 3

/-! ## §1 — the split index and the two orders -/

/-- **REAL — the split index `j = {0,1,2,3}` for {null, total, fiber, base} = {ν, lepton, down, up}.** -/
theorem j_values : j null = 0 ∧ j total = 1 ∧ j fiber = 2 ∧ j base = 3 := by decide

/-- **REAL — the charge quantum `d` (dimension) = {0,3,1,2} for {ν, lepton, down, up}** — a DIFFERENT
order from `j`. -/
theorem dim_values : dim null = 0 ∧ dim total = 3 ∧ dim fiber = 1 ∧ dim base = 2 := by decide

/-! ## §2 — colored ⟺ k > 2 (the equipartition ceiling) -/

/-- **REAL — colored ⟺ `k > 2`.** The static/η content caps at the equipartition base `k = 2`; only the
Reeb-DYNAMICAL color mode (the octonion generative break) exceeds it. -/
theorem colored_iff_k_gt_two : ∀ c, colored c = true ↔ 2 < k c := by
  intro c
  cases c <;>
    simp [colored, dynamical, k, j, hasSinglet, colorHalfModes, dim] <;> norm_num

/-! ## §3 — the mode counts, Koide ratios, and charges -/

/-- **REAL — the mode counts `{3/2, 2, 5/2, 3}`.** -/
theorem k_values : k null = 3/2 ∧ k total = 2 ∧ k fiber = 5/2 ∧ k base = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [k, j, hasSinglet, colorHalfModes, dynamical, dim] <;> norm_num

/-- **REAL — the Koide ratios `(7+j)/12 = {7/12, 2/3, 3/4, 5/6}`.** -/
theorem Q_values : Q null = 7/12 ∧ Q total = 2/3 ∧ Q fiber = 3/4 ∧ Q base = 5/6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Q, k, j, hasSinglet, colorHalfModes, dynamical, dim] <;> norm_num

/-- **REAL — the charges = the SM values `{0, 1/3, 2/3, 1} = {0,1,2,3}/3`.** -/
theorem charge_values :
    charge null = 0 ∧ charge fiber = 1/3 ∧ charge base = 2/3 ∧ charge total = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [charge, dim]

/-! ## §4 — the d ↔ j permutation (the 3-cycle fixing the neutrino) -/

/-- **REAL — the `d ↔ j` permutation is the 3-cycle `(1 2 3)` fixing `0`.** As `(dimension, split
index)` pairs: null `(0,0)` (fixed origin — the neutrino), fiber `(1,2)`, base `(2,3)`, total `(3,1)`.
The static-colorless ends `d∈{0,3}` land at the bottom split indices `j∈{0,1}`; the middle-dimension
Reeb-dynamical colored `d∈{1,2}` land at the top `j∈{2,3}`. The permutation IS the difference between
the STATIC dimension order and the DYNAMICAL colorless-below-colored split order. -/
theorem dim_j_permutation :
    (dim null, j null) = (0, 0) ∧ (dim fiber, j fiber) = (1, 2) ∧
    (dim base, j base) = (2, 3) ∧ (dim total, j total) = (3, 1) := by decide

/-! ## §5 — coherence (fiber + base = total) and the shipped-charge bridge -/

/-- **REAL — coherence: `fiber + base = total` (`1+2=3`).** The two colored quarks' dimensions sum to
the colorless lepton's, so their charges sum to the lepton charge (`1/3 + 2/3 = 1`) and their color
half-modes sum to the total dimension (`1 + 2 = 3`). Color is the Reeb differentiation of the
undifferentiated total. -/
theorem differentiation_coherence :
    dim fiber + dim base = dim total ∧
    charge fiber + charge base = charge total ∧
    colorHalfModes fiber + colorHalfModes base = dim total := by
  refine ⟨by decide, ?_, by decide⟩
  norm_num [charge, dim]

/-- **REAL — the charge reuses the shipped η Hopf-component fraction.** `charge = chargeOfComponent`
(both `dim/totalDim = dim/3`), tying this closure to `HopfChargeColorMode.fermion_charges_are_hopf_fractions`. -/
theorem charge_matches_shipped :
    charge fiber = HopfChargeColorMode.chargeOfComponent HopfChargeColorMode.fiberDim ∧
    charge base = HopfChargeColorMode.chargeOfComponent HopfChargeColorMode.baseDim := by
  constructor <;>
    simp [charge, dim, HopfChargeColorMode.chargeOfComponent, HopfChargeColorMode.fiberDim,
      HopfChargeColorMode.baseDim, HopfChargeColorMode.totalDim]

/-! ## §6 — capstone -/

/-- **REAL (capstone) — the full sector assignment is forced by one formula.** From the η Hopf
components (dimensions `{0,1,2,3}`), the Reeb-dynamical dichotomy (colored ⟺ fiber/base), and
`j = [hasSinglet] + [dynamical]·dim`, the entire `{charge d, split j, colored, k, Q}` table is
determined with NO per-sector input: the split indices `j = {0,1,2,3}`, the `d↔j` 3-cycle fixing the
neutrino, colored ⟺ `k > 2`, and the Koide ratios `{7/12, 2/3, 3/4, 5/6}`. -/
theorem assignment_closure :
    (j null = 0 ∧ j total = 1 ∧ j fiber = 2 ∧ j base = 3) ∧
    (∀ c, colored c = true ↔ 2 < k c) ∧
    ((dim null, j null) = (0, 0) ∧ (dim fiber, j fiber) = (1, 2) ∧
      (dim base, j base) = (2, 3) ∧ (dim total, j total) = (3, 1)) ∧
    (Q null = 7/12 ∧ Q total = 2/3 ∧ Q fiber = 3/4 ∧ Q base = 5/6) :=
  ⟨j_values, colored_iff_k_gt_two, dim_j_permutation, Q_values⟩

#print axioms colored_iff_k_gt_two
#print axioms dim_j_permutation
#print axioms differentiation_coherence
#print axioms assignment_closure

end RET.Convergence.HopfVibrationAssignmentClosure
