/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.MassCosetEInvariantWiring: the mass/lepton cosets ARE the Sylow-3 image face of 𝒟

**Step-back synthesis (2026-06-06).** Two shipped modules name the SAME content with no shared object:

* `MassRatioEInvariantCosets` ships the matter-axis cosets `{ζ₀, ζ₁, ζ₂}` with rational labels
  `{0, 1/3, 2/3}` as a typed enum at structural-shape grade (A029, WS3 §S96 + WS9v2 §65: "Sylow-3 +
  e-invariant substrate");
* `RHEInvariantComparisonMap` / `EInvariantAddCircle` ship the e-invariant comparison map `𝒟` whose
  **image face** is the torsion `ℚ/ℤ ⊂ ℝ/ℤ = U(1)` (Im J, the cyclotomic `{24,240}` labels), with
  `eInvariantLabel_torsion` proving the image labels are killed by their order.

These were only **topically adjacent** — both invoke `{0,1/3,2/3}` and the ν matter-axis — never one
object. This module makes the substrate's own claim **constructive**: the three mass cosets are realized
as the actual points `{0, 1/3, 2/3} ∈ AddCircle (1:ℝ)`, and these are **exactly the order-3 (Sylow-3)
subgroup generated inside ⟨eInvariantLabel ν⟩ = ⟨1/24⟩** — i.e. literal points of the image/torsion face
of `𝒟`. The arithmetic is forced:

  `8 • (1/24) = 1/3`   `16 • (1/24) = 2/3`   `24 • (1/24) ≡ 0`   (in ℝ/ℤ)

so `{ζ₀, ζ₁, ζ₂} = {24, 8, 16} • eInvariantLabel ν`, the Sylow-3 part of the order-24 cyclic group at
the ν-level. The mass cosets are torsion points of the SAME phase circle, killed by their order (3) by
the SAME `AddCircle` mechanism as `eInvariantLabel_torsion`. The two modules now share an object: the
3-torsion subgroup of the e-invariant circle = the image face of `𝒟` at the ν matter-axis.

## REAL vs RESIDUAL — honest scope

REAL (0-sorry, new): the coset realization `massCosetPoint`, its 3-torsion (`massCoset_three_torsion`,
the image-face membership), and the **Sylow-3 generation identity** `massCoset_eq_nsmul_nu_label`
(each coset = an explicit multiple of `eInvariantLabel ν`). This converts the prior topical-adjacency
into a shared-object wiring on the already-0-sorry `𝒟` image face.

 It establishes only that the mass-coset
LABELS live in the image face of `𝒟` as its Sylow-3 torsion — the gluing/locus content, not the
generative magnitude (the SCALE-BRIDGE, which stays open).

## R-α verification: see §R-alpha subsection at module bottom.
-/

import RET.Convergence.RHEInvariantComparisonMap
import RET.Foundations.GroundedRoutes.Correspondences.MassRatioEInvariantCosets
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.MassCosetEInvariantWiring

open RET.Convergence.EInvariantAddCircle
open RET.Foundations.GroundedRoutes.Correspondences.MassRatioEInvariantCosets
open RET.Architecture.HopfTowerDecomposition

/-- The matter-axis mass coset realized as an actual point on the e-invariant circle
`U(1) = ℝ/ℤ`: `ζ₀ ↦ 0`, `ζ₁ ↦ 1/3`, `ζ₂ ↦ 2/3` (numerator / denominator from the shipped enum). -/
noncomputable def massCosetPoint (c : EInvariantCoset) : EInvariantCircle :=
  (((c.labelNumerator : ℝ) / (c.labelDenominator : ℝ)) : AddCircle (1 : ℝ))

/-- **REAL — the mass cosets are 3-torsion (the image/torsion face of `𝒟`).** Each coset is killed by
its order 3, by the SAME `AddCircle` torsion mechanism as `eInvariantLabel_torsion`: the mass-coset
labels live in the torsion `ℚ/ℤ ⊂ U(1)` = Im J side of the e-invariant comparison map. -/
theorem massCoset_three_torsion (c : EInvariantCoset) :
    (3 : ℕ) • massCosetPoint c = (0 : EInvariantCircle) := by
  simp only [massCosetPoint]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff]
  cases c
  · exact ⟨0, by rw [zsmul_eq_mul]; norm_num [EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩
  · exact ⟨1, by rw [zsmul_eq_mul]; norm_num [EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩
  · exact ⟨2, by rw [zsmul_eq_mul]; norm_num [EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩

/-- The Sylow-3 multiple of the ν-level e-invariant label realizing each coset: `ζ₀ ← 24`, `ζ₁ ← 8`,
`ζ₂ ← 16` (so `8 • (1/24) = 1/3`, `16 • (1/24) = 2/3`, `24 • (1/24) ≡ 0`). -/
def sylow3Multiple : EInvariantCoset → ℕ
  | .zeta0 => 24
  | .zeta1 => 8
  | .zeta2 => 16

/-- **REAL — the Sylow-3 generation identity.** Each mass coset is an explicit multiple of the ν-level
e-invariant label `eInvariantLabel ν = 1/24`: the mass cosets `{0, 1/3, 2/3}` are the order-3 subgroup
generated inside the order-24 cyclic group `⟨eInvariantLabel ν⟩ = ⟨1/24⟩` — the Sylow-3 part of Im J at
the ν matter-axis. This is the shared object that ties the matter-cosets module to the `𝒟` image face. -/
theorem massCoset_eq_nsmul_nu_label (c : EInvariantCoset) :
    massCosetPoint c = (sylow3Multiple c) • eInvariantLabel HopfLevel.Nu := by
  simp only [eInvariantLabel, eInvariantOrder_nu, massCosetPoint]
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  cases c
  · exact ⟨-1, by rw [zsmul_eq_mul]; norm_num [sylow3Multiple, EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩
  · exact ⟨0, by rw [zsmul_eq_mul]; norm_num [sylow3Multiple, EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩
  · exact ⟨0, by rw [zsmul_eq_mul]; norm_num [sylow3Multiple, EInvariantCoset.labelNumerator,
      EInvariantCoset.labelDenominator]⟩

/-- **Joint specification.** The three mass cosets are points of the e-invariant circle, all 3-torsion
(image face of `𝒟`), each an explicit Sylow-3 multiple of `eInvariantLabel ν`. One object: the
order-3 subgroup of the ν-level e-invariant label = the matter-axis image face of the discrete-spectral
functor. -/
theorem mass_coset_image_face_joint :
    (∀ c : EInvariantCoset, (3 : ℕ) • massCosetPoint c = 0) ∧
    (∀ c : EInvariantCoset, massCosetPoint c = (sylow3Multiple c) • eInvariantLabel HopfLevel.Nu) ∧
    massCosetPoint .zeta1 = (8 : ℕ) • eInvariantLabel HopfLevel.Nu :=
  ⟨massCoset_three_torsion, massCoset_eq_nsmul_nu_label,
    by rw [massCoset_eq_nsmul_nu_label]; rfl⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `massCosetPoint` (the matter-axis cosets `{0,1/3,2/3}` realized as actual
   points on `AddCircle (1:ℝ)`); `massCoset_three_torsion` (the cosets are 3-torsion = the image/torsion
   `ℚ/ℤ` face of `𝒟`, same `AddCircle` mechanism as `EInvariantAddCircle`/`RHEInvariantComparisonMap`'s
   `eInvariantLabel_torsion`); `massCoset_eq_nsmul_nu_label` (each coset = an explicit Sylow-3 multiple
   `{24,8,16}` of `eInvariantLabel ν = 1/24`, the order-3 subgroup of the order-24 ν-level label).

2. **What this establishes (the synthesis, grounded).** The matter/mass cosets and the e-invariant
   comparison map `𝒟` now share ONE object: the 3-torsion subgroup of the e-invariant circle = the
   Sylow-3 part of Im J at the ν matter-axis. The prior status was topical adjacency (both name
   `{0,1/3,2/3}`); this is a constructive wiring on the already-0-sorry image face. Faithful to the
   substrate's own claim (WS3 §S96 + WS9v2 §65: "Sylow-3 + e-invariant"), made into a theorem.

3. **RESIDUAL (NOT advanced).** No mass-ratio numerical value computed; no coset→lepton assignment
   (that is `LeptonMassOrderingFromCosets`, candidate); A029 closure grade unchanged; the SCALE-BRIDGE
   (coset-label → physical magnitude) untouched and open. This is gluing/locus content, not generative
   magnitude.

4. **0-sorry / 0-new-axiom**: theorems discharge via `AddCircle` torsion lemmas + `norm_num`; no
   framework-internal axioms; no R-α axioms. Audit printed below.
-/

#print axioms massCoset_three_torsion
#print axioms massCoset_eq_nsmul_nu_label

end RET.Convergence.MassCosetEInvariantWiring
