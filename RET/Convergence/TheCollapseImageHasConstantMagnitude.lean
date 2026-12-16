/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCollapseImageHasConstantMagnitude — read through the bridge, the return's collapse sends every
  content to the SAME magnitude: the generation presentation `φ`, times a winding of modulus one.
  So the image carries no magnitude of its own, and the whole of its variation is the count.

## What this says

The collapse annihilates the measured register and preserves the counted one, and it does so
*exactly*: `GCCSpectralCollapse.gccCollapse_eq_iff_im_eq` makes two contents share an image precisely
when they agree in the count. That settles what the collapse forgets. This module settles what it
*produces*, by reading the image through the bridge — the only finite-exact reading available:

  > `spiralRead (gccCollapse s) = φ · (a winding of modulus one)`

The radial factor is `scaleAddress ½ = φ`, the **generation presentation** of the weld
(`GenerationWeldReflection`), and it is the same for every `s` (`image_magnitude`). Nothing about a
content survives the collapse as magnitude. What distinguishes one image from another is the winding
and nothing else.

Put beside the quotient law, the two make one statement: the image is determined by the count
(`gccCollapse_eq_iff_im_eq`) and has no magnitude of its own (`image_magnitude`). **The collapse's
image is a pure count**, presented at the generation weld.

## Honest scope

F (0-sorry, no `native_decide`): the factorisation of the image through the bridge; the unit modulus
of its winding factor; the constancy of its magnitude at `φ`; that `φ` is the generation presentation
and is distinct from the ambient one; and the assembled statement that the image is determined by the
count while carrying no magnitude.

No domain term occurs in any statement.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheCollapseImageHasConstantMagnitude

open Complex
open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_re gccCollapse_im gccCollapse_as_sum gccCollapse_eq_iff_im_eq)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (spiralRead spiralRead_add spiralRead_ofReal spiralRead_imag_norm)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_half scaleAddress_zero' phi_pos)

/-! ## §1 — the image, factored through the bridge -/

/-- **F — THE FACTORISATION.** Read through the bridge — the finite-exact reading, and the one that
carries both registers — the collapse's image is the scale address of the half-systole times a pure
winding. The radial part does not depend on `s`; the winding carries everything that does. -/
theorem image_factors (s : ℂ) :
    spiralRead (gccCollapse s)
      = ((scaleAddress (1 / 2) : ℝ) : ℂ) * spiralRead (((s.im : ℝ) : ℂ) * Complex.I) := by
  rw [gccCollapse_as_sum, spiralRead_add, spiralRead_ofReal]

/-- **F (re-exported) — the winding factor has modulus one**, so it contributes no magnitude
whatever. -/
theorem the_winding_is_unit_modulus (s : ℂ) :
    ‖spiralRead (((s.im : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  spiralRead_imag_norm s.im

/-! ## §2 — hence the magnitude is constant, and it is the generation presentation -/

/-- **F — THE MAGNITUDE IS `φ`, FOR EVERY CONTENT.** Independent of `s`: the collapse's image sits at
`scaleAddress ½`, which `GenerationWeldReflection` identifies as the generation presentation of the
one weld. Contents are not distinguished by magnitude after the collapse — they are distinguished by
the count alone. -/
theorem image_magnitude (s : ℂ) : ‖spiralRead (gccCollapse s)‖ = phi := by
  rw [image_factors, norm_mul, the_winding_is_unit_modulus, mul_one, Complex.norm_real,
    Real.norm_eq_abs, scaleAddress_half, abs_of_pos phi_pos]

/-- **F — any two images have the same magnitude.** The constancy, stated as the comparison it
licenses. -/
theorem images_are_equimodular (s t : ℂ) :
    ‖spiralRead (gccCollapse s)‖ = ‖spiralRead (gccCollapse t)‖ := by
  rw [image_magnitude, image_magnitude]

/-- **F — and it is the GENERATION presentation, not the ambient one.** The weld's two antipodal
presentations carry `φ` and `1`, and they are distinct; the image sits at the generative one. -/
theorem the_image_is_at_the_generation_presentation :
    scaleAddress (1 / 2) = phi ∧ scaleAddress 0 = 1 ∧ phi ≠ 1 := by
  refine ⟨scaleAddress_half, scaleAddress_zero', ?_⟩
  have := one_lt_phi; linarith

/-! ## §3 — the two halves together: the image is a pure count -/

/-- **F (assembled) — THE COLLAPSE'S IMAGE IS A PURE COUNT.** Two contents have the same image
precisely when they agree in the counted register, and every image has the same magnitude. So the
image retains exactly the count and nothing else — not "mostly the count", and not the count plus a
residue of magnitude. -/
theorem the_image_is_a_pure_count (s t : ℂ) :
    (gccCollapse s = gccCollapse t ↔ s.im = t.im) ∧
    ‖spiralRead (gccCollapse s)‖ = phi ∧
    ‖spiralRead (gccCollapse s)‖ = ‖spiralRead (gccCollapse t)‖ :=
  ⟨gccCollapse_eq_iff_im_eq s t, image_magnitude s, images_are_equimodular s t⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the collapse's image has constant magnitude.**

(i) Read through the bridge, the image factors as `scaleAddress ½` times a winding of modulus one.
(ii) That radial factor is `φ` — the generation presentation of the weld, distinct from the ambient
presentation `1` — and it is the same for every content.
(iii) So any two images are equimodular, and the whole of a content's surviving variation is carried
by the winding.
(iv) With the quotient law — two contents share an image exactly when they agree in the count — the
image retains exactly the count and carries no magnitude of its own. -/
theorem the_collapse_image_has_constant_magnitude :
    (∀ s : ℂ, spiralRead (gccCollapse s)
      = ((scaleAddress (1 / 2) : ℝ) : ℂ) * spiralRead (((s.im : ℝ) : ℂ) * Complex.I)) ∧
    (∀ s : ℂ, ‖spiralRead (((s.im : ℝ) : ℂ) * Complex.I)‖ = 1) ∧
    (∀ s : ℂ, ‖spiralRead (gccCollapse s)‖ = phi) ∧
    (∀ s t : ℂ, ‖spiralRead (gccCollapse s)‖ = ‖spiralRead (gccCollapse t)‖) ∧
    (scaleAddress (1 / 2) = phi ∧ scaleAddress 0 = 1 ∧ phi ≠ 1) ∧
    (∀ s t : ℂ, gccCollapse s = gccCollapse t ↔ s.im = t.im) :=
  ⟨image_factors, the_winding_is_unit_modulus, image_magnitude, images_are_equimodular,
   the_image_is_at_the_generation_presentation, gccCollapse_eq_iff_im_eq⟩

/-! ## Axiom footprint -/

#print axioms image_factors
#print axioms the_winding_is_unit_modulus
#print axioms image_magnitude
#print axioms images_are_equimodular
#print axioms the_image_is_at_the_generation_presentation
#print axioms the_image_is_a_pure_count
#print axioms the_collapse_image_has_constant_magnitude

end RET.Convergence.TheCollapseImageHasConstantMagnitude
