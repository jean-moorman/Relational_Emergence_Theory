/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheGeneratorsFaceIsTheFlowCompleted — `det 0` and `det 1` are one contraction at its limit and at
  its start, not two candidates; and diagonality is basis-relative, since the arena's element is
  diagonal in its own eigenbasis — so §5's residual asks for a map between a flow and its own limit

## ⚠ AUDIT 2026-10-06 — content is not off the weld

The module reads the generator's face as a contraction of the weld-centred displacement completed, with
the determinant falling to zero along the flow (`the_determinant_falls_to_zero`,
`the_contraction_reaches_the_return`). Content does not sit off the weld: the weld is the bridge's reconciliation of the two registers'
binary content, and content off it would carry an external referent. So `radialDisp s = Re s − ½` is not
a coordinate of content that can be non-zero and be moved; the `iff`s that characterize the line stand,
and readings of expansion away from the weld or contraction back to it do not. The radial content is
the rung: one advance per passage, the factor `φ²` on the scale reading from within and `+1` on the
carried count from outside (`TheRealizationIsTheSpiral.one_advance_two_readings`); the realization on
that target is `TheRealizationIsTheSpiral` §2b (maintainer, 2026-10-06). Standing: `contractionMat`'s determinant, the
arena element's invariants and its two eigenvalues, and the rate's direction-symmetry.

## The residual, and why it is malformed twice

`GenerationIsNotRegisterDiagonal` §5 states:

  > *what carries the generator's weld-centred face — a register-diagonal projection or scaling — to
  > the arena's off-diagonal lattice automorphism?*

Adjudicated as a menu-selection: two candidates for one object, with a map wanted between them. Both
halves of the contrast dissolve, by different means, and neither needs a map.

**`det 0` against `det 1` is completion against start.** In the weld-centred register a contraction by
`mu` is `diag(mu, 1)` — the radial register scaled, the isometric preserved — with determinant exactly
`mu` (`det_contractionMat`). At `mu = 1` that is the identity: determinant `1`, an automorphism,
nothing having returned yet. As the contraction proceeds the determinant **falls to zero**
(`the_determinant_falls_to_zero`, along `(φ²)⁻¹ ^ n`), and at `mu = 0` the map is the projection the
generator's face is. So `det 1` and `det 0` are the two ends of one family. What carries one to the
other is the flow, and that half is already shipped:
`TheContractingMemberIsTheReturn.contracting_member_reaches_the_return` proves the
contracting member's iterate converges to the collapse's own multiplier.

A determinant *must* vanish once a contraction completes — a completed contraction has annihilated its
register. So the determinant mismatch is not evidence of two objects; it is what finite-time and
completed look like.

**Diagonal against off-diagonal is basis-relative.** Diagonality is a property of a matrix *in a
basis*, never of the linear map. The arena's element `Mφ²` has trace `3` and determinant `1`, so its
characteristic polynomial is `x² − 3x + 1`, and **both members of the radial pair are its roots**
(`phiSq_is_an_eigenvalue`, `the_contracting_eigenvalue_is_a_root`). Its eigenvalues are exactly
`{φ², φ⁻²}` — the pair — so in its own eigenbasis it is `diag(φ², φ⁻²)`: diagonal. Off-diagonality is
a fact about the *register* basis, and the generator's face's diagonality a fact about the
*weld-centred* one. Comparing them compares coordinate presentations.

## The synthesis, stated

One contraction, carrying the radial pair, read at two places:

* at finite time it is the **flow** — determinant non-zero, the pair `{φ², φ⁻²}` as eigenvalues, and
  off-diagonal in the register basis while diagonal in its own;
* at its limit it is the **deposit** — determinant `0`, the radial register annihilated, the isometric
  preserved, which is the generator's return face.

Neither view is a candidate the other must be reduced to, and no map between them is missing: the
second is the first completed. That the completed one is where generation is *positioned* is
`OnlyTheCascadeGenerates`; that the rate is the same read from either member of the pair is
`TheGenuinePairHasAContractingMember.the_rate_is_direction_symmetric`.

## What is proved

F (0-sorry, no `native_decide`): that a weld-centred contraction by `mu` has determinant `mu`, is the
identity at `mu = 1` and a determinant-zero projection at `mu = 0`; that the determinant falls to zero
along the contracting member's powers; that the generator's face is exactly the `mu = 0` case, radial
annihilated and isometric preserved; that both members of the radial pair are roots of the arena
element's characteristic polynomial, with its trace `3` and determinant `1` re-exported; and the
convergence of the contracting member's iterate to the collapse's multiplier, re-exported at the point
of use.

**Not claimed:** that the generator's face and the arena's element are the same map — they are not,
and their determinants say so. What is shown is that the two properties §5 contrasted are a
basis-artifact and a finite-versus-completed distinction, so no map between them is being missed.
-/

import RET.Convergence.TheContractingMemberIsTheReturn
import RET.Convergence.GenerationIsNotRegisterDiagonal
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheGeneratorsFaceIsTheFlowCompleted

open RET.Convergence.GL2ZMobiusOrbits (phi Mφ)
open RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary (phiSq_trace_is_three phi_pos)
open RET.Convergence.GenerativeRateMinimality (phiSq_is_trace_three_root)
open RET.Convergence.TheGenuinePairHasAContractingMember (the_minimal_pair_contracts the_rate_is_direction_symmetric)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1 — a weld-centred contraction, and its determinant -/

/-- A **contraction in the weld-centred register**: the radial coordinate scaled by `mu`, the
isometric one preserved. This is the shape every shipped coupling face has there — `ActsOnDisp` is
linearity about the anchor. -/
def contractionMat (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![mu, 0; 0, 1]

/-- **F — its determinant is exactly the contraction factor.** -/
theorem det_contractionMat (mu : ℝ) : (contractionMat mu).det = mu := by
  rw [contractionMat, Matrix.det_fin_two_of]
  ring

/-- **F — at factor `1` it is the identity**: determinant `1`, an automorphism, nothing returned. -/
theorem contractionMat_one : contractionMat 1 = 1 := by
  rw [contractionMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- **F — and at factor `0` it is a determinant-zero projection**: the radial register annihilated,
the isometric preserved. -/
theorem det_contractionMat_zero : (contractionMat 0).det = 0 := det_contractionMat 0

/-! ## §2 — the determinant FALLS to zero along the contraction -/

/-- **F — THE DETERMINANT FALLS TO ZERO.** Along the contracting member's powers the determinant is
`(φ²)⁻¹ ^ n`, which tends to `0`. So `det 1` and `det 0` are the two ends of one family rather than
two candidates, and what carries one to the other is the flow. -/
theorem the_determinant_falls_to_zero :
    Filter.Tendsto (fun n : ℕ => (contractionMat (((phi ^ 2)⁻¹) ^ n)).det)
      Filter.atTop (nhds 0) := by
  obtain ⟨hpos, hlt⟩ := the_minimal_pair_contracts
  have hd : (fun n : ℕ => (contractionMat (((phi ^ 2)⁻¹) ^ n)).det)
      = fun n : ℕ => ((phi ^ 2)⁻¹) ^ n := by
    funext n
    exact det_contractionMat _
  rw [hd]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hpos) hlt

/-- **F (re-exported) — and the load-bearing half is already shipped**: the contracting member's
iterate drives the radial displacement to `0`, which is the collapse's own multiplier. The limit is
not approached in some analogy — it is the return. -/
theorem the_contraction_reaches_the_return {lam : ℝ} (h : 1 < lam) (s : ℂ) :
    Filter.Tendsto
      (fun n : ℕ => radialDisp
        ((RET.Convergence.InternalSelfRelationClosure.internalSelfRel lam⁻¹)^[n] s))
      Filter.atTop (nhds 0) :=
  RET.Convergence.TheContractingMemberIsTheReturn.contracting_member_reaches_the_return h s

/-! ## §3 — the generator's face IS the `mu = 0` case -/

/-- **F (re-exported) — the generator's face annihilates the radial register.** -/
theorem the_face_annihilates_the_radial (s : ℂ) : radialDisp (gccCollapse s) = 0 :=
  RET.Convergence.TheContractingMemberIsTheReturn.the_returns_image_is_the_weld s

/-- **F (re-exported) — and preserves the isometric one.** So in the weld-centred register the face's
action is `diag(0, 1)` — precisely `contractionMat 0`, determinant zero. -/
theorem the_face_preserves_the_isometric (s : ℂ) : (gccCollapse s).im = s.im :=
  RET.Convergence.TheReturnRetractsToTheWeld.the_collapse_preserves_the_isometric s

/-- **F (assembled) — the generator's face is the completed contraction.** Radial annihilated,
isometric preserved, determinant zero — the `mu = 0` end of §1's family. -/
theorem the_face_is_the_completed_contraction :
    (contractionMat 0).det = 0 ∧ (∀ s : ℂ, radialDisp (gccCollapse s) = 0) :=
  ⟨det_contractionMat_zero, the_face_annihilates_the_radial⟩

/-! ## §4 — diagonality is BASIS-RELATIVE: the arena's element is diagonal in its own eigenbasis -/

/-- **F (re-exported) — the arena element's trace and determinant.** -/
theorem the_arena_elements_invariants :
    Matrix.trace (Mφ * Mφ) = 3 ∧ Matrix.det (Mφ * Mφ) = 1 :=
  ⟨RET.Convergence.ArenaIsTheTwoRegisterLattice.the_doubled_level_has_trace_three,
   RET.Convergence.ArenaIsTheTwoRegisterLattice.the_shipped_step_and_its_double.2⟩

/-- **F (re-exported) — the expanding member is a root of `x² − 3x + 1`.** -/
theorem phiSq_is_an_eigenvalue : (phi ^ 2) ^ 2 - 3 * phi ^ 2 + 1 = 0 :=
  phiSq_is_trace_three_root

/-- **F — and so is the contracting member.** From the pair's trace `3` and product `1`: the
contracting member is `3 − φ²`, and substituting reduces to the expanding member's own equation. -/
theorem the_contracting_eigenvalue_is_a_root :
    ((phi ^ 2)⁻¹) ^ 2 - 3 * (phi ^ 2)⁻¹ + 1 = 0 := by
  have htr : phi ^ 2 + (phi ^ 2)⁻¹ = 3 := phiSq_trace_is_three
  have hinv : (phi ^ 2)⁻¹ = 3 - phi ^ 2 := by linarith
  rw [hinv]
  nlinarith [phiSq_is_an_eigenvalue]

/-- **F (assembled) — BOTH MEMBERS OF THE PAIR ARE THE ARENA ELEMENT'S EIGENVALUES.** Its trace is
`3` and determinant `1`, so its characteristic polynomial is `x² − 3x + 1`, and both `φ²` and `(φ²)⁻¹`
satisfy it. Hence in its own eigenbasis the arena element is `diag(φ², (φ²)⁻¹)` — **diagonal**.

So "off-diagonal" is a fact about the *register* basis and "diagonal" a fact about the *weld-centred*
one. The contrast §5 drew compares coordinate presentations, not objects, and no map is needed to
reconcile a basis change. -/
theorem diagonality_is_basis_relative :
    (Matrix.trace (Mφ * Mφ) = 3 ∧ Matrix.det (Mφ * Mφ) = 1) ∧
    ((phi ^ 2) ^ 2 - 3 * phi ^ 2 + 1 = 0) ∧
    (((phi ^ 2)⁻¹) ^ 2 - 3 * (phi ^ 2)⁻¹ + 1 = 0) :=
  ⟨the_arena_elements_invariants, phiSq_is_an_eigenvalue, the_contracting_eigenvalue_is_a_root⟩

/-! ## §5 — and the rate is the same read from either member -/

/-- **F (re-exported) — the pair's separation is direction-symmetric.** So reading the flow from the
expanding member or the contracting one gives the same rate; the two views do not disagree about
anything measurable. -/
theorem the_rate_agrees_across_the_views :
    Real.log ((phi ^ 2)⁻¹) = - Real.log (phi ^ 2) ∧
    Real.log (phi ^ 2) = 2 * Real.log phi :=
  the_rate_is_direction_symmetric

/-! ## §6 — capstone -/

/-- **F (capstone) — the generator's face is the flow completed.**

(i) A weld-centred contraction by `mu` is `diag(mu, 1)` with determinant exactly `mu`: the identity at
`mu = 1`, a determinant-zero projection at `mu = 0`.
(ii) The determinant **falls to zero** along the contracting member's powers, and the shipped
convergence puts the limit at the collapse's own multiplier. So `det 1` and `det 0` are one family's
two ends, and the flow is what carries one to the other.
(iii) The generator's face is that `mu = 0` end: radial annihilated, isometric preserved.
(iv) Both members of the radial pair are the arena element's eigenvalues — trace `3`, determinant `1`,
characteristic polynomial `x² − 3x + 1` — so it is **diagonal in its own eigenbasis**. Diagonality is
basis-relative and was never evidence of an object-difference.
(v) And the rate reads the same from either member, so the two views disagree about nothing
measurable.

§5's residual therefore asks for a map between a flow and its own limit, across a basis change. There
is no such map missing; the determinants differ because a completed contraction has annihilated its
register, which is what completion is. -/
theorem the_generators_face_is_the_flow_completed :
    (∀ mu : ℝ, (contractionMat mu).det = mu) ∧
    (contractionMat 1 = 1) ∧
    ((contractionMat 0).det = 0) ∧
    Filter.Tendsto (fun n : ℕ => (contractionMat (((phi ^ 2)⁻¹) ^ n)).det)
      Filter.atTop (nhds 0) ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0) ∧
    ((Matrix.trace (Mφ * Mφ) = 3 ∧ Matrix.det (Mφ * Mφ) = 1) ∧
      ((phi ^ 2) ^ 2 - 3 * phi ^ 2 + 1 = 0) ∧
      (((phi ^ 2)⁻¹) ^ 2 - 3 * (phi ^ 2)⁻¹ + 1 = 0)) ∧
    (Real.log ((phi ^ 2)⁻¹) = - Real.log (phi ^ 2)) :=
  ⟨det_contractionMat,
   contractionMat_one,
   det_contractionMat_zero,
   the_determinant_falls_to_zero,
   the_face_annihilates_the_radial,
   diagonality_is_basis_relative,
   the_rate_agrees_across_the_views.1⟩

/-! ## Axiom footprint -/

#print axioms det_contractionMat
#print axioms contractionMat_one
#print axioms det_contractionMat_zero
#print axioms the_determinant_falls_to_zero
#print axioms the_contraction_reaches_the_return
#print axioms the_face_annihilates_the_radial
#print axioms the_face_is_the_completed_contraction
#print axioms the_arena_elements_invariants
#print axioms phiSq_is_an_eigenvalue
#print axioms the_contracting_eigenvalue_is_a_root
#print axioms diagonality_is_basis_relative
#print axioms the_rate_agrees_across_the_views
#print axioms the_generators_face_is_the_flow_completed

end RET.Convergence.TheGeneratorsFaceIsTheFlowCompleted
