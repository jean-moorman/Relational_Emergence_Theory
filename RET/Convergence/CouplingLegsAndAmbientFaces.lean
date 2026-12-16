/-
Copyright (c) 2026 RET program. GPL-3.0.

# CouplingLegsAndAmbientFaces — orientation belongs to a LEG, not to a coupling; every coupling
  type carries both, and the ambient's two faces ARE the discrete/spectral duality

## Orientation is a property of a leg

Integration's forward face acts by `φ² > 0` (preserving) while its broadband carrier `F₀` acts by
`e^{iπ} = −1` (reversing) — one coupling, two orientations. So orientation is not a property of a
coupling. The pair of legs is the two values of the orientation character `orient k = (−1)^k = e^{iπk}`
(`OrientationBinaryAndSystoleDoubling`):

  * **outward leg** — orientation-**reversing**, the half-turn `e^{iπ}`, multiplier `−φ`
    (`outward_is_half_closure`, `EulerFormulaReturnAndDiscriminant.half_closure`);
  * **downward leg** — orientation-**preserving**, the full turn `e^{2πi}`, multiplier `φ²`
    (`downward_is_full_closure`);

and `outward ∘ outward = downward` (`outward_sq_is_downward`, `(−φ)² = φ²`) — building up twice is one
full return. Every coupling type carries both legs, because the orientation character takes both
values and nothing coupling-specific enters (`every_coupling_has_both_legs`).

The outward leg is one object in three presentations (`three_presentations_one_orientation`): the
arithmetic `det Mφ = −1`, the branch `φ·ψ = −1` (with `ψ · (−φ) = 1`, `psi_is_inv_outward`), and the
Euler `e^{iπ} = −1`.

## The legs do not decide generation

Neither leg is idempotent (`both_legs_are_nonidempotent`: idempotence would force the multiplier into
`{0,1}`) and both expand (`both_legs_expand`), so neither property singles out a leg. For the unique
generative coupling, `I_T = gcc ∘ σ_T` is the radial presentation of the return collapse, derived in
every return realization (`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a clause of the coupling quotient; with the section
conserving everything (`the_generators_section_conserves`), its radial action there is the
collapse's, which is annihilation
(`the_generators_radial_action_is_annihilation`); and the collapse is affine about the anchor `½`, so
no linear multiplier describes it (`the_generators_face_is_not_linear`). Generation is decided
positionally (`OnlyTheCascadeGenerates.generative_iff_integration`, cited by name since importing it
would cycle). Assembled as `the_legs_do_not_decide_generation`.

**Two multiplier notions.** `OrientationExcludesIdempotence.ActsBy f mu := ∀ z, f z = mu * z` is
linearity about `0`; it holds of the abstract legs `outwardLeg` / `downwardLeg` and of the identity. The
instantiated coupling faces are affine about the anchor `½` and live in the displacement multiplier
`ActsOnDisp` of `CouplingOutwardLegInstantiation`, where `transmit_downward`, `internal_outward` and
`zUnifier_outward` are stated.

## The ambient's two faces ARE discrete/spectral

The ambient carries the **discrete / full-turn** face (even `k`) and the **spectral / half-turn** face
(odd `k`): `orientMode k = discreteFace ↔ Reinforcing k` (`face_is_orientation`), the two faces are
distinct and exhaust `ZMod 2` (`faces_distinct`, `faces_exhaust`), with the discrete face the full turn
`e^{2πi} = 1` and the spectral face the half turn `e^{iπ} = −1`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.OrientationExcludesIdempotence
import RET.Convergence.GranularAmbientViewAsPointing
import Mathlib.Tactic

namespace RET.Convergence.CouplingLegsAndAmbientFaces

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.OrientationBinaryAndSystoleDoubling
open RET.Convergence.EulerFormulaReturnAndDiscriminant
open RET.Convergence.OrientationExcludesIdempotence

/-! ## §1 — The outward leg: one object in three presentations -/

/-- **the branch presentation is the reciprocal of the Euler presentation.** `ψ · (−φ) = 1`:
the negative branch `ψ = −1/φ` and the half-closure multiplier `−φ` are inverse, hence the same
object read contracting-side and expanding-side. -/
theorem psi_is_inv_outward : psi * (-phi) = 1 := by
  have := phi_mul_psi; linarith [this]

/-- **the three presentations carry ONE orientation.** The arithmetic (`det Mφ`), branch
(`φ·ψ`) and Euler (`e^{iπ}`) presentations all give `−1`. -/
theorem three_presentations_one_orientation :
    Matrix.det Mφ = -1 ∧ phi * psi = -1 ∧ halfTurn 1 = -1 :=
  ⟨det_Mφ, phi_mul_psi, by rw [halfTurn_eq_orient, orient_half]; norm_num⟩

/-! ## §2 — The two legs -/

/-- The **outward leg**: the half-turn, multiplier `−φ` — the tower built up out of Nothing. -/
noncomputable def outwardLeg (z : ℂ) : ℂ := ((-Real.goldenRatio : ℝ) : ℂ) * z

/-- The **downward leg**: the full turn, multiplier `φ²` — the cascade back into Nothing. -/
noncomputable def downwardLeg (z : ℂ) : ℂ := ((Real.goldenRatio ^ 2 : ℝ) : ℂ) * z

/-- **the outward leg IS the half closure** `exp(log φ + iπ) = −φ`. -/
theorem outward_is_half_closure (z : ℂ) :
    outwardLeg z = returnMultiplier (Real.log Real.goldenRatio) Real.pi * z := by
  rw [half_closure]; unfold outwardLeg; push_cast; ring

/-- **the downward leg IS the full closure** `exp(2 log φ + 2πi) = φ²`. -/
theorem downward_is_full_closure (z : ℂ) :
    downwardLeg z = returnMultiplier (2 * Real.log Real.goldenRatio) (2 * Real.pi) * z := by
  rw [full_closure]; rfl

theorem outward_actsBy : ActsBy outwardLeg ((-Real.goldenRatio : ℝ) : ℂ) := fun _ => rfl

theorem downward_actsBy : ActsBy downwardLeg ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := fun _ => rfl

/-- **building up twice is one full return**: `outward ∘ outward = downward`, i.e.
`(−φ)² = φ²`. The systole doubling, as the composition of the two legs. -/
theorem outward_sq_is_downward : outwardLeg ∘ outwardLeg = downwardLeg := by
  funext z
  simp only [Function.comp_apply, outwardLeg, downwardLeg]
  push_cast
  ring

/-- **the outward leg is NOT idempotent.** It acts by a multiplier of modulus `φ > 1`, so
`idempotent_multiplier`'s `μ ∈ {0,1}` excludes it. -/
theorem outward_nonidempotent : outwardLeg ∘ outwardLeg ≠ outwardLeg := by
  intro hi
  have hphi : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  rcases idempotent_multiplier outward_actsBy hi with h | h
  · have : (-Real.goldenRatio : ℝ) = 0 := Complex.ofReal_eq_zero.mp h
    linarith
  · have : (-Real.goldenRatio : ℝ) = 1 := by exact_mod_cast h
    linarith

/-- **the DOWNWARD leg is not idempotent either.** Its multiplier is `φ²`, and idempotence would
force `φ² ∈ {0,1}`, contradicting `φ² > 1`. So non-idempotence is a property of *both* sectors. -/
theorem downward_nonidempotent : downwardLeg ∘ downwardLeg ≠ downwardLeg := by
  intro hi
  have hphi : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  rcases idempotent_multiplier downward_actsBy hi with h | h
  · have : (Real.goldenRatio ^ 2 : ℝ) = 0 := Complex.ofReal_eq_zero.mp h
    nlinarith
  · have : (Real.goldenRatio ^ 2 : ℝ) = 1 := by exact_mod_cast h
    nlinarith

/-- **so non-idempotence selects neither leg.** Both sectors of the orientation character fail to be
idempotent, which is what one expects of a character: neither of its two values is a projection. -/
theorem both_legs_are_nonidempotent :
    outwardLeg ∘ outwardLeg ≠ outwardLeg ∧ downwardLeg ∘ downwardLeg ≠ downwardLeg :=
  ⟨outward_nonidempotent, downward_nonidempotent⟩

/-- **nor does expansion.** Both legs' multipliers have modulus greater than one — `φ` and `φ²` —
so "expanding" does not distinguish them either. -/
theorem both_legs_expand :
    1 < ‖((-Real.goldenRatio : ℝ) : ℂ)‖ ∧ 1 < ‖((Real.goldenRatio ^ 2 : ℝ) : ℂ)‖ := by
  have hphi : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
  constructor
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    exact hphi
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
    nlinarith

/-! ## §3 — The ambient's two faces ARE discrete/spectral -/

/-- The **discrete face** of the ambient: the trivial / full-turn sector (even `k`). -/
def discreteFace : ZMod 2 := 0

/-- The **spectral face** of the ambient: the non-trivial / spectrally-closed / half-turn sector
(odd `k`). -/
def spectralFace : ZMod 2 := 1

theorem faces_distinct : discreteFace ≠ spectralFace := by decide

/-- **the two faces exhaust the ambient.** There is no third. -/
theorem faces_exhaust (x : ZMod 2) : x = discreteFace ∨ x = spectralFace := by
  revert x; decide

/-- **the discrete face is the FULL turn** `e^{2πi} = 1`. -/
theorem discrete_is_full_turn : halfTurn 2 = 1 := euler_full_return

/-- **the spectral face is the HALF turn** `e^{iπ} = −1`. -/
theorem spectral_is_half_turn : halfTurn 1 = -1 := by
  rw [halfTurn_eq_orient, orient_half]; norm_num

/-- **the discrete/spectral label IS the orientation character.** The ambient sits on its
discrete face exactly when the return is reinforcing (orientation-preserving, full turn), and on its
spectral face exactly when it is not. The duality is the character, not an analogue of it. -/
theorem face_is_orientation (k : ℕ) : orientMode k = discreteFace ↔ Reinforcing k :=
  orientMode_zero_iff_reinforcing k

/-- **on the spectral face the orientation is `−1`; on the discrete face, `+1`.** -/
theorem face_orientation_values (k : ℕ) :
    (orientMode k = discreteFace → orient k = 1) ∧
    (orientMode k = spectralFace → orient k = -1) := by
  constructor
  · intro h; exact (face_is_orientation k).mp h
  · intro h
    rcases orient_two_valued k with hk | hk
    · exfalso
      have : orientMode k = discreteFace := (face_is_orientation k).mpr hk
      rw [this] at h; exact faces_distinct h
    · exact hk

/-! ## §4 — Every coupling type carries both legs -/

/-- **the orientation character takes exactly two values, and both are attained.** Nothing
coupling-specific enters, so **every** coupling type carries both legs: the question "what is this
coupling's orientation" has no answer because it has two. -/
theorem every_coupling_has_both_legs :
    (∀ k : ℕ, orient k = 1 ∨ orient k = -1) ∧ orient 2 = 1 ∧ orient 1 = -1 :=
  ⟨orient_two_valued, orient_full, orient_half⟩

/-- **an idempotent face can only be a downward leg.** It has multiplier `0` or `1`, so it is
neither the outward leg's `−φ` nor anything expanding. Every shipped per-coupling face found in the
substrate is of this kind. -/
theorem idempotent_is_downward {f : ℂ → ℂ} {mu : ℂ} (ha : ActsBy f mu) (hi : f ∘ f = f) :
    mu ≠ -1 ∧ ‖mu‖ ≤ 1 :=
  ⟨idempotent_not_reversing ha hi, idempotent_no_expansion ha hi⟩

/-- **a positive real multiplier is a downward leg.** `φ²`, `1`, `φ⁻²` all qualify; `−φ` does
not. -/
theorem positive_multiplier_is_downward {mu : ℝ} (hmu : 0 < mu) :
    ((mu : ℂ)) ≠ ((-Real.goldenRatio : ℝ) : ℂ) := by
  intro h
  have hm : mu = -Real.goldenRatio := by exact_mod_cast h
  linarith [Real.one_lt_goldenRatio]

/-! ## §4b — the generator's own face is outside this classification

The classification above runs on `ActsBy` — linearity about `0`. For the unique generative coupling,
`I_T = gcc ∘ σ_T` is the radial presentation of the return collapse, derived in every return
realization (`TheReturnIsRealizedOnTheCover.the_radial_presentation_in_every_return_realization`), not a clause of the coupling quotient; with the section conserving
everything, its radial action there is the collapse's, and the collapse is affine about the anchor `½`,
so no multiplier describes it. -/

/-- **the generator's face is not linear about `0`, so no multiplier describes it.** Re-exported
from `OrientationExcludesIdempotence`. -/
theorem the_generators_face_is_not_linear :
    ¬ ∃ mu : ℂ, ActsBy RET.Convergence.GCCSpectralCollapse.gccCollapse mu :=
  RET.Convergence.OrientationExcludesIdempotence.gccCollapse_not_ActsBy

/-- **and its action on the radial register is annihilation.** `radialDisp (gccCollapse s) = 0`:
the collapse does not scale the magnitude, it destroys it. Read as a displacement multiplier this is
`μ = 0`. -/
theorem the_generators_radial_action_is_annihilation (s : ℂ) :
    RET.Convergence.GranularAmbientViewAsPointing.radialDisp
      (RET.Convergence.GCCSpectralCollapse.gccCollapse s) = 0 :=
  RET.Convergence.GranularAmbientViewAsPointing.collapse_overwrites_radial s

/-- **while the section conserves.** The generator's other factor transmits its argument unchanged,
so the composite's radial action is the collapse's alone. -/
theorem the_generators_section_conserves (s : ℂ) :
    RET.Convergence.GranularAmbientViewAsPointing.transmit s = s :=
  RET.Convergence.GranularAmbientViewAsPointing.transmit_faithful s

/-- **(assembled) — why the legs cannot decide generation.** Neither leg is idempotent and both
expand, so the properties offered as grounds hold of both; the generator's own face satisfies no
`ActsBy` at all; and its radial action is annihilation while its section conserves. Generation is
decided positionally by `OnlyTheCascadeGenerates.generative_iff_integration` — referenced by name,
since importing it would cycle. -/
theorem the_legs_do_not_decide_generation :
    (outwardLeg ∘ outwardLeg ≠ outwardLeg ∧ downwardLeg ∘ downwardLeg ≠ downwardLeg) ∧
    (1 < ‖((-Real.goldenRatio : ℝ) : ℂ)‖ ∧ 1 < ‖((Real.goldenRatio ^ 2 : ℝ) : ℂ)‖) ∧
    (¬ ∃ mu : ℂ, ActsBy RET.Convergence.GCCSpectralCollapse.gccCollapse mu) ∧
    (∀ s : ℂ, RET.Convergence.GranularAmbientViewAsPointing.radialDisp
      (RET.Convergence.GCCSpectralCollapse.gccCollapse s) = 0) ∧
    (∀ s : ℂ, RET.Convergence.GranularAmbientViewAsPointing.transmit s = s) :=
  ⟨both_legs_are_nonidempotent, both_legs_expand, the_generators_face_is_not_linear,
   the_generators_radial_action_is_annihilation, the_generators_section_conserves⟩

/-! ## §5 — Capstone -/

/-- **Orientation belongs to a leg; every coupling carries both; the ambient's faces are the
discrete/spectral duality.**

* the outward leg is one object in three presentations (`det Mφ`, `φ·ψ`, `e^{iπ}`), all `−1`;
* outward (`−φ`, half turn) composed with itself is downward (`φ²`, full turn);
* **neither** leg is idempotent and **both** expand, so those properties select neither — and the
  generative coupling's own face satisfies no multiplier at all, its radial action being
  annihilation. Generation is positional (`OnlyTheCascadeGenerates`, referenced by name);
* the ambient's discrete face is the full turn and its spectral face the half turn, and the
  discrete/spectral label **is** the orientation character. -/
theorem coupling_legs_and_ambient_faces :
    (Matrix.det Mφ = -1 ∧ phi * psi = -1 ∧ halfTurn 1 = -1) ∧
    (outwardLeg ∘ outwardLeg = downwardLeg) ∧
    (outwardLeg ∘ outwardLeg ≠ outwardLeg ∧ downwardLeg ∘ downwardLeg ≠ downwardLeg) ∧
    (¬ ∃ mu : ℂ, ActsBy RET.Convergence.GCCSpectralCollapse.gccCollapse mu) ∧
    (∀ s : ℂ, RET.Convergence.GranularAmbientViewAsPointing.radialDisp
      (RET.Convergence.GCCSpectralCollapse.gccCollapse s) = 0) ∧
    (halfTurn 2 = 1 ∧ halfTurn 1 = -1) ∧
    (∀ k : ℕ, orientMode k = discreteFace ↔ Reinforcing k) ∧
    (∀ x : ZMod 2, x = discreteFace ∨ x = spectralFace) ∧
    (∀ k : ℕ, orient k = 1 ∨ orient k = -1) :=
  ⟨three_presentations_one_orientation, outward_sq_is_downward, both_legs_are_nonidempotent,
   the_generators_face_is_not_linear, the_generators_radial_action_is_annihilation,
   ⟨discrete_is_full_turn, spectral_is_half_turn⟩, face_is_orientation, faces_exhaust,
   orient_two_valued⟩

/-! ## Axiom footprint -/

#print axioms coupling_legs_and_ambient_faces
#print axioms three_presentations_one_orientation
#print axioms outward_sq_is_downward
#print axioms outward_nonidempotent
#print axioms downward_nonidempotent
#print axioms both_legs_are_nonidempotent
#print axioms both_legs_expand
#print axioms the_generators_face_is_not_linear
#print axioms the_generators_radial_action_is_annihilation
#print axioms the_generators_section_conserves
#print axioms the_legs_do_not_decide_generation
#print axioms face_is_orientation
#print axioms faces_exhaust
#print axioms every_coupling_has_both_legs

end RET.Convergence.CouplingLegsAndAmbientFaces
