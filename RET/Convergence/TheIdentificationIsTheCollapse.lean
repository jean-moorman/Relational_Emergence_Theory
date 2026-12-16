/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheIdentificationIsTheCollapse — idempotence forces a face's displacement multiplier to `0` or `1`,
  and such a face identifies radially exactly when the multiplier is `0`

## What this module establishes, and what it does not

**Establishes** — an arithmetic fact about faces, run on the radial displacement:

  * **Idempotence forces the multiplier.** A face acting on the radial displacement by `μ` and
    satisfying `f ∘ f = f` has `μ² = μ`, hence `μ = 0` or `μ = 1`
    (`idempotent_displacement_multiplier`). The cancellation needs a point off the weld, and the
    substrate supplies one (`offanchor_conserved` : `radialDisp 1 ≠ 0`). This is
    `OrientationExcludesIdempotence.idempotent_multiplier`'s argument on the displacement rather than
    on the coordinate.
  * **And radial identification picks out `μ = 0`.** A `μ = 0` face sends every displacement to zero,
    so it conflates points that differed (`zero_multiplier_identifies`); a `μ = 1` face preserves the
    displacement, so it conflates none (`unit_multiplier_conveys`). Hence for an idempotent face,
    **it identifies radially iff `μ = 0`** (`identifies_iff_multiplier_zero`).

**Does not establish** — anything about which coupling of the passage carries which identification.
An earlier version of this module drew a per-position table and read a `3 + 1 + 1` split off it. That
is withdrawn, and §4 records the two reasons so the inference is not retried:

  * `ActsOnDisp` measures the **radial register only**. Its silence about the isometric is not
    evidence of absence, so a `μ` value types a face's radial behaviour and never types a coupling.
  * The `μ = 0` face is the **shared reconciliation face**, and it is carried at **both poles** as
    well as in the window (`the_shared_mirror_is_carried_at_both_poles`). A property every position
    has cannot distinguish any of them — the same disqualification that rules out the closure cycle.

And one correction of fact: **the granular carry is the identity map** (`the_carry_is_the_identity`,
from `transmit_faithful`). So `ActsOnDisp transmit 1` holds trivially, it conveys *both* registers,
and it eliminates neither. Any argument that used it to free a register for an identification is
unsound.

## Honest scope

F (0-sorry, no `native_decide`, this module): the idempotent-multiplier forcing on the displacement;
that `μ = 0` identifies radially and `μ = 1` does not, and the biconditional for idempotent faces; the
multipliers of `gccCollapse`, `transmit` and `internalSelfRel φ²`; that `φ²` is not idempotent; that
the shared reconciliation face equals `gccCollapse`; that the carry is the identity; and that the
shared face is carried at both poles.

The statements are about faces. No statement here types a coupling, a position, or a register beyond
the radial one the instrument measures.
-/

import RET.Convergence.CouplingOutwardLegInstantiation
import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.IRCForwardMeetsMirror
import RET.Convergence.GranularAndIntegrationMirror
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheIdentificationIsTheCollapse

open RET.Convergence.GranularAmbientViewAsPointing
  (radialDisp transmit transmit_faithful collapse_overwrites_radial offanchor_conserved)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.CouplingOutwardLegInstantiation
  (ActsOnDisp transmit_downward internalSelfRel_actsOnDisp)
open RET.Convergence.InternalSelfRelationClosure (CascadeStable internalSelfRel)
open RET.Convergence.MirrorFaceReconciliation (reconcile reconcile_FE_eq_gccCollapse)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)

/-! ## §1 — idempotence forces the displacement multiplier to `0` or `1` -/

/-- **F — AN IDEMPOTENT FACE HAS MULTIPLIER `0` OR `1`.** Acting twice by `μ` is acting by `μ²`, and
idempotence equates the two; a point off the weld then cancels, leaving `μ² = μ`. -/
theorem idempotent_displacement_multiplier {f : ℂ → ℂ} {mu : ℝ}
    (ha : ActsOnDisp f mu) (hi : ∀ s, f (f s) = f s) : mu = 0 ∨ mu = 1 := by
  have hne : radialDisp (1 : ℂ) ≠ 0 := offanchor_conserved
  have h1 : radialDisp (f (f (1 : ℂ))) = mu * (mu * radialDisp (1 : ℂ)) := by
    rw [ha (f 1), ha 1]
  have h2 : radialDisp (f (f (1 : ℂ))) = mu * radialDisp (1 : ℂ) := by rw [hi 1, ha 1]
  have hsq : (mu * mu) * radialDisp (1 : ℂ) = mu * radialDisp (1 : ℂ) := by
    linear_combination h2 - h1
  have hmu : mu * mu = mu := mul_right_cancel₀ hne hsq
  have hfac : mu * (mu - 1) = 0 := by linear_combination hmu
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-! ## §2 — radial identification picks out `μ = 0` -/

/-- A face **identifies radially** when it conflates two points that differed in displacement. This
is a statement about the radial register and about nothing else. -/
def IdentifiesRadially (f : ℂ → ℂ) : Prop :=
  ∃ s t : ℂ, radialDisp s ≠ radialDisp t ∧ radialDisp (f s) = radialDisp (f t)

/-- **F — a `μ = 0` face identifies radially.** -/
theorem zero_multiplier_identifies {f : ℂ → ℂ} (ha : ActsOnDisp f 0) : IdentifiesRadially f := by
  refine ⟨1, 0, ?_, ?_⟩
  · have h1 : radialDisp (1 : ℂ) = 1 / 2 := by
      show (1 : ℂ).re - 1 / 2 = 1 / 2
      rw [Complex.one_re]; norm_num
    have h0 : radialDisp (0 : ℂ) = -(1 / 2) := by
      show (0 : ℂ).re - 1 / 2 = -(1 / 2)
      rw [Complex.zero_re]; norm_num
    rw [h1, h0]; norm_num
  · rw [ha 1, ha 0]; ring

/-- **F — a `μ = 1` face does not.** It preserves the displacement, so it conflates nothing that
differed in that register. -/
theorem unit_multiplier_conveys {f : ℂ → ℂ} (ha : ActsOnDisp f 1) : ¬ IdentifiesRadially f := by
  rintro ⟨s, t, hne, heq⟩
  rw [ha s, ha t] at heq
  exact hne (by linarith [heq])

/-- **F — SO FOR AN IDEMPOTENT FACE, IDENTIFYING RADIALLY IS EXACTLY `μ = 0`.** Idempotence leaves
only two multipliers and they fall on opposite sides of the question. -/
theorem identifies_iff_multiplier_zero {f : ℂ → ℂ} {mu : ℝ}
    (ha : ActsOnDisp f mu) (hi : ∀ s, f (f s) = f s) :
    IdentifiesRadially f ↔ mu = 0 := by
  constructor
  · intro hid
    rcases idempotent_displacement_multiplier ha hi with h | h
    · exact h
    · exact absurd hid (unit_multiplier_conveys (h ▸ ha))
  · intro h; exact zero_multiplier_identifies (h ▸ ha)

/-! ## §3 — three faces, three multipliers -/

/-- **F — the GCC collapse acts by `0`.** It overwrites the radial: its image is the weld. -/
theorem gccCollapse_multiplier : ActsOnDisp gccCollapse 0 := by
  intro s
  rw [collapse_overwrites_radial s]
  ring

/-- **F — so it identifies radially.** -/
theorem gccCollapse_identifies : IdentifiesRadially gccCollapse :=
  zero_multiplier_identifies gccCollapse_multiplier

/-- **F (re-exported) — the granular carry acts by `1`.** -/
theorem transmit_multiplier : ActsOnDisp transmit 1 := transmit_downward

/-- **F — THE CARRY IS THE IDENTITY MAP.** `transmit s = s`. So its `μ = 1` is trivially true, it
conveys **both** registers, and it frees neither. Any argument that used the carry to leave a
register open for an identification is unsound. -/
theorem the_carry_is_the_identity (s : ℂ) : transmit s = s := transmit_faithful s

/-- **F — the carry does not identify radially**, which follows already from its being the
identity. -/
theorem transmit_does_not_identify : ¬ IdentifiesRadially transmit :=
  unit_multiplier_conveys transmit_multiplier

/-- **F — the internal face acts by `φ²`.** -/
theorem internal_multiplier : ActsOnDisp (internalSelfRel (phi ^ 2)) (phi ^ 2) :=
  internalSelfRel_actsOnDisp _

/-- **F — and `φ²` is neither `0` nor `1`**, since `φ² > 2`. -/
theorem phiSq_is_not_idempotent : phi ^ 2 ≠ 0 ∧ phi ^ 2 ≠ 1 := by
  have h2 : 2 < phi ^ 2 := by nlinarith [phi_sq, one_lt_phi]
  constructor <;> intro h <;> rw [h] at h2 <;> norm_num at h2

/-- **F — SO THE INTERNAL FACE IS NOT IDEMPOTENT.** It expands where an idempotent face may only
annihilate or preserve. -/
theorem internal_face_is_not_idempotent :
    ¬ (∀ s, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) s)
        = internalSelfRel (phi ^ 2) s) := by
  intro hi
  rcases idempotent_displacement_multiplier internal_multiplier hi with h | h
  · exact phiSq_is_not_idempotent.1 h
  · exact phiSq_is_not_idempotent.2 h

/-- **F (re-exported) — the reconciliation face IS the GCC collapse**, as an identity of functions on
`ℂ`, and it therefore acts by `0`. -/
theorem reconcile_is_gccCollapse (s : ℂ) : reconcile zUnifier s = gccCollapse s :=
  reconcile_FE_eq_gccCollapse s

theorem reconcile_multiplier : ActsOnDisp (reconcile zUnifier) 0 := by
  intro s
  rw [reconcile_is_gccCollapse s]
  exact gccCollapse_multiplier s

/-! ## §4 — why none of this types a coupling -/

/-- **F — THE SHARED FACE IS CARRIED AT BOTH POLES.** The intrinsic recursive coupling — the first
position of the passage — and the integration cascade — the last — both meet the same
`reconcile zUnifier`. A face carried at every position, poles included, distinguishes none of them,
so its multiplier types no coupling. This is the disqualification that rules out the closure cycle,
applied to the reconciliation face. -/
theorem the_shared_mirror_is_carried_at_both_poles (s : ℂ) :
    (zUnifier s = s ↔ reconcile zUnifier s = s) ∧
    (CascadeStable (internalSelfRel (phi ^ 2)) s ↔ reconcile zUnifier s = s) :=
  ⟨RET.Convergence.IRCForwardMeetsMirror.irc_forward_meets_mirror s,
   RET.Convergence.GranularAndIntegrationMirror.integration_forward_meets_mirror s⟩

/-- **F (assembled) — the two reasons no position typing follows.** The shared face is carried at
both poles, so it discriminates nothing; and the carry is the identity, so its multiplier frees no
register. Together these are why the per-position reading this module once carried is withdrawn. -/
theorem no_position_typing_follows :
    (∀ s : ℂ, zUnifier s = s ↔ reconcile zUnifier s = s) ∧
    (∀ s : ℂ, CascadeStable (internalSelfRel (phi ^ 2)) s ↔ reconcile zUnifier s = s) ∧
    (∀ s : ℂ, transmit s = s) :=
  ⟨fun s => (the_shared_mirror_is_carried_at_both_poles s).1,
   fun s => (the_shared_mirror_is_carried_at_both_poles s).2,
   the_carry_is_the_identity⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the idempotent-face arithmetic, and its limits.**

(i) An idempotent face's displacement multiplier is `0` or `1` — the substrate's own
idempotent-multiplier argument on the displacement, with the off-weld point it already ships.
(ii) A `μ = 0` face identifies radially and a `μ = 1` face does not, so **for an idempotent face,
identifying radially is exactly `μ = 0`**.
(iii) Three faces, three multipliers: `gccCollapse` at `0`, `transmit` at `1`, `internalSelfRel φ²`
at `φ²` — the last not idempotent at all.
(iv) None of this types a coupling. `ActsOnDisp` measures the radial register only; the `μ = 0` face
is carried at both poles as well as in the window; and the carry is the identity map, so it frees no
register. -/
theorem the_identification_is_the_collapse :
    (∀ {f : ℂ → ℂ} {mu : ℝ}, ActsOnDisp f mu → (∀ s, f (f s) = f s) → mu = 0 ∨ mu = 1) ∧
    (∀ {f : ℂ → ℂ} {mu : ℝ}, ActsOnDisp f mu → (∀ s, f (f s) = f s) →
      (IdentifiesRadially f ↔ mu = 0)) ∧
    (ActsOnDisp gccCollapse 0 ∧ IdentifiesRadially gccCollapse) ∧
    (ActsOnDisp transmit 1 ∧ ∀ s : ℂ, transmit s = s) ∧
    (ActsOnDisp (internalSelfRel (phi ^ 2)) (phi ^ 2) ∧ phi ^ 2 ≠ 0 ∧ phi ^ 2 ≠ 1) ∧
    (∀ s : ℂ, reconcile zUnifier s = gccCollapse s) ∧
    (∀ s : ℂ, zUnifier s = s ↔ reconcile zUnifier s = s) :=
  ⟨fun ha hi => idempotent_displacement_multiplier ha hi,
   fun ha hi => identifies_iff_multiplier_zero ha hi,
   ⟨gccCollapse_multiplier, gccCollapse_identifies⟩,
   ⟨transmit_multiplier, the_carry_is_the_identity⟩,
   ⟨internal_multiplier, phiSq_is_not_idempotent.1, phiSq_is_not_idempotent.2⟩,
   reconcile_is_gccCollapse,
   fun s => (the_shared_mirror_is_carried_at_both_poles s).1⟩

/-! ## Axiom footprint -/

#print axioms idempotent_displacement_multiplier
#print axioms zero_multiplier_identifies
#print axioms unit_multiplier_conveys
#print axioms identifies_iff_multiplier_zero
#print axioms gccCollapse_multiplier
#print axioms gccCollapse_identifies
#print axioms transmit_multiplier
#print axioms the_carry_is_the_identity
#print axioms transmit_does_not_identify
#print axioms internal_multiplier
#print axioms phiSq_is_not_idempotent
#print axioms internal_face_is_not_idempotent
#print axioms reconcile_is_gccCollapse
#print axioms reconcile_multiplier
#print axioms the_shared_mirror_is_carried_at_both_poles
#print axioms no_position_typing_follows
#print axioms the_identification_is_the_collapse

end RET.Convergence.TheIdentificationIsTheCollapse
