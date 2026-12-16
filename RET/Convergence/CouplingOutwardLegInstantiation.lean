/-
Copyright (c) 2026 RET program. GPL-3.0.

# CouplingOutwardLegInstantiation — the outward (reversing) leg, instantiated for every coupling type

`CouplingLegsAndAmbientFaces` derives that every coupling type carries both legs and that every
per-coupling face shipped in the substrate is a *downward* one. This module builds the missing
outward faces.

## ⚠ AUDIT 2026-10-06 — content is not off the weld

The per-coupling faces are compared by `ActsOnDisp`, their action on `radialDisp`. Content does not sit off the weld: the weld is the bridge's reconciliation of the two registers'
binary content, and content off it would carry an external referent. So `radialDisp s = Re s − ½` is not
a coordinate of content that can be non-zero and be moved; the `iff`s that characterize the line stand,
and readings of expansion away from the weld or contraction back to it do not. The radial content is
the rung: one advance per passage, the factor `φ²` on the scale reading from within and `+1` on the
carried count from outside (`TheRealizationIsTheSpiral.one_advance_two_readings`); the realization on
that target is `TheRealizationIsTheSpiral` §2b (maintainer, 2026-10-06).
Standing: the leg pair at a radial length as numbers (`outwardAt`, `downwardAt`, `outwardAt_sq`, the two
lengths that occur).

## The leg pair at a radial length

A coupling's two legs differ only in how much of the closure they traverse, so both are the one
return multiplier (`EulerFormulaReturnAndDiscriminant.returnMultiplier`) at the coupling's own
radial length `ℓ`:

  `outwardAt ℓ  = exp(ℓ + iπ)   = −e^ℓ`     — half turn, **reversing**
  `downwardAt ℓ = exp(2ℓ + 2πi) =  e^{2ℓ}`  — full turn, **preserving**

with `outwardAt_sq : (outwardAt ℓ)² = downwardAt ℓ` — building up twice is one full return, at every
length. `outwardAt_reversing` / `downwardAt_preserving` give the signs.

## Only two radial lengths occur

Every coupling in the substrate sits at `ℓ = 0` or `ℓ = log φ`:

  * `ℓ = 0`      — `outwardAt 0 = −1`,  `downwardAt 0 = 1`
  * `ℓ = log φ`  — `outwardAt (log φ) = −φ`, `downwardAt (log φ) = φ²`

## The instantiation, per type

Faces are compared by their action on the radial displacement `radialDisp s = Re s − ½`
(`ActsOnDisp`), which is the coordinate the anchor `⟨½,0⟩` fixes.

| type | outward leg (this module) | downward leg (shipped) |
|---|---|---|
| IntrinsicRecursive | `zUnifier`, `μ = −1` (`zUnifier_outward`) | `zUnifier ∘ zUnifier`, `μ = 1` |
| GlobalCollapsed | `zUnifier` (`gccCollapse = ½(id + zUnifier)`) | `gccCollapse`, `μ = 0` |
| Phase | `zUnifier` (`returnP = ½(id + σ)`) | `returnP`, `μ = 0` |
| CrossView | `zUnifier` (shared `modeReconciliation` σ) | `reconcile zUnifier`, `μ = 0` |
| GranularAmbient | `outwardAt 0 = −1` | `transmit`, `μ = 1` (`transmit_downward`) |
| Internal | `internalSelfRel (−φ)`, `μ = −φ` | `internalSelfRel (φ²)`, `μ = φ²` |
| Integration | `F₀`, `μ = −1` (`integration_broadband_is_outward`) | `internalSelfRel (φ²)` |

The four reconciliation-family types share one outward leg because they share one mirror: a
reconciliation face `reconcile σ = ½(id + σ)` **is** the symmetrization of `σ`, so the reflection it
symmetrizes is its outward leg. That is why those four looked orientation-less — the symmetrization
had already averaged the reversal away (`μ = 0` on the displacement), and only the `σ` inside it
carries the half-turn.

`internal_outward_sq_is_downward` closes the loop on the one type with `ℓ = log φ`: applying the
outward leg `internalSelfRel (−φ)` twice gives displacement multiplier `φ²` — the shipped downward
leg. And `integration_broadband_is_outward` shows the one outward face the substrate already had
(`F₀`) is exactly `outwardAt 0`.

## Verification

0-sorry, standard trio, no `native_decide`. Cascade levels above `φ` are
`SalemSystoleMinimalityTemplate`'s track and are unaffected.
-/

import RET.Convergence.CouplingLegsAndAmbientFaces
import RET.Convergence.InternalSelfRelationClosure
import RET.Convergence.MirrorFaceReconciliation
import Mathlib.Tactic

namespace RET.Convergence.CouplingOutwardLegInstantiation

open RET.Convergence.GL2ZMobiusOrbits
open RET.Convergence.EulerFormulaReturnAndDiscriminant
open RET.Convergence.CouplingLegsAndAmbientFaces
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit)
open RET.Convergence.InternalSelfRelationClosure (internalSelfRel internalSelfRel_scales_radial)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.F0BroadbandNonIdempotent (F0 F0_one)

/-! ## §1 — The leg pair at radial length `ℓ` -/

/-- The **outward leg** at radial length `ℓ`: the half turn, `exp(ℓ + iπ) = −e^ℓ`. -/
noncomputable def outwardAt (l : ℝ) : ℂ := returnMultiplier l Real.pi

/-- The **downward leg** at radial length `ℓ`: the full turn, `exp(2ℓ + 2πi) = e^{2ℓ}`. -/
noncomputable def downwardAt (l : ℝ) : ℂ := returnMultiplier (2 * l) (2 * Real.pi)

/-- **the outward leg is `−e^ℓ`.** -/
theorem outwardAt_eq (l : ℝ) : outwardAt l = -((Real.exp l : ℝ) : ℂ) := by
  unfold outwardAt returnMultiplier
  rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  ring

/-- **the downward leg is `e^{2ℓ}`.** -/
theorem downwardAt_eq (l : ℝ) : downwardAt l = ((Real.exp (2 * l) : ℝ) : ℂ) := by
  unfold downwardAt returnMultiplier
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  have hspec : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast; exact Complex.exp_two_pi_mul_I
  rw [hspec, mul_one]

/-- **building up twice is one full return, at every radial length.** -/
theorem outwardAt_sq (l : ℝ) : (outwardAt l) ^ 2 = downwardAt l := by
  rw [outwardAt_eq, downwardAt_eq, show (2 : ℝ) * l = l + l by ring, Real.exp_add]
  push_cast; ring

/-- **the outward leg reverses**: it is a negative real. -/
theorem outwardAt_reversing (l : ℝ) : (outwardAt l).re < 0 := by
  rw [outwardAt_eq]
  simp only [Complex.neg_re, Complex.ofReal_re]
  linarith [Real.exp_pos l]

/-- **the downward leg preserves**: it is a positive real. -/
theorem downwardAt_preserving (l : ℝ) : 0 < (downwardAt l).re := by
  rw [downwardAt_eq]
  simp only [Complex.ofReal_re]
  exact Real.exp_pos (2 * l)

/-! ## §2 — The two radial lengths that occur -/

theorem outwardAt_zero : outwardAt 0 = -1 := by rw [outwardAt_eq]; norm_num

theorem downwardAt_zero : downwardAt 0 = 1 := by rw [downwardAt_eq]; norm_num

theorem outwardAt_logPhi :
    outwardAt (Real.log Real.goldenRatio) = -((Real.goldenRatio : ℝ) : ℂ) := by
  rw [outwardAt_eq, Real.exp_log (by linarith [Real.one_lt_goldenRatio])]

theorem downwardAt_logPhi :
    downwardAt (Real.log Real.goldenRatio) = ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
  rw [downwardAt_eq, show (2 : ℝ) * Real.log Real.goldenRatio = Real.log (Real.goldenRatio ^ 2) by
    rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by positivity)]

/-! ## §3 — Action on the radial displacement -/

/-- A face **acts on the displacement** by `μ`: `radialDisp (f s) = μ · radialDisp s`. The
displacement is the coordinate the anchor `⟨½,0⟩` fixes. -/
def ActsOnDisp (f : ℂ → ℂ) (mu : ℝ) : Prop := ∀ s, radialDisp (f s) = mu * radialDisp s

/-! ### The reconciliation family: IRC, GCC, Phase, CrossView -/

/-- **the shared reflection `zUnifier` IS the outward leg** of every reconciliation-family
coupling: it acts on the displacement by `−1 = outwardAt 0`. A reconciliation face
`reconcile σ = ½(id+σ)` is the symmetrization of `σ`, so `σ` is the outward leg it symmetrizes. -/
theorem zUnifier_outward : ActsOnDisp zUnifier (-1) := by
  intro s
  unfold radialDisp zUnifier
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
  ring

/-- **its square is the downward leg** at `ℓ = 0`: `μ = 1`. -/
theorem zUnifier_sq_downward : ActsOnDisp (zUnifier ∘ zUnifier) 1 := by
  intro s
  simp only [Function.comp_apply]
  rw [zUnifier_outward (zUnifier s), zUnifier_outward s]
  ring

/-! ### GranularAmbient -/

/-- **`transmit` is the downward leg** at `ℓ = 0`: `μ = 1`. -/
theorem transmit_downward : ActsOnDisp transmit 1 := by
  intro s
  rw [GranularAmbientViewAsPointing.transmit_conserves_radial]
  ring

/-- **GranularAmbient's outward leg is `outwardAt 0 = −1`**, realized by `zUnifier`. -/
theorem granular_outward : ActsOnDisp zUnifier (-1) := zUnifier_outward

/-! ### Internal and Integration: the `ℓ = log φ` type -/

/-- **`internalSelfRel lam` acts on the displacement by `lam`** (shipped). -/
theorem internalSelfRel_actsOnDisp (lam : ℝ) : ActsOnDisp (internalSelfRel lam) lam :=
  internalSelfRel_scales_radial lam

/-- **Internal's OUTWARD leg**: `internalSelfRel (−φ)`, displacement multiplier `−φ`, which
is `outwardAt (log φ)`. -/
theorem internal_outward :
    ActsOnDisp (internalSelfRel (-Real.goldenRatio)) (-Real.goldenRatio) :=
  internalSelfRel_actsOnDisp _

/-- **applying Internal's outward leg twice gives the shipped downward leg** `φ²`. -/
theorem internal_outward_sq_is_downward :
    ActsOnDisp (internalSelfRel (-Real.goldenRatio) ∘ internalSelfRel (-Real.goldenRatio))
      (Real.goldenRatio ^ 2) := by
  intro s
  simp only [Function.comp_apply]
  rw [internalSelfRel_scales_radial, internalSelfRel_scales_radial]
  ring

/-- **Integration's shipped downward leg**: `internalSelfRel φ²` (the forced factor). -/
theorem integration_downward :
    ActsOnDisp (internalSelfRel (Real.goldenRatio ^ 2)) (Real.goldenRatio ^ 2) :=
  internalSelfRel_actsOnDisp _

/-- **Integration's broadband carrier IS the `ℓ = 0` outward leg.** `F₀ 1 = −1 = outwardAt 0`:
the one outward face the substrate already had, now placed. -/
theorem integration_broadband_is_outward : F0 1 = outwardAt 0 := by
  rw [F0_one, outwardAt_zero]

/-! ## §4 — Capstone -/

/-- **The outward leg, instantiated for every coupling type.**

* at any radial length `ℓ`: `outwardAt ℓ = −e^ℓ` (reversing), `downwardAt ℓ = e^{2ℓ}` (preserving),
  and `(outwardAt ℓ)² = downwardAt ℓ`;
* only `ℓ = 0` and `ℓ = log φ` occur: `(−1, 1)` and `(−φ, φ²)`;
* IRC / GCC / Phase / CrossView share the outward leg `zUnifier` (`μ = −1`), the reflection their
  common reconciliation face symmetrizes; its square is the downward leg;
* GranularAmbient's shipped `transmit` is downward (`μ = 1`), its outward leg `outwardAt 0`;
* Internal's outward leg is `internalSelfRel (−φ)`, whose square is the shipped downward `φ²`;
* Integration's broadband carrier `F₀` is exactly `outwardAt 0`. -/
theorem coupling_outward_leg_instantiation :
    (∀ l : ℝ, (outwardAt l) ^ 2 = downwardAt l) ∧
    (∀ l : ℝ, (outwardAt l).re < 0 ∧ 0 < (downwardAt l).re) ∧
    (outwardAt 0 = -1 ∧ downwardAt 0 = 1) ∧
    (outwardAt (Real.log Real.goldenRatio) = -((Real.goldenRatio : ℝ) : ℂ) ∧
      downwardAt (Real.log Real.goldenRatio) = ((Real.goldenRatio ^ 2 : ℝ) : ℂ)) ∧
    (ActsOnDisp zUnifier (-1) ∧ ActsOnDisp (zUnifier ∘ zUnifier) 1) ∧
    (ActsOnDisp transmit 1) ∧
    (ActsOnDisp (internalSelfRel (-Real.goldenRatio)) (-Real.goldenRatio) ∧
      ActsOnDisp (internalSelfRel (-Real.goldenRatio) ∘ internalSelfRel (-Real.goldenRatio))
        (Real.goldenRatio ^ 2)) ∧
    (F0 1 = outwardAt 0) :=
  ⟨outwardAt_sq, fun l => ⟨outwardAt_reversing l, downwardAt_preserving l⟩,
   ⟨outwardAt_zero, downwardAt_zero⟩, ⟨outwardAt_logPhi, downwardAt_logPhi⟩,
   ⟨zUnifier_outward, zUnifier_sq_downward⟩, transmit_downward,
   ⟨internal_outward, internal_outward_sq_is_downward⟩, integration_broadband_is_outward⟩

/-! ## Axiom footprint -/

#print axioms coupling_outward_leg_instantiation
#print axioms outwardAt_sq
#print axioms outwardAt_reversing
#print axioms zUnifier_outward
#print axioms internal_outward_sq_is_downward
#print axioms integration_broadband_is_outward

end RET.Convergence.CouplingOutwardLegInstantiation
