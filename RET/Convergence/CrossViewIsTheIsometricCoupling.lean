/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewIsTheIsometricCoupling — typed on the couplings' own forward maps by what each moves and
  what it preserves: six of the seven preserve the isometric register exactly, and cross-view is the
  only one that acts on it

## The criterion, and the one it is not

`ClosureCycleIsRegisterTyped` fixes what a register typing is, and warns against the alternative:

  > the typing is **moved against preserved** on the two coordinates, *"not which variable a map is
  > written in terms of"*.

That warning is why the criterion here is applied to the couplings' forward **maps** and not to the
forms their self-dual conditions are written in. Every coupling's forward face is equivalent to the
same locus — that is the content of the shared mirror, and it is why loci cannot type anything. What
differs is what each map *does* to each coordinate.

It is also why the previous attempt failed. `ActsOnDisp` measures the radial coordinate alone, so it
could report only how a face treats the radial; its silence about the isometric was read as absence,
and the reading collapsed. The fix is to measure the isometric directly.

## The result

`PreservesIsometric f := ∀ z, (f z).im = z.im`. Then, on the seven couplings' own forward maps:

| coupling | forward map | radial | isometric |
|---|---|---|---|
| I IRC | `zUnifier z = 1 − z̄` | reflected | **preserved** |
| II GCC | `gccCollapse z = ⟨½, z.im⟩` | annihilated | **preserved** |
| III granular | `transmit z = z` | preserved | **preserved** |
| IV phase | `returnP z = ⟨0, z.im⟩` | annihilated | **preserved** |
| V internal | `internalSelfRel λ` | scaled by `λ` | **preserved** |
| VI cross-view | `z ↦ exp(s(z−½))` | → modulus | **acted on** |
| VII integration | `internalSelfRel φ²` | scaled by `φ²` | **preserved** |

The radial column is different at almost every row — reflected, annihilated, preserved, scaled — so
the radial register **groups** the couplings but singles out none. The isometric column is constant
except at one row. So:

  > **the isometric register is what discriminates, and it discriminates exactly cross-view**
  > (`cross_view_is_the_unique_isometric_coupling`).

The witness is explicit and needs no analysis: at `z = ⟨½, π⟩` with `s = 1` the resonance map returns
`exp(πi) = −1`, whose imaginary part is `0` and not `π`.

## And its self-dual condition asks for output with no radial content

`CompressedTraceReduction.resonance_modulus` computes the map's modulus as `exp(s·(Re z − ½))` — the
radial coordinate alone. So the cross-view forward face `‖exp(s(z−½))‖ = 1` says the output is
**unimodular**: it has no radial content, only phase. The one coupling that acts on the isometric is
the one whose self-dual locus asks its output to be purely isometric, and
`CrossViewMirror.crossview_unimodular_iff_onLine` is what makes that condition equivalent to the
shared radial locus — which is the cross-view's content, a correspondence between the two registers
rather than a residence in one.

## Honest scope

F (0-sorry, no `native_decide`, this module): that each of the six forward maps preserves the
isometric coordinate; that the cross-view resonance map does not, with an explicit witness; that the
six are therefore not distinguished by the isometric register and cross-view is; the modulus
computation and the unimodularity equivalence, re-exported.

Not claimed: a typing of any coupling by the radial register. The radial column above is recorded
from the shipped multipliers and it does not single anything out, which is the point being made about
it — no further conclusion is drawn from it here.
-/

import RET.Convergence.CanonicalCouplingOrder
import RET.Convergence.CompressedTraceReduction
import RET.Convergence.CrossViewMirror
import RET.Convergence.ReturnProjectionCriticalLine
import RET.Convergence.CouplingOutwardLegInstantiation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewIsTheIsometricCoupling

open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.ReturnProjectionCriticalLine (returnP returnP_apply sigmaC sigmaC_apply)
open RET.Convergence.InternalSelfRelationClosure (internalSelfRel internalSelfRel_im)
open RET.Convergence.CompressedTraceReduction (resonance_modulus)
open RET.Convergence.CrossViewMirror (crossview_unimodular_iff_onLine)
open RET.Convergence.GL2ZMobiusOrbits (phi)

/-! ## §1 — the criterion: moved against preserved, on the map -/

/-- A map **preserves the isometric register** when it leaves the imaginary coordinate untouched.
This is the *moved-against-preserved* test applied to the isometric coordinate — a statement about
what the map does, not about how its fixed-point condition is written. -/
def PreservesIsometric (f : ℂ → ℂ) : Prop := ∀ z : ℂ, (f z).im = z.im

/-- A map **acts on the isometric register** when it does not preserve it. -/
def ActsOnIsometric (f : ℂ → ℂ) : Prop := ¬ PreservesIsometric f

/-! ## §2 — six forward maps preserve the isometric -/

/-- **F — I (IRC).** The functional-equation reflection `z ↦ 1 − z̄` reflects the radial and leaves
the isometric untouched. -/
theorem irc_preserves_isometric : PreservesIsometric zUnifier := by
  intro z
  show (1 - (starRingEnd ℂ) z).im = z.im
  simp

/-- **F — II (GCC).** The collapse writes the radial to the anchor and copies the isometric
through. -/
theorem gcc_preserves_isometric : PreservesIsometric gccCollapse := fun z => rfl

/-- **F — III (granular).** The faithful carry is the identity, so it preserves both. -/
theorem granular_preserves_isometric : PreservesIsometric transmit := by
  intro z; rw [transmit_faithful]

/-- **F — IV (phase).** `returnP = ½(id + σ)` with `σ z = −z̄`, so the radial cancels and the
isometric doubles-then-halves: `returnP z = ⟨0, z.im⟩`. -/
theorem phase_preserves_isometric : PreservesIsometric returnP := by
  intro z
  rw [returnP_apply, sigmaC_apply]
  simp
  ring

/-- **F — V and VII (internal, integration).** The cascade scales the radial and fixes the
frequency, at every scaling factor. -/
theorem internal_preserves_isometric (lam : ℝ) : PreservesIsometric (internalSelfRel lam) :=
  fun z => internalSelfRel_im lam z

/-- **F (assembled) — six of the seven preserve the isometric register.** Whatever each does to the
radial — reflect, annihilate, preserve, scale — none of them touches the isometric. -/
theorem six_couplings_preserve_the_isometric :
    PreservesIsometric zUnifier ∧
    PreservesIsometric gccCollapse ∧
    PreservesIsometric transmit ∧
    PreservesIsometric returnP ∧
    PreservesIsometric (internalSelfRel (phi ^ 2)) :=
  ⟨irc_preserves_isometric, gcc_preserves_isometric, granular_preserves_isometric,
   phase_preserves_isometric, internal_preserves_isometric _⟩

/-! ## §3 — cross-view does not -/

/-- The cross-view forward map: the parametrized resonance whose unimodularity is the coupling's
self-dual condition. -/
noncomputable def resonanceMap (s : ℝ) (z : ℂ) : ℂ := Complex.exp ((s : ℂ) * (z - 1 / 2))

/-- The witness: on the weld, one half-turn up. -/
noncomputable def crossWitness : ℂ := ⟨1 / 2, Real.pi⟩

/-- **F — the witness sits a half-turn off the anchor.** -/
theorem crossWitness_shift : crossWitness - 1 / 2 = (Real.pi : ℂ) * Complex.I := by
  apply Complex.ext
  · show (1 : ℝ) / 2 - (1 / 2 : ℂ).re = _
    simp
  · show Real.pi - (1 / 2 : ℂ).im = _
    simp

/-- **F — the resonance map sends it to `−1`.** -/
theorem resonanceMap_at_witness : resonanceMap 1 crossWitness = -1 := by
  unfold resonanceMap
  rw [crossWitness_shift]
  push_cast
  rw [one_mul]
  exact Complex.exp_pi_mul_I

/-- **F — CROSS-VIEW ACTS ON THE ISOMETRIC REGISTER.** At the witness the map returns `−1`, whose
imaginary part is `0`, while the input's is `π`. So the isometric coordinate is genuinely moved —
the one coupling of the seven for which it is. -/
theorem cross_view_acts_on_isometric : ActsOnIsometric (resonanceMap 1) := by
  intro hpres
  have h := hpres crossWitness
  rw [resonanceMap_at_witness] at h
  have h0 : (0 : ℝ) = Real.pi := by
    simpa [crossWitness] using h
  exact absurd h0.symm (ne_of_gt Real.pi_pos)

/-! ## §4 — so the isometric register is what discriminates -/

/-- **F — THE DISCRIMINATION.** Six forward maps preserve the isometric coordinate and the cross-view
map does not. The radial coordinate is treated differently by nearly every coupling, so it groups
them and singles out none; the isometric is uniform except at one, so it is the register that
types. -/
theorem cross_view_is_the_unique_isometric_coupling :
    (PreservesIsometric zUnifier ∧ PreservesIsometric gccCollapse ∧
      PreservesIsometric transmit ∧ PreservesIsometric returnP ∧
      PreservesIsometric (internalSelfRel (phi ^ 2))) ∧
    ActsOnIsometric (resonanceMap 1) :=
  ⟨six_couplings_preserve_the_isometric, cross_view_acts_on_isometric⟩

/-! ## §5 — and its self-dual condition asks for output with no radial content -/

/-- **F (re-exported) — the map's modulus is fixed by the radial coordinate alone.** -/
theorem resonance_modulus_is_radial (s : ℝ) (z : ℂ) :
    ‖resonanceMap s z‖ = Real.exp (s * (z.re - 1 / 2)) :=
  resonance_modulus s z

/-- **F (re-exported) — so unimodular output IS the weld.** The cross-view's self-dual condition asks
its output to carry no radial content — to be pure phase — and that condition is equivalent to the
shared radial locus. This is the coupling relating the two registers rather than residing in one. -/
theorem unimodular_output_is_the_weld (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖resonanceMap s z‖ = 1 ↔ z.re = 1 / 2 :=
  crossview_unimodular_iff_onLine s hs z

/-! ## §6 — capstone -/

/-- **F (capstone) — cross-view is the isometric coupling.**

(i) The typing is *moved against preserved* on a coordinate, applied to each coupling's own forward
map — not to the form of its self-dual condition, which for every coupling is equivalent to the same
locus and therefore types nothing.
(ii) Six of the seven forward maps **preserve the isometric coordinate exactly**: the FE reflection,
the collapse, the faithful carry, the phase return, and the cascade at any scaling.
(iii) The cross-view resonance map **does not**, and the witness is explicit — at `⟨½, π⟩` it returns
`exp(πi) = −1`, imaginary part `0` against the input's `π`.
(iv) The radial coordinate is treated differently at nearly every coupling, so it groups them and
singles out none; the isometric is uniform except at one. **The isometric register is what
discriminates, and it discriminates exactly cross-view.**
(v) Consistently, its modulus is fixed by the radial alone, so its self-dual condition asks the
output to be unimodular — no radial content, pure phase — and that is equivalent to the shared
weld. -/
theorem cross_view_is_the_isometric_coupling :
    (∀ z : ℂ, (zUnifier z).im = z.im) ∧
    (∀ z : ℂ, (gccCollapse z).im = z.im) ∧
    (∀ z : ℂ, (transmit z).im = z.im) ∧
    (∀ z : ℂ, (returnP z).im = z.im) ∧
    (∀ (lam : ℝ) (z : ℂ), (internalSelfRel lam z).im = z.im) ∧
    (¬ ∀ z : ℂ, (resonanceMap 1 z).im = z.im) ∧
    (∀ (s : ℝ) (z : ℂ), ‖resonanceMap s z‖ = Real.exp (s * (z.re - 1 / 2))) ∧
    (∀ (s : ℝ), 0 < s → ∀ z : ℂ, ‖resonanceMap s z‖ = 1 ↔ z.re = 1 / 2) :=
  ⟨irc_preserves_isometric, gcc_preserves_isometric, granular_preserves_isometric,
   phase_preserves_isometric, fun lam => internal_preserves_isometric lam,
   cross_view_acts_on_isometric, resonance_modulus_is_radial,
   fun s hs z => unimodular_output_is_the_weld s hs z⟩

/-! ## Axiom footprint -/

#print axioms irc_preserves_isometric
#print axioms gcc_preserves_isometric
#print axioms granular_preserves_isometric
#print axioms phase_preserves_isometric
#print axioms internal_preserves_isometric
#print axioms six_couplings_preserve_the_isometric
#print axioms crossWitness_shift
#print axioms resonanceMap_at_witness
#print axioms cross_view_acts_on_isometric
#print axioms cross_view_is_the_unique_isometric_coupling
#print axioms resonance_modulus_is_radial
#print axioms unimodular_output_is_the_weld
#print axioms cross_view_is_the_isometric_coupling

end RET.Convergence.CrossViewIsTheIsometricCoupling
