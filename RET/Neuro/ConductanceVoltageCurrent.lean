/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ConductanceVoltageCurrent — the three electrical quantities are not three things: they
  are the two registers and what crosses between them

Strip each concept to what it certifies and ask whether that content is native.

**Voltage certifies** a graded, *bounded*, reference-free quantity that has no absolute value (only
differences are measurable), does not run away, returns after an event, and decides whether a
threshold is reached. That is the **isometric** coordinate — a position on the deck circle. Bounded
because a circle is; reference-free because only differences are content; and closure is reaching a
fixed phase, not a fixed magnitude.

**Conductance certifies** a non-negative *magnitude*, extensive and multiplying under composition.
That is the **radial** coordinate: positive by construction (`conductance_pos`) and multiplicative
under composition (`conductance_composes_multiplicatively`, the bridge reading being a
homomorphism).

What this module does **not** establish, and previously asserted as though it did: that a drive
cannot alter the radial coordinate. The theorem in §1 states that a winding shift leaves a radial
gap where it was — `windingShift` adds `(w·pitch)·i` to one spiral while `RadialBlocked` compares
real parts, so what is proved is that **a purely imaginary displacement does not move a real
part**. That is the independence of the two coordinates. `conductance` does not occur in its
statement, and it places no constraint on actions that are not winding shifts. A drive-dependent
radial coordinate is therefore neither constructed nor excluded here; see the Honest scope.

**Current certifies** what actually crosses a boundary, carrying a sign. Natively that is the
emitted winding increment: what crosses a coupling is the winding and its sign and **never a
magnitude** (`EmissionIsIsometric`). This has a sharp consequence that is not a restatement —
**no readout of what crosses can separate two conductances** (`current_cannot_report_conductance`):
current alone underdetermines conductance, exactly as the classical account requires two of the
three to fix the third.

**Why they are irreducibly three-from-two.** Neither register mediates its own binary
(`MutualForcingNoSelfMediation`), so voltage and conductance cannot be reduced to one another, and
the relation combining them is a *bridge* — a total correspondence across registers — not an
identity inside one. The two registers are also structurally distinguishable, not merely labelled:
the isometric admissible values are separated by a whole pitch while the radial disagreements come
arbitrarily small (`registers_are_lattice_versus_continuum`).

## Where this account DIFFERS from the classical one, and it is not a gap

Classically the *sign* of a current depends on the state, through the driving force `V − E_rev`.
Natively the step's sign is a **type**, invariant (`SenseIsATypeNotAState`), and what depends on the
state is the *effect*: the same signed step advances to closure or wraps the circle depending on
where the phase is. So RET locates the reversal content in the **wrap of the deck circle** rather
than in a per-channel voltage parameter. That is a structural difference and it is stated here as
one, not smoothed over.

Likewise, gating enters through whether `D + w` reaches closure, not through a voltage-dependent
open probability. The widths `w` are quantised to `1/n` (`gate_widths_are_unit_fractions`), which is
a constraint the classical account has no analogue for.

## Honest scope

F (0-sorry, this module): positivity and multiplicativity of the radial coordinate; the
independence of the two coordinates under a winding shift; that what crosses is a function of the
winding alone and separates no magnitudes; the lattice-versus-continuum distinction between the
registers; the unit-fraction widths; and that closure requires both registers.

**NOT established, and asserted in prose here until 2026-08-31 as though it were:** that the radial
coordinate cannot be altered by a drive. What is proved is invariance under `windingShift`
specifically — an imaginary displacement against a real part — which is coordinate independence and
not a prohibition; every action that is not a winding shift is untouched by it. The earlier reading
overreached in both directions at once: it is not what the type says, and the classical fact it
claimed to recover ("conductance changes only by trafficking and plasticity, never by the voltage
across it") holds of leak and ligand-gated conductance but **not** of voltage-gated conductance,
which is altered by the drive by definition. So a drive-dependent radial coordinate is outside this
module rather than refuted by it, and nothing here bars one.

IDENTIFIED (the readings, and they are what make this an account rather than a list): that voltage
*is* the isometric coordinate, conductance *is* the radial one, and current *is* what crosses. Each
is justified by the certification analysis above and by the derived consequences, not by
formalisation. No theorem below names a domain quantity — which is also why no theorem below can
carry a claim about conductance, and why the §1 docstring could drift from its type unchecked.
-/

import RET.Neuro.BlockadeKindsExhaust
import RET.Neuro.ReturnLegConfinement
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ConductanceVoltageCurrent

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos group_law)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (scale_composite_is_product pitch)
open RET.Neuro.PairedSpiralTension (Pair Welded weld_forces_radial_agreement weld_forces_integer_deck)
open RET.Neuro.TwoRegisterBlockade (RadialBlocked windingShift)
open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order reR gate_width_cos)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1 — conductance: the radial coordinate -/

/-- **Conductance**: the radial coordinate read as a scale. -/
noncomputable def conductance (s : ℝ) : ℝ := scaleAddress s

/-- **F — conductance is strictly positive.** Not a sign convention: a scale is an exponential of a
coordinate, so it cannot vanish or reverse. -/
theorem conductance_pos (s : ℝ) : 0 < conductance s := scaleAddress_pos s

/-- **F — conductances compose multiplicatively.** Composing radial advances multiplies the scales,
which is the bridge reading being a homomorphism rather than a stipulation about how conductances
combine. This is the extensivity the classical quantity has. -/
theorem conductance_composes_multiplicatively {n : ℕ} (d : Fin n → ℝ) :
    conductance (∑ k, d k) = ∏ k, conductance (d k) :=
  scale_composite_is_product d

/-- **F — and pairwise.** -/
theorem conductance_add (s t : ℝ) : conductance (s + t) = conductance s * conductance t :=
  group_law s t

/-- **F — a winding shift leaves the radial gap where it was.** `windingShift` displaces one spiral
by `(w·pitch)·i` and `RadialBlocked` compares real parts, so this is the independence of the two
coordinates: a purely imaginary displacement does not move a real part.

It carries no claim about what *else* might move the radial coordinate, and `conductance` does not
occur in its statement. The name it previously had — `conductance_unchanged_by_any_drive` — promised
both, and neither is in the type. -/
theorem radial_gap_invariant_under_winding_shift (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-! ## §2 — current: what crosses, and what it cannot carry -/

/-- **F — what crosses is a function of the winding alone.** Two contents with the same winding are
indistinguishable in what they emit. -/
theorem current_is_winding_alone (z w : ℂ) :
    z.im = w.im ↔ gccCollapse z = gccCollapse w :=
  RET.Neuro.EmissionIsIsometric.emission_is_a_function_of_winding_alone z w

/-- **F — and no readout of it separates two conductances.** For *every* function of what crosses,
two contents differing only in magnitude give the same value. So current alone underdetermines
conductance — which is why the classical account needs two of the three quantities to fix the
third. Not a limitation of an instrument: a theorem about what the coupling carries. -/
theorem current_cannot_report_conductance (f : ℂ → ℝ) (a b y : ℝ) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) :=
  RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes f a b y

/-! ## §3 — the two registers are structurally distinct, not two labels -/

/-- **F — the isometric register is a lattice and the radial register is a continuum.** Admissible
isometric values are separated by a whole pitch, so nothing lies between two of them; radial
disagreements come arbitrarily small. Voltage-as-phase is therefore quantised in its *closure*
condition while conductance-as-scale is graded — and that asymmetry is derived, not assigned. -/
theorem registers_are_lattice_versus_continuum :
    (∀ n m : ℤ, n ≠ m → pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) :=
  ⟨RET.Neuro.TwoSpikeKindsForced.isometric_values_are_separated,
   RET.Neuro.TwoSpikeKindsForced.radial_values_are_dense⟩

/-- **F — neither register mediates its own binary.** The radial pair's mediator is absent from the
reals and the isometric pair's from the rationals, so the two are irreducibly two and whatever
relates them is a bridge across registers rather than an identity within one. -/
theorem no_register_self_mediates :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2)) :=
  ⟨RET.Convergence.MutualForcingNoSelfMediation.no_real_radial_mediator,
   RET.Convergence.MutualForcingNoSelfMediation.no_rational_isometric_mediator⟩

/-! ## §4 — closure needs both, and the widths are quantised -/

/-- **F — an event requires both registers to be clear.** Conductance agreement *and* an integer
winding gap: neither alone closes. A single-variable account of excitability is therefore missing a
conjunct, not merely coarse. -/
theorem closure_needs_both_registers (P : Pair) (h : Welded P) :
    P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  ⟨weld_forces_radial_agreement P h, weld_forces_integer_deck P h⟩

/-- **F — the gate widths are unit fractions.** A modulation of order `n` advances the phase by
exactly `1/n`, so the quantities that move the voltage-analogue are quantised — a constraint with
no counterpart in a continuous conductance account. -/
theorem gate_widths_are_unit_fractions :
    ∀ q ∈ units, Real.cos (2 * Real.pi * (1 / (order q : ℝ))) = reR q := gate_width_cos

/-- **F — and every advance is at most half a turn.** No single modulation carries the phase more
than halfway, for any real whatsoever — so no one input can drive an event from rest. -/
theorem no_single_drive_exceeds_half : ∀ x : ℝ, RET.Neuro.ReturnLegConfinement.width x ≤ 1 / 2 :=
  RET.Neuro.ReturnLegConfinement.width_le_half

/-! ## §5 — capstone -/

/-- **F (capstone) — the three quantities as the two registers and what crosses.**

(i) Conductance is the radial coordinate: positive and multiplicative under composition, with the
two coordinates independent under a winding shift.
(ii) Current is what crosses: a function of the winding alone, and no readout of it separates two
conductances.
(iii) The registers are structurally distinct — lattice against continuum — and neither mediates
its own binary, so they are irreducibly two.
(iv) An event needs both clear, and the phase advances come in unit fractions, none exceeding half
a turn. -/
theorem conductance_voltage_current :
    (∀ s : ℝ, 0 < conductance s) ∧
    (∀ s t : ℝ, conductance (s + t) = conductance s * conductance t) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ),
      f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ P : Pair, Welded P →
      P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) ∧
    (∀ x : ℝ, RET.Neuro.ReturnLegConfinement.width x ≤ 1 / 2) :=
  ⟨conductance_pos, conductance_add, radial_gap_invariant_under_winding_shift,
   current_cannot_report_conductance, closure_needs_both_registers,
   no_single_drive_exceeds_half⟩

/-! ## Axiom footprint -/

#print axioms conductance_pos
#print axioms conductance_composes_multiplicatively
#print axioms conductance_add
#print axioms radial_gap_invariant_under_winding_shift
#print axioms current_is_winding_alone
#print axioms current_cannot_report_conductance
#print axioms registers_are_lattice_versus_continuum
#print axioms no_register_self_mediates
#print axioms closure_needs_both_registers
#print axioms gate_widths_are_unit_fractions
#print axioms no_single_drive_exceeds_half
#print axioms conductance_voltage_current

end RET.Neuro.ConductanceVoltageCurrent
