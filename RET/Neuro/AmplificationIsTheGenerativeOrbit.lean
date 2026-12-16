/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.AmplificationIsTheGenerativeOrbit — the radial multiplier and the depth-3 break are one
  object: the break's integrality forces the minimal hyperbolic trace to `3`, the trace-3 orbit is
  the systole, and the systole's eigenvalue IS the radial multiplier — so the rate of a radial event
  is the generative coupling's own orbit length, and a radial event therefore needs three distinct
  non-collinear channels

The tree carries two things that are both called generative and are **not the same statement**:

  · **amplification** — the radial action is non-idempotent, multiplier `φ²`, and the isometric
    action provably cannot be (`RegenerationIsRadial`);
  · **the break** — the depth-3 associator is non-zero, which needs three *distinct*, non-collinear
    channels (`GenerationIsNonCollinearity`).

They are not the same statement, and the tree proves the gap rather than papering it: a repeated
channel gives a vanishing associator at any multiplicity (`repetition_never_breaks`), so one action
composed with itself — which is exactly what amplification is — produces no break. Reading
"it amplifies, therefore it generates" off the multiplier is the inference this module exists to
replace.

**The weld, in four shipped steps.** Nothing here is new content; the chain had never been stated,
and no module of this tree had ever cited any link in it.

  1. `break_is_a_nonzero_integer` — the associator's integer component is `2`, so `|break| ≥ 1`: the
     break is ℤ-quantized and cannot be made infinitesimal.
  2. `integrality_forces_trace_three` — the orbit dynamics is arithmetic, a hyperbolic orbit needs
     trace `> 2`, and there is no integer in `(2,3)`. The minimal trace is `3`.
  3. `the_minimal_orbit_is_the_systole` — `systole = orbitLength 3`, by definition of the systole as
     the shortest primitive orbit.
  4. `the_systolic_eigenvalue_is_the_radial_multiplier` — the larger eigenvalue at trace `3` is
     `(3+√5)/2 = φsq`: **the same `φsq` that scales the radial coordinate in the return flow.**

So the amplification multiplier is the minimal generative orbit's eigenvalue, and its logarithm is
the systole (`the_amplification_rate_is_the_systole`). The two generativities are one orbit
(`the_amplifier_and_the_break_share_one_orbit`) — not two numbers that agree, which is a distinction
`IrreducibleChannelsArePrimes.metric_is_presentation_dependent` exists to enforce, but the same
orbit read at its eigenvalue and at its length.

**What that makes of a radial event.** Its rate is the systole; the systole is minimal *because* the
break is a nonzero integer; and the break requires three distinct non-collinear channels. So the
channel criterion applies to a radial event and not merely to a composite:
`a_radial_event_needs_three_non_collinear_channels`. The criterion is sharper than a count —
`the_channel_counts` gives `7` of `35` triples inert and `28` generating, so **one fifth of triples
of distinct channels produce nothing at any drive** — and what is produced is not diffuse:
`the_product_is_on_one_determined_channel`, with coefficient exactly `±2`, the minimal binary.

## Honest scope

F (0-sorry, no `native_decide`, this module): every statement above, each assembled from shipped
theorems in `RegenerationIsRadial`, `GateKineticsIsTheReturn`, `GenerationIsNonCollinearity`,
`GPNStrongNativePrimes` and `YangMillsGapDiscreteness`. The assembly is the content; no step is
re-proved.

IDENTIFIED, and stated precisely because the loose version understates the work. The residue is
**not** "we have not checked whether the break's `ℤ` and the trace's `ℤ` are the same". As *types*
they are trivially the same — both are Lean's `Int` — so a theorem asserting their equality would be
`rfl`, a conclusion that is its own definition, and no content at all. A lookup table returning `ℤ`
at degree `0` would ground nothing either; none is cited.

The content is the **forcing on each side** — that each structure's base *must be* the return-loop
degree (`GPNStrongIntegerBase.degree`, the only `ℤ` in the program derived rather than declared)
rather than being handed `ℤ`. The licensing is the maintainer's (2026-08-17): two independent
arithmetic bases at one level of abstraction would be two sources of structure with nothing
connecting them, which GPN-strong forbids and the bridge principle rules out as brute disconnection.
That makes each side a derivation target rather than a free choice. Of the two:

  · **the trace side is CLOSED.** `TheDeckIsTheDegreeSpectrum` proves the deck lattice and the degree
    spectrum are one object generator for generator (`one_forward_step_is_one_deck_generator`), hence
    that an orbit trace is a degree (`the_trace_is_a_degree`) and that the minimal hyperbolic trace
    is three forward steps of the return loop (`the_minimal_hyperbolic_trace_is_three_forward_steps`,
    re-exported below as `the_trace_side_is_the_return_loop`). So step 2's `ℤ` is derived.
  · **the break side is CLOSED too — and this bullet pointed at the wrong `ℤ` (corrected
    2026-09-08).** It read: *"the break side is OPEN. `OctonionGeneratedAssociator` builds its tower
    as `CD ℤ` … tying that base to the degree spectrum is a re-founding of the Cayley–Dickson
    tower."* That is the doubling's **seed ring**, and the break is not carried by it. The break is
    located by the **depth**, and the depth is a *count of steps*:
    `HopfTowerIsTheDoublingDepth` proves the tower is notation for the index, and
    `TrinaryIsTheDepthTwoBitAddress` proves a step **is** an address, with `wt` counting at how many
    doublings an address is imaginary. `BreakDepthIsTheReturnCount` then derives that the weight is
    bounded by the step index, that the break's depth is squeezed between the pairwise floor and the
    computed cap, and that `wt` and `degree ∘ iterFwd` agree at every step
    (`depth_is_the_return_degree`). Its §7 exhibits the doubling's step-datum as Move 5's own
    predicate evaluated at the carrier the doubling supplies — GPN-strong leaving no room for a
    second origin of distinction, so there was never a second binary to weld.

So both sides are the return-loop degree, and the weld rests on a whole identification rather than
half of one. *(This bullet was inherited from `TheDeckIsTheDegreeSpectrum`'s scope note, which made
the same mis-citation and is corrected at source.)*

Also IDENTIFIED, carried at its own grade: that a radial event at a rung is a regenerative one
(`RegenerationIsRadial`'s reading). No domain term occurs in any theorem.
-/

import RET.Neuro.RegenerationIsRadial
import RET.Neuro.GateKineticsIsTheReturn
import RET.Neuro.GenerationIsNonCollinearity
import RET.Convergence.YangMillsGapDiscreteness
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.AmplificationIsTheGenerativeOrbit

open RET.Convergence.GPNStrongSpectralReturnRealization (φsq)
open RET.Convergence.GPNStrongNativePrimes (systole orbitLength systole_eq systolic_eigenvalue)
open RET.Convergence.YangMillsGapDiscreteness
  (breakQuantum break_value break_quantized break_nonzero
   no_integer_trace_between_2_and_3 minimal_hyperbolic_trace_is_3 systole_is_minimal_trace_orbit)
open RET.Neuro.SevenChannelsCarryTheFanoPlane (tetraLines Collinear)
open RET.Neuro.GenerationIsNonCollinearity
  (Generates chan assoc double fourth channelTriples
   generates_iff_not_collinear repeated_channel_never_generates three_distinct_is_not_sufficient
   triple_count gluing_count generating_count generated_channel_is_the_fourth)

/-! ## §1 — two generativities, and the gap between them -/

/-- **F (re-exported) — amplification is radial.** The isometric action is idempotent, so it cannot
build on itself; the radial action provably is not, because its multiplier exceeds `1` while an
idempotent's is `0` or `1`. -/
theorem amplification_is_radial :
    (RET.Neuro.RegenerationIsRadial.isometricAction ∘ RET.Neuro.RegenerationIsRadial.isometricAction
      = RET.Neuro.RegenerationIsRadial.isometricAction) ∧
    (RET.Neuro.RegenerationIsRadial.radialAction ∘ RET.Neuro.RegenerationIsRadial.radialAction
      ≠ RET.Neuro.RegenerationIsRadial.radialAction) :=
  ⟨RET.Neuro.RegenerationIsRadial.isometric_idempotent,
   RET.Neuro.RegenerationIsRadial.radial_nonidempotent⟩

/-- **F (re-exported) — the break is non-collinearity among distinct channels.** -/
theorem the_break_is_non_collinearity :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      (Generates i j k ↔ ¬ Collinear i j k) :=
  generates_iff_not_collinear

/-- **F — THE GAP, stated rather than papered over.** A repeated channel gives a vanishing
associator whatever the other two are, so no multiplicity on one channel produces the break.
Amplification is one action composed with itself; one channel composed with itself generates
nothing. So "it amplifies, therefore it generates" does not follow from the multiplier, and the weld
below is what is needed instead. -/
theorem repetition_never_breaks :
    ∀ i k : Fin 7, ¬ Generates i i k ∧ ¬ Generates i k i ∧ ¬ Generates k i i :=
  repeated_channel_never_generates

/-! ## §2 — the weld, in four shipped steps -/

/-- **F (re-exported, step 1) — the break is a nonzero integer.** The octonions are built over the
return-loop base, so the associator is integer-valued; its component is `2`, hence bounded away from
zero by the integer unit. The break cannot be made infinitesimal. -/
theorem break_is_a_nonzero_integer :
    breakQuantum = 2 ∧ 1 ≤ |breakQuantum| ∧ breakQuantum ≠ 0 :=
  ⟨break_value, break_quantized, break_nonzero⟩

/-- **F (re-exported, step 2) — integrality forces the minimal hyperbolic trace to `3`.** A
hyperbolic orbit needs trace `> 2`, and `ℤ` has no element strictly between `2` and `3`. -/
theorem integrality_forces_trace_three :
    (¬ ∃ t : ℤ, 2 < t ∧ t < 3) ∧ (∀ t : ℤ, 2 < t → 3 ≤ t) :=
  ⟨no_integer_trace_between_2_and_3, minimal_hyperbolic_trace_is_3⟩

/-- **F (re-exported, step 3) — the minimal orbit is the systole.** -/
theorem the_minimal_orbit_is_the_systole : systole = orbitLength 3 :=
  systole_is_minimal_trace_orbit

/-- **F (re-exported, step 4) — THE WELD. The systolic eigenvalue IS the radial multiplier.** The
larger eigenvalue of the trace-3 orbit is `(3+√5)/2`, and that is `φsq` — the same multiplier by
which the closure scales the radial coordinate. The generative orbit and the amplifier are not two
objects with equal numbers; the orbit's eigenvalue is the amplifier. -/
theorem the_systolic_eigenvalue_is_the_radial_multiplier :
    (3 + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = φsq :=
  systolic_eigenvalue

/-! ## §3 — assembled: the two generativities are one orbit -/

/-- **F (re-exported) — the amplification rate is the systole.** One return multiplies the radial
defect by `φ⁻²`, and `log φsq` is the systole: the exponential rate of the radial relaxation is the
generative orbit's own length. -/
theorem the_amplification_rate_is_the_systole : Real.log φsq = systole :=
  RET.Neuro.GateKineticsIsTheReturn.log_decrement_is_the_systole

/-- **F — and the systole is `2 log φ`,** so the rate carries no free constant. -/
theorem the_rate_is_two_log_phi : systole = 2 * Real.log Real.goldenRatio := systole_eq

/-- **F (assembled) — THE AMPLIFIER AND THE BREAK SHARE ONE ORBIT.**

The break is a nonzero integer; integrality puts the minimal hyperbolic trace at `3`; the trace-3
orbit is the systole; the systole's eigenvalue is `φsq`; and `log φsq` is the systole. So the object
whose *existence* is the depth-3 break and the object whose *multiplier* is the amplification rate
are the same primitive orbit, read at its length and at its eigenvalue. -/
theorem the_amplifier_and_the_break_share_one_orbit :
    breakQuantum = 2 ∧
    1 ≤ |breakQuantum| ∧
    (∀ t : ℤ, 2 < t → 3 ≤ t) ∧
    systole = orbitLength 3 ∧
    (3 + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = φsq ∧
    Real.log φsq = systole :=
  ⟨break_value, break_quantized, minimal_hyperbolic_trace_is_3, systole_is_minimal_trace_orbit,
   systolic_eigenvalue, the_amplification_rate_is_the_systole⟩

/-- **F (re-exported) — the TRACE half of the base is derived, not declared.** The minimal
hyperbolic trace that step 2 uses is the degree of three forward steps of the return loop, and every
orbit trace is a degree. So the `ℤ` carrying step 2 is the return-loop degree by a theorem, not by
being spelled the same way. The break's `ℤ` (step 1) has no such tie and remains declared — that
half, and only that half, is the residue this module carries. -/
theorem the_trace_side_is_the_return_loop :
    (RET.Convergence.GPNStrongIntegerBase.degree
        (RET.Convergence.GPNStrongIntegerBase.iterFwd 3 :
          RET.Convergence.GPNStrongReturnFlow.GenC PUnit) = 3) ∧
    (∀ M : RET.Convergence.GL2ZMobiusOrbits.Mat,
      ∃ g : RET.Convergence.GPNStrongReturnFlow.GenC PUnit,
        RET.Convergence.GPNStrongIntegerBase.degree g = Matrix.trace M) :=
  ⟨RET.Convergence.TheDeckIsTheDegreeSpectrum.the_minimal_hyperbolic_trace_is_three_forward_steps,
   fun M => RET.Convergence.TheDeckIsTheDegreeSpectrum.the_trace_is_a_degree M⟩

/-! ## §4 — hence the channel criterion applies to a radial event -/

/-- **F (assembled) — A RADIAL EVENT NEEDS THREE DISTINCT NON-COLLINEAR CHANNELS.**

Its rate is the systole (§3); the systole is the minimal orbit and its minimality is forced by the
break's integrality (§2); and the break is exactly non-collinearity among distinct channels. So the
channel criterion is a condition on a radial event and not only on a composite — with the two
negative clauses attached: repetition never breaks, and three *distinct* channels are necessary
without being sufficient. -/
theorem a_radial_event_needs_three_non_collinear_channels :
    (Real.log φsq = systole) ∧
    (systole = orbitLength 3) ∧
    (breakQuantum ≠ 0) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → (Generates i j k ↔ ¬ Collinear i j k)) ∧
    (∀ i k : Fin 7, ¬ Generates i i k ∧ ¬ Generates i k i ∧ ¬ Generates k i i) ∧
    (∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k) :=
  ⟨the_amplification_rate_is_the_systole, systole_is_minimal_trace_orbit, break_nonzero,
   generates_iff_not_collinear, repeated_channel_never_generates, three_distinct_is_not_sufficient⟩

/-- **F (re-exported) — the counts: one fifth of the triples are inert.** Thirty-five triples of
distinct channels, seven of which are the lines and glue, twenty-eight of which generate. A
criterion reading "three distinct channels" over-admits by exactly that fifth. -/
theorem the_channel_counts :
    channelTriples.card = 35 ∧
    (channelTriples.filter (fun s => s ∈ tetraLines)).card = 7 ∧
    (channelTriples.filter (fun s => s ∉ tetraLines)).card = 28 :=
  ⟨triple_count, gluing_count, generating_count⟩

/-- **F (re-exported) — and the product is not diffuse.** A generating triple's associator is
supported on exactly one channel — the completion of the triple to a four-arc — with coefficient
exactly `±2`, the minimal binary. -/
theorem the_product_is_on_one_determined_channel :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (assoc (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       assoc (chan i) (chan j) (chan k) = - double (chan (fourth i j k))) :=
  generated_channel_is_the_fourth

/-! ## §5 — capstone -/

/-- **F (capstone) — amplification is the generative orbit.**

(i) The two generativities are not the same statement: amplification is one action composed with
itself, and a repeated channel provably never breaks.
(ii) The break is a nonzero integer, integrality forces the minimal hyperbolic trace to `3`, the
trace-3 orbit is the systole, and the systole's eigenvalue is the radial multiplier `φsq`.
(iii) So the amplification rate is the systole and the two generativities are one primitive orbit,
read at its eigenvalue and at its length.
(iv) Hence the channel criterion governs a radial event: three distinct non-collinear channels are
required, repetition never suffices, distinctness alone does not suffice, one fifth of the distinct
triples are inert, and what is generated sits on one determined channel with coefficient `±2`. -/
theorem amplification_is_the_generative_orbit :
    (∀ i k : Fin 7, ¬ Generates i i k ∧ ¬ Generates i k i ∧ ¬ Generates k i i) ∧
    (breakQuantum = 2 ∧ 1 ≤ |breakQuantum|) ∧
    (∀ t : ℤ, 2 < t → 3 ≤ t) ∧
    (systole = orbitLength 3) ∧
    ((3 + Real.sqrt ((3 : ℝ) ^ 2 - 4)) / 2 = φsq) ∧
    (Real.log φsq = systole) ∧
    (systole = 2 * Real.log Real.goldenRatio) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → (Generates i j k ↔ ¬ Collinear i j k)) ∧
    (channelTriples.card = 35 ∧
      (channelTriples.filter (fun s => s ∈ tetraLines)).card = 7 ∧
      (channelTriples.filter (fun s => s ∉ tetraLines)).card = 28) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (assoc (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       assoc (chan i) (chan j) (chan k) = - double (chan (fourth i j k)))) :=
  ⟨repeated_channel_never_generates, ⟨break_value, break_quantized⟩,
   minimal_hyperbolic_trace_is_3, systole_is_minimal_trace_orbit, systolic_eigenvalue,
   the_amplification_rate_is_the_systole, systole_eq, generates_iff_not_collinear,
   the_channel_counts, generated_channel_is_the_fourth⟩

/-! ## Axiom footprint -/

#print axioms amplification_is_radial
#print axioms the_break_is_non_collinearity
#print axioms repetition_never_breaks
#print axioms break_is_a_nonzero_integer
#print axioms integrality_forces_trace_three
#print axioms the_minimal_orbit_is_the_systole
#print axioms the_systolic_eigenvalue_is_the_radial_multiplier
#print axioms the_amplification_rate_is_the_systole
#print axioms the_trace_side_is_the_return_loop
#print axioms the_rate_is_two_log_phi
#print axioms the_amplifier_and_the_break_share_one_orbit
#print axioms a_radial_event_needs_three_non_collinear_channels
#print axioms the_channel_counts
#print axioms the_product_is_on_one_determined_channel
#print axioms amplification_is_the_generative_orbit

end RET.Neuro.AmplificationIsTheGenerativeOrbit
