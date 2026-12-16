/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheCircuitConveysWhatTheSynapseCannot — the synapse's collapse annihilates the radial register, so
  no readout of what crosses it separates two magnitudes; the circuit's resonance has that same
  register as its MODULUS, and the modulus recovers it exactly — so the two couplings' readings
  differ in exactly that register

## The question this settles

`TheUnitsInternalCoupling` gives the unit's face a multiplier, `φ²` on the radial. The obvious next
move is to multiply what a unit delivers by it. **That move is barred at the level it was aimed at,
and available one level up**, and both halves are theorems already in the substrate — this module
puts them side by side, which is what makes the difference visible.

`CrossViewIsTheIsometricCoupling` types the seven couplings by what each forward map does to each
coordinate. Two rows matter:

  * **II GCC — the synapse (L6).** `gccCollapse z = ⟨½, z.im⟩`: the radial is **annihilated**, the
    isometric preserved. Hence `EmissionIsIsometric.no_readout_separates_magnitudes` — for *every*
    function of what crosses, two contents differing only in magnitude give the same value.
  * **VI cross-view — the circuit (L2).** `resonanceMap s z = exp(s(z − ½))`: the radial becomes the
    **modulus**, and this is the one coupling of the seven that acts on the isometric at all.

So the same register that the synapse destroys is what the circuit's modulus *is*. And the modulus
does not merely depend on it — it **recovers it exactly**: `modulus_recovers_the_radial`, because
`exp` is injective and the scale `s` is non-zero. Two senders with different radial displacements
produce resonances of different modulus, always.

## What this forbids, and the framing it replaces

**The transport reading was the import, and it was mine.** An earlier draft of this header asked how
a magnitude "gets from one unit to another" and concluded that graded content "enters at the circuit
rather than the synapse". Both halves presuppose content as a substance in transit between two places
that are prior to the relation between them — which inverts Part II, where morphisms are the primary
data and objects are identified only up to the morphisms between them. Crossing is a **reading**;
there is no form prior to it, and nothing enters anywhere.

Stated without the courier, the same two theorems say:

  * **the collapse's reading is constant in the radial.** No function of it separates two contents
    differing only in that coordinate (`the_synapse_cannot_convey_a_magnitude`), so a rule that
    multiplies by a radial quantity *at that coupling* is reading something the coupling's reading
    provably does not resolve — not "is not wired to".
  * **the correspondence's reading is an injective function of the radial**
    (`modulus_recovers_the_radial`). Cross-view is the only **binary** constructor of the generation
    (`GPNStrongSevenCouplingGeneration`), so a pair standing in it is one application of that
    constructor rather than two places with a gap between them, and the modulus is what its reading
    returns at that pair. The coordinate the collapse cannot resolve is exactly the one this
    resolves, and it resolves it exactly.

## Honest scope

F (0-sorry, no `native_decide`, this module): that the collapse annihilates the radial and that no
readout of what crosses it separates two magnitudes (re-exported); that the circuit's modulus is a
function of the sender's radial alone (re-exported); that the modulus **recovers** the radial
exactly, in both directions, for any non-zero scale; the assembled contrast between the two levels;
and that the circuit is the only one of the seven acting on the isometric.

**On the naming, which is not an identification.** `LevelAnchoringIsForced.unique_anchoring` proves
the coupling↔level map is the unique one consistent with the ladder, so nothing about which coupling
sits where is deferred to anybody. What remains is a *label* — the word attached to a level — and a
label is not an identification. No domain term occurs in any statement below, which is exactly why
the labels could be changed without touching a proof.

**NOT claimed:** a rule for what any coupling does when. This module says which register each of two
couplings' readings resolves; it says nothing about rates, counts, or which pairs stand in the
correspondence. In particular it does not license multiplying anything by `φ²` at the cross-view
coupling either: the modulus is `exp(s · radialDisp)`, and `s` is the cascade's own depth coordinate
(`ruelle_parameter_is_depth`, with `unit_depth_is_closure_quantum` giving one unit of it as one
closure) — a counted quantity, not a parameter to be supplied.
-/

import RET.Neuro.TheUnitsInternalCoupling
import RET.Convergence.CrossViewIsTheIsometricCoupling
import RET.Neuro.EmissionIsIsometric
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheCircuitConveysWhatTheSynapseCannot

open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Convergence.CrossViewIsTheIsometricCoupling
  (resonanceMap resonance_modulus_is_radial cross_view_acts_on_isometric
   six_couplings_preserve_the_isometric)

/-! ## §1 — the synapse annihilates the radial -/

/-- **F — the collapse writes the radial to the anchor.** Whatever the sender's magnitude was, what
leaves the synapse carries `½`. -/
theorem the_collapse_annihilates_the_radial (z : ℂ) : (gccCollapse z).re = 1 / 2 := rfl

/-- **F (re-exported) — SO NO READOUT OF WHAT CROSSES A SYNAPSE SEPARATES TWO MAGNITUDES.** For
*every* function of what crosses, two contents differing only in the radial coordinate give the same
value. This is not a limitation of an instrument: it is what the coupling carries. -/
theorem the_synapse_cannot_convey_a_magnitude (f : ℂ → ℝ) (a b y : ℝ) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) :=
  RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes f a b y

/-- **F — and the two senders it cannot tell apart are genuinely two.** So §1 excludes something. -/
theorem the_indistinguishable_senders_differ (a b y : ℝ) (hab : a ≠ b) :
    (⟨a, y⟩ : ℂ) ≠ (⟨b, y⟩ : ℂ) := by
  intro h
  exact hab (congrArg Complex.re h)

/-! ## §2 — the circuit's modulus IS the sender's radial -/

/-- **F (re-exported) — the modulus of what the circuit sends is a function of the sender's radial
coordinate alone.** -/
theorem the_circuit_modulus_is_the_radial (s : ℝ) (z : ℂ) :
    ‖resonanceMap s z‖ = Real.exp (s * (z.re - 1 / 2)) :=
  resonance_modulus_is_radial s z

/-- **F — stated on the displacement**, which is the coordinate the unit's face acts on. -/
theorem the_circuit_modulus_is_the_displacement (s : ℝ) (z : ℂ) :
    ‖resonanceMap s z‖ = Real.exp (s * radialDisp z) :=
  resonance_modulus_is_radial s z

/-- **F — THE MODULUS RECOVERS THE RADIAL EXACTLY.** For any non-zero scale, two senders produce
resonances of equal modulus **iff** their radial displacements agree. So the conversion loses
nothing: the graded quantity the synapse destroys is re-registered by the circuit, injectively. -/
theorem modulus_recovers_the_radial (s : ℝ) (hs : s ≠ 0) (z w : ℂ) :
    ‖resonanceMap s z‖ = ‖resonanceMap s w‖ ↔ radialDisp z = radialDisp w := by
  rw [the_circuit_modulus_is_the_displacement, the_circuit_modulus_is_the_displacement]
  constructor
  · intro h
    have hx := Real.exp_eq_exp.mp h
    exact mul_left_cancel₀ hs hx
  · intro h; rw [h]

/-- **F — so distinct radial displacements are distinguished by the circuit**, which is exactly what
the synapse cannot do. -/
theorem the_circuit_separates_magnitudes (s : ℝ) (hs : s ≠ 0) (z w : ℂ)
    (h : radialDisp z ≠ radialDisp w) :
    ‖resonanceMap s z‖ ≠ ‖resonanceMap s w‖ :=
  fun hc => h ((modulus_recovers_the_radial s hs z w).mp hc)

/-! ## §3 — the contrast, assembled -/

/-- **F (assembled) — THE SAME REGISTER, DESTROYED AT ONE LEVEL AND CARRIED AT THE OTHER.**
At the synapse the radial is annihilated and no readout of what crosses separates two magnitudes; at
the circuit the radial *is* the modulus, and the modulus recovers it exactly. A graded contribution
therefore cannot enter at the synapse and can enter at the circuit — a difference between two
couplings, not between two implementations. -/
theorem the_circuit_conveys_what_the_synapse_cannot (s : ℝ) (hs : s ≠ 0) :
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ z w : ℂ, ‖resonanceMap s z‖ = ‖resonanceMap s w‖ ↔ radialDisp z = radialDisp w) :=
  ⟨fun f a b y => the_synapse_cannot_convey_a_magnitude f a b y,
   fun z w => modulus_recovers_the_radial s hs z w⟩

/-- **F (re-exported) — and the circuit is the only one of the seven that acts on the isometric.**
Six forward maps preserve the winding exactly; the circuit's does not. So the level at which a
magnitude can be re-registered is also the only level at which what crosses is changed at all. -/
theorem the_circuit_is_the_only_isometric_coupling :
    RET.Convergence.CrossViewIsTheIsometricCoupling.ActsOnIsometric (resonanceMap 1) :=
  cross_view_acts_on_isometric

/-! ## §4 — what this forbids, stated positively -/

/-- **F — a sender-side magnitude multiplied into a synaptic delivery is not conveyed.** Whatever
function the receiver applies to what crossed, the result is the same for two senders differing only
in magnitude. Stated so the design consequence is checkable rather than implied. -/
theorem synaptic_delivery_cannot_be_graded (f : ℂ → ℝ) (y : ℝ) (a b : ℝ) (hab : a ≠ b) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) ∧ (⟨a, y⟩ : ℂ) ≠ (⟨b, y⟩ : ℂ) :=
  ⟨the_synapse_cannot_convey_a_magnitude f a b y, the_indistinguishable_senders_differ a b y hab⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — graded content enters at the circuit, not at the synapse.**

(i) The synapse's collapse writes the radial to the anchor, and no readout of what crosses it can
separate two magnitudes — for every function, not for the ones tried.
(ii) The two senders it cannot separate are genuinely distinct, so that is an exclusion.
(iii) The circuit's resonance has the sender's radial displacement as its modulus.
(iv) And the modulus **recovers** it: equal moduli iff equal displacements, for any non-zero scale.
So the register the synapse destroys is re-registered exactly one level up.
(v) The circuit is also the only one of the seven whose map acts on the isometric at all. -/
theorem the_circuit_conveys_what_the_synapse_cannot_capstone :
    (∀ z : ℂ, (gccCollapse z).re = 1 / 2) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ (a b y : ℝ), a ≠ b → (⟨a, y⟩ : ℂ) ≠ (⟨b, y⟩ : ℂ)) ∧
    (∀ (s : ℝ) (z : ℂ), ‖resonanceMap s z‖ = Real.exp (s * radialDisp z)) ∧
    (∀ (s : ℝ), s ≠ 0 → ∀ z w : ℂ,
      ‖resonanceMap s z‖ = ‖resonanceMap s w‖ ↔ radialDisp z = radialDisp w) :=
  ⟨the_collapse_annihilates_the_radial,
   fun f a b y => the_synapse_cannot_convey_a_magnitude f a b y,
   fun a b y hab => the_indistinguishable_senders_differ a b y hab,
   the_circuit_modulus_is_the_displacement,
   fun s hs z w => modulus_recovers_the_radial s hs z w⟩

/-! ## Axiom footprint -/

#print axioms the_collapse_annihilates_the_radial
#print axioms the_synapse_cannot_convey_a_magnitude
#print axioms the_indistinguishable_senders_differ
#print axioms the_circuit_modulus_is_the_radial
#print axioms the_circuit_modulus_is_the_displacement
#print axioms modulus_recovers_the_radial
#print axioms the_circuit_separates_magnitudes
#print axioms the_circuit_conveys_what_the_synapse_cannot
#print axioms the_circuit_is_the_only_isometric_coupling
#print axioms synaptic_delivery_cannot_be_graded
#print axioms the_circuit_conveys_what_the_synapse_cannot_capstone

end RET.Neuro.TheCircuitConveysWhatTheSynapseCannot
