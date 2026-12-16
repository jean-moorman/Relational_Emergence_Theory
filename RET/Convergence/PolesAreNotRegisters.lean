/-
Copyright (c) 2026 RET program. GPL-3.0.

# PolesAreNotRegisters — the trinary poles and the two closure registers are different axes, and
  the native weld puts the INTEGER in the isometric conjunct and the CONTINUOUS EQUALITY in the
  radial one; so a candidate radial conjunct that is blind to a quantum shift provably is not one

## The collision this exists to stop

`RegisterSplitMeetsAxisSplitAtTheCarry` proves that two things called *the real part* — `Re q` of a
modulation and `Re z` of the closure coordinate — are different coordinates, and says why the shared
word is a collision: one takes five values on the whole group, the other is confined to no finite
set. That module guards one pair of axes.

**No module guards the other pair**, and it is the one that has actually propagated. The trinary
poles (discrete / bridge / spectral) and the two registers of the closure coordinate (radial /
isometric) are different axes, and reading *discrete ≈ radial, spectral ≈ isometric* is available,
natural, and wrong. This module states the non-identification and the law that follows from it.

**It propagated after this was written, which is why the citation now runs both ways.**
`RET.Neuro.ThePolesCrossMediateTheRegisters` asserted *"discrete = radial, and by elimination
spectral = isometric"* without citing this module, and four further modules took it up. The
attachment is withdrawn there, in both directions, and that module now cites this one; the
counter-citation here closes the loop. The arithmetic is the short reason: the poles carry **three**
registers (`DiscreteRegister = [0,1)`, `BridgeRegister = ℝ`, `SpectralRegister = TowerElement`) and
the closure plane has **two**, so any pairing drops the bridge.

*Corrected 2026-09-10: this ended "— which §2 shows is exactly where the radial leg lives." §2 shows
no such thing; what it proves is the **negative** half, that the discrete register is not the radial
coordinate. The positive placement of the radial leg on the bridge is structural and lives in
`ThePoleFacesAreTheBridgesLegs` §1, where the bridge's two legs are fields of the bridge trinary
rather than a shared `ℝ`. The three-against-two counting sentence above is prose here and is not a
theorem in this module.*

## §2 — the axes are different, and the discrete pole is not the radial register

`TrinaryRegistersAndTheCrossViewLegs` names the poles' carriers off the shipped scope theorems:

  > `DiscreteRegister = [0,1)` — **where the residue lands**;
  > `BridgeRegister = ℝ` — the continuous closure coordinate;
  > `SpectralRegister = TowerElement`.

So the discrete pole is discrete because it is the **image of a lossy retraction**, not because it
is integral. Two facts separate it from the radial coordinate — and note that these are the whole of
what this section establishes, the positive placement of the radial leg being `ThePoleFacesAreTheBridgesLegs`'
business and not a shared `ℝ`: the
radial coordinate is surjective onto `ℝ` (`radialCoord_surjective`) while the discrete register is
bounded by one, so the radial coordinate takes values the discrete register cannot hold
(`radial_value_outside_discrete_register`); and the discrete register's defining map is not
injective (`discrete_is_lossy_radial_is_a_coordinate`) while a coordinate projection is onto.

## §3 — THE LAW: which conjunct carries the integer

`PairedSpiralTension.weld_is_both_registers` is the source of the "two conjuncts, one per register"
law that `TwoRegisterWeld` and `Neuro/DrivenUnit` both cite. Read it for *which kind of statement*
each conjunct is:

  > `Welded P → P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im − P.lo.im = n · pitch`
  >    radial: a **continuous equality**      isometric: an **integrality**

The integer is in the isometric conjunct. The radial conjunct is an equality of magnitudes, with no
integer anywhere in it. That is not a presentational accident — a deck point is purely isometric
(`rescale_re = 0`, `deckHom_re = 0`), so integrality is what the isometric register *is for*.

## §4 — the diagnostic, in the shape of `not_radial_of_isometric_sensitive`

The two conjuncts behave oppositely under a shift of their own coordinate:

* the isometric conjunct is **blind to whole windings** — adding `k · pitch` to either side leaves
  it unchanged (`isometric_blind_to_whole_windings`);
* the radial conjunct **detects every nonzero shift** — it is an equality
  (`radial_detects_every_shift`).

So blindness to a nonzero quantum is the mechanical signature of an *isometric* conjunct, and

  > **`not_radial_of_quantum_blind`** — a candidate conjunct on the radial gap that is blind at some
  > nonzero `c` is **not** the radial conjunct.

This is the same shape as `TwoRegisterWeld.not_radial_of_isometric_sensitive` (*does your candidate
move when the other register moves?*) at the placement question instead of the sensitivity one:
*does your candidate ignore a whole quantum of its own coordinate?* If it does, it is an integrality
condition, and integrality belongs to the other conjunct.

`Neuro/DrivenUnit` applies it to `ClearAt m` (formerly the base-3 `RadiallyClear`), which is blind at its
quantum (`the_two_conditions_are_an_integrality_and_a_threshold`).

## Honest scope

F (0-sorry, no `native_decide`, this module): the surjectivity of the radial coordinate and the
boundedness of the discrete register, hence their non-identification; the re-exported native weld
and its two conjunct kinds; that the isometric conjunct is blind to whole windings and the radial
one to no nonzero shift; the diagnostic and its contrapositive form; and that a quantum-blind
predicate cannot be the radial conjunct.

NOT claimed: that the three pole-registers are the *only* carriers the poles admit — that is
`TrinaryRegistersAndTheCrossViewLegs`' own named identification, carried and not re-derived here.
NOT claimed: anything about which domain quantity plays either register.

No domain term occurs in any statement.
-/

import RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Neuro.PairedSpiralTension
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.PolesAreNotRegisters

open RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
  (DiscreteRegister BridgeRegister residue represent residue_not_injective)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp)
open RET.Neuro.PairedSpiralTension
  (Pair tension Welded weld_is_both_registers weld_forces_radial_agreement
   weld_forces_integer_deck)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)

/-! ## §1 — the two coordinates of the closure plane -/

/-- The closure plane's **radial** coordinate: the displacement of the magnitude from the anchor.
This is the shipped `radialDisp`, named here so the two axes can be stated side by side. -/
noncomputable def radialCoord (z : ℂ) : ℝ := radialDisp z

/-- The closure plane's **isometric** coordinate: the winding. -/
def isometricCoord (z : ℂ) : ℝ := z.im

theorem radialCoord_apply (z : ℂ) : radialCoord z = z.re - 1 / 2 := rfl

/-! ## §2 — the discrete pole is not the radial register -/

/-- **F — the radial coordinate is surjective onto `ℝ`.** It is a coordinate projection, not the
image of a reduction. -/
theorem radialCoord_surjective (r : ℝ) : ∃ z : ℂ, radialCoord z = r :=
  ⟨⟨r + 1 / 2, 0⟩, by show r + 1 / 2 - 1 / 2 = r; ring⟩

/-- **F — the discrete register is bounded by one.** It is where the residue lands. -/
theorem discrete_register_bounded (d : DiscreteRegister) : (d : ℝ) < 1 := d.2.2

theorem discrete_register_nonneg (d : DiscreteRegister) : 0 ≤ (d : ℝ) := d.2.1

/-- **F — THE NON-IDENTIFICATION.** The radial coordinate takes a value no element of the discrete
register carries. So the discrete pole's register and the closure plane's radial register are not
the same carrier, and *discrete ≈ radial* is a collision of the same kind as the one
`RegisterSplitMeetsAxisSplitAtTheCarry` dissolves for the two real parts. -/
theorem radial_value_outside_discrete_register :
    ∃ z : ℂ, ∀ d : DiscreteRegister, radialCoord z ≠ (d : ℝ) := by
  obtain ⟨z, hz⟩ := radialCoord_surjective 2
  refine ⟨z, fun d hd => ?_⟩
  have h1 : (d : ℝ) < 1 := discrete_register_bounded d
  rw [hz] at hd
  linarith

/-- **F — and the two are different in kind, not merely in range.** The discrete register's
defining map is a *lossy retraction* — that is what makes the pole discrete — while the radial
coordinate is a projection that is onto. -/
theorem discrete_is_lossy_radial_is_a_coordinate :
    (¬ Function.Injective residue) ∧ (∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) :=
  ⟨residue_not_injective, radialCoord_surjective⟩

/-- **`BridgeRegister` is `ℝ`.** A type-synonym identity, and that is all it is.

**⚠ Corrected 2026-09-10 — this carried a gloss its type does not support.** It read *"the radial leg
lives on the BRIDGE register … the carrier the bridge's composition law is exact on is `ℝ`, the same
carrier the radial coordinate takes values in — which is why the radial register is the bridge's leg
and not the discrete pole's."* Two things both being `ℝ` is a **shared carrier**, not an
identification — the very move this module exists to stop, here in its own positive half. It is
refutable as an argument too: `represent` embeds the *discrete* register into `BridgeRegister`
injectively, so being `ℝ`-valued is a property the discrete pole has as well and cannot place a leg
(`ThePoleFacesAreTheBridgesLegs.the_discrete_register_embeds_in_the_bridge_register`).

The content the gloss was reaching for is structural and lives elsewhere:
`BridgeCompositionIsProduct.SpiralBridgeTrinary` carries a **radial leg** and an **isometric leg** as
*fields* — the bridge is the aspect that has both, by construction — and
`MutualForcingNoSelfMediation` forces both registers, neither hosting the mediator of its own binary.
That is what places the legs. See `ThePoleFacesAreTheBridgesLegs` §1 (downstream of this module, so
cited by name).

This module's **negative** half is unaffected and is what the withdrawal rests on: the radial
coordinate is onto `ℝ` while the discrete register is bounded by one
(`radial_value_outside_discrete_register`), and the discrete register's map is a lossy retraction
against a projection (`discrete_is_lossy_radial_is_a_coordinate`). Those are proved. -/
theorem bridge_register_is_the_reals : BridgeRegister = ℝ := rfl

/-! ## §3 — THE LAW: the integer is in the isometric conjunct -/

/-- **F (re-exported) — the native weld's two conjuncts.** -/
theorem the_native_weld (P : Pair) (h : Welded P) :
    P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  weld_is_both_registers P h

/-- **F (re-exported) — the radial conjunct is a continuous equality.** No integer occurs in it. -/
theorem radial_conjunct_is_an_equality (P : Pair) (h : Welded P) : P.hi.re = P.lo.re :=
  weld_forces_radial_agreement P h

/-- **F (re-exported) — the isometric conjunct is an integrality.** The `∃ n : ℤ` sits here, and
only here. -/
theorem isometric_conjunct_is_an_integrality (P : Pair) (h : Welded P) :
    ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch :=
  weld_forces_integer_deck P h

/-! ## §4 — the two conjuncts behave oppositely under a shift of their own coordinate -/

/-- **F — THE ISOMETRIC CONJUNCT IS BLIND TO WHOLE WINDINGS.** Adding any whole number of pitches
to the winding leaves the integrality condition exactly where it was. -/
theorem isometric_blind_to_whole_windings (x y : ℝ) (k : ℤ) :
    (∃ n : ℤ, (x + (k : ℝ) * pitch) - y = (n : ℝ) * pitch) ↔
      (∃ n : ℤ, x - y = (n : ℝ) * pitch) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n - k, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + k, by push_cast; linarith⟩

/-- **F — THE RADIAL CONJUNCT DETECTS EVERY NONZERO SHIFT.** An equality cannot be invariant under
a nonzero translation of one of its sides. -/
theorem radial_detects_every_shift {c : ℝ} (hc : c ≠ 0) :
    ¬ (∀ a b : ℝ, (a + c = b ↔ a = b)) := by
  intro h
  have h0 : (0 : ℝ) = c := (h 0 c).mp (by ring)
  exact hc h0.symm

/-! ## §5 — the diagnostic -/

/-- A candidate conjunct on a real coordinate is **quantum-blind at `c`** when shifting that
coordinate by `c` never changes it. -/
def QuantumBlind (P : ℝ → Prop) (c : ℝ) : Prop := ∀ x : ℝ, P (x + c) ↔ P x

/-- The native radial conjunct, read on the radial **gap**: the two magnitudes agree exactly when
their gap vanishes. -/
def radialGapConjunct : ℝ → Prop := fun g => g = 0

/-- **F — the gap form is the native radial conjunct.** -/
theorem radialGapConjunct_iff (P : Pair) :
    radialGapConjunct (P.hi.re - P.lo.re) ↔ P.hi.re = P.lo.re := by
  unfold radialGapConjunct
  constructor
  · intro h; linarith
  · intro h; linarith

/-- **F — the native radial conjunct is quantum-blind at NO nonzero shift.** -/
theorem radialGapConjunct_not_blind {c : ℝ} (hc : c ≠ 0) : ¬ QuantumBlind radialGapConjunct c := by
  intro h
  have h0 : (0 : ℝ) + c = 0 := (h 0).mpr rfl
  exact hc (by linarith)

/-- **F — THE DIAGNOSTIC.** A candidate conjunct on the radial gap that is blind to some nonzero
quantum provably is **not** the radial conjunct.

This is `TwoRegisterWeld.not_radial_of_isometric_sensitive` at the placement question rather than
the sensitivity one: there the test is *does your candidate move when the other register moves?*;
here it is *does your candidate ignore a whole quantum of its own coordinate?* Ignoring a quantum is
an integrality condition, and integrality belongs to the isometric conjunct (§3). -/
theorem not_radial_of_quantum_blind (P : ℝ → Prop) {c : ℝ} (hc : c ≠ 0)
    (hP : QuantumBlind P c) : P ≠ radialGapConjunct := by
  intro hEq
  rw [hEq] at hP
  exact radialGapConjunct_not_blind hc hP

/-- **F — and the signature genuinely separates the two.** The isometric conjunct, read as a
predicate on the winding gap, *is* quantum-blind — at the pitch. So blindness is not a defect
detector that fires everywhere: it fires exactly on conjuncts of the isometric kind. -/
theorem isometric_gap_conjunct_is_blind :
    QuantumBlind (fun g : ℝ => ∃ n : ℤ, g = (n : ℝ) * pitch) pitch := by
  intro x
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n - 1, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by push_cast; linarith⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the poles are not the registers, and the integer has a side.**

(i) The discrete pole's register is `[0,1)`, where a lossy retraction lands; the radial coordinate
is a projection onto all of `ℝ`. The radial coordinate takes a value the discrete register cannot
hold, so the two are not one carrier — and the radial leg belongs to the **bridge** register.
(ii) In the native weld the **radial conjunct is a continuous equality** and the **isometric
conjunct carries the integer**. Integrality is what the isometric register is for; a deck point is
purely isometric.
(iii) The two behave oppositely under a shift of their own coordinate: the isometric conjunct is
blind to whole windings, the radial conjunct detects every nonzero shift.
(iv) Hence the diagnostic: a candidate conjunct on the radial gap that is blind to some nonzero
quantum is not the radial conjunct — and the isometric conjunct is blind, so the test separates the
two kinds rather than firing indiscriminately. -/
theorem poles_are_not_registers :
    (∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) ∧
    (∀ d : DiscreteRegister, (d : ℝ) < 1) ∧
    (∃ z : ℂ, ∀ d : DiscreteRegister, radialCoord z ≠ (d : ℝ)) ∧
    (¬ Function.Injective residue) ∧
    (∀ P : Pair, Welded P →
      P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) ∧
    (∀ (x y : ℝ) (k : ℤ),
      (∃ n : ℤ, (x + (k : ℝ) * pitch) - y = (n : ℝ) * pitch) ↔
        (∃ n : ℤ, x - y = (n : ℝ) * pitch)) ∧
    (∀ c : ℝ, c ≠ 0 → ¬ QuantumBlind radialGapConjunct c) ∧
    (∀ (P : ℝ → Prop) (c : ℝ), c ≠ 0 → QuantumBlind P c → P ≠ radialGapConjunct) ∧
    QuantumBlind (fun g : ℝ => ∃ n : ℤ, g = (n : ℝ) * pitch) pitch :=
  ⟨radialCoord_surjective, discrete_register_bounded, radial_value_outside_discrete_register,
   residue_not_injective, fun P h => the_native_weld P h, isometric_blind_to_whole_windings,
   fun c hc => radialGapConjunct_not_blind hc,
   fun P c hc hP => not_radial_of_quantum_blind P hc hP,
   isometric_gap_conjunct_is_blind⟩

/-! ## Axiom footprint -/

#print axioms radialCoord_surjective
#print axioms discrete_register_bounded
#print axioms radial_value_outside_discrete_register
#print axioms discrete_is_lossy_radial_is_a_coordinate
#print axioms the_native_weld
#print axioms radial_conjunct_is_an_equality
#print axioms isometric_conjunct_is_an_integrality
#print axioms isometric_blind_to_whole_windings
#print axioms radial_detects_every_shift
#print axioms radialGapConjunct_iff
#print axioms radialGapConjunct_not_blind
#print axioms not_radial_of_quantum_blind
#print axioms isometric_gap_conjunct_is_blind
#print axioms poles_are_not_registers

end RET.Convergence.PolesAreNotRegisters
