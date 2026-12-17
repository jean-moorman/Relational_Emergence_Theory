/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheRealizationIsTheSpiral — the collapse's realization by `gccCollapse` keeps the isometric
  coordinate and the section's by `transmit` moves nothing, while the return loop's winding is purely
  isometric; the spiral is their sum, its two contributions land in disjoint coordinates, and the
  discharge of the weld theorem's antecedent (for generated content, ζ-free) holds at every winding

## Re-founded 2026-10-06 — the realization is the carry: the rung, its scale view, and the winding

Content does not sit off the weld: the weld is the bridge's reconciliation of the two registers'
binary content, and content off it would carry an external referent. So generated content's
within-rung position is not a coordinate, and the radial content is the **rung**. §2b builds the
realization on that target (`carryPoint n g := (n, gccCollapse (winding g))`):

* the realized content is the reconciliation's own output, on the weld, with no external referent
  (`carryPoint_is_reconciled`, `carryPoint_self_relates`);
* one completed passage advances the rung once — `+1` on the carried count read from outside, the
  factor `φ²` on the scale reading from within (`one_advance_two_readings`, `the_rung_scale_view`);
* the winding is the return loop's, one pitch per step and fixed by the closure
  (`carryPoint_forward_step`, `carryPoint_respects_closure`);
* the realization is exactly the two counts (`carryPoint_eq_iff`).

That the rung is the number of returns taken in the traversal from the bedrock is
`ThePassageCountIsTheReturnCount`, downstream.

**§3–§8 are superseded.** `spiral c q g := collapseWitness c q + winding g` takes its radial
coordinate from `IdempotentLawForcesTheFaceMultiplier.rad`, the displacement from one rung's weld with
the bedrock at a free `c`; see that module's 2026-10-06 audit. They are kept because
`TheChannelsReadOneCoordinate`, `TheArrowsEndsForceTheReflection` and `TheSinkReadingIsTheSourceReading`
still consume them. §1 and §2 are unaffected.

## What this closes

`SpectralGPNStrongInstantiation`'s antecedent is discharged on `ℂ` against `gccCollapse`;
generation is defined on `GenF` (`GeneratedTermsAreRealizedOnTheWeld`); and
`IdempotentLawForcesTheFaceMultiplier` builds `collapseWitness`, which intertwines both and is not
radially blind. That module records one thing about it: *"It is isometrically constant, so it does
not carry the isometric register."*

This module supplies the isometric register, and the supply is forced at every step.

## The collapse and the section keep the isometric coordinate

For **any** realization of the collapse by `gccCollapse` and the section by `transmit`:

  · the collapse **preserves the frequency** (`gccCollapse_im`), so `(R (gccF q)).im = (R q).im`
    (`no_realization_of_the_collapse_moves_the_isometric`);
  · the section **conserves everything** (`transmit_faithful`), so `R (granularF q) = R q` outright
    (`no_realization_of_the_section_moves_the_isometric`);
  · and the collapse after the section keeps the isometric coordinate on `ℂ`
    (`the_collapse_after_the_section_keeps_the_isometric`).

`EachCouplingActsOnItsPredecessorsOutput.theReturn` does act on the isometric register: at every view
`T ≠ A` it sends the whole-pitch windings of `ambientCarry` to `0` in `IsometricRegister`
(`EachCouplingActsOnItsPredecessorsOutput.the_return_closes_the_intermixed_content`).

## The isometric coordinate is the return loop's own count, uniquely

The return loop supplies it. `GPNStrongIntegerBase` derives `ℤ` from Nothing as the **degree** of
the return loop — `+1` per forward step, `−1` per return, `0` at the bedrock weld — and
`TheDeckIsTheDegreeSpectrum` places it on the deck as `winding g = deckHom (degree g)`, which is
**purely isometric**: `winding_re_zero` gives `(winding g).re = 0` (`deckHom_re`).

Nothing is chosen there either. `the_isometric_leg_is_unique`: any map on the return cascade that
vanishes at the bedrock and at the seed, advances by one deck generator per forward step and one back
per return, **is** `winding`. Those four conditions are the return loop's own step counts, shipped;
there is no second map meeting them.

## Hence the spiral, and the two registers do not interfere

  > `spiral c q g := collapseWitness c q + winding g`

`collapseWitness` contributes only to the real part (`collapseWitness_im = 0`) and `winding` only to
the imaginary one (`winding_re_zero`), so the two land in **disjoint coordinates**
(`the_two_registers_do_not_interfere`) — the same structure that makes the bedrock's two pole actions
commute in `IRCVertexSelfRelations.the_poles_commute`. That the closure coordinate is irreducibly
two-parameter is `BridgeCompositionIsProduct`'s spiral, forced by
`MutualForcingNoSelfMediation`: neither register hosts the mediator of its own binary.

Then, **at every winding**, the spiral intertwines the collapse, the section, and the generator as
their composite (§4); and, **at every coupling term**, one forward step of the return loop advances it
by exactly one deck generator, a return moves it one back, and the closure `fwd ∘ ret = id` moves it
not at all (§5).

## The discharge, carrying both registers

`spiral_generated_content_has_no_external_referent`: for every generated term, every winding and every
bedrock scale, the realized content has no external referent and is the self-relation, hence on the
weld. The conclusion is **uniform in the isometric register** — the winding contributes no radial part
(`refutes_the_winding_carrying_radial_content`), so it can neither create the conclusion nor destroy
it. And the realization is now non-blind in **both** registers: it separates the bedrock from its
collapse radially and distinct windings isometrically (`spiral_separates_in_both_registers`).

`collapseWitness` is recovered as the spiral's bedrock fibre (`collapseWitness_is_the_bedrock_fibre`,
`spiral c q GenC.irc = collapseWitness c q`) — it was the winding-zero slice, not a lesser map.

## What is proved (0-sorry, no `native_decide`)

Every statement below. §1 the two no-movement theorems, over an arbitrary realization, and the
collapse after the section keeping the isometric coordinate on `ℂ`; §2 the winding's two coordinates
and its uniqueness on the return cascade; §3 the spiral, its coordinates and its radial displacement; §4 the three intertwinings, at every winding, and the pair's determination;
§5 the return-loop steps and the closure's invariance, at every coupling term; §6 non-blindness in both
registers and their non-interference; §7 the discharge, at every winding; §8 four refutations.

No domain term occurs in any statement.
-/

import RET.Convergence.IdempotentLawForcesTheFaceMultiplier
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheRealizationIsTheSpiral

open Complex
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongReturnFlow (GenC ReturnRel)
open RET.Convergence.SevenCouplingTower (TowerLevel)
open RET.Convergence.GPNStrongFullCouplingLaws
  (GenF GenF.mk gccF granularF integrationF gccF_idem)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re gccCollapse_im gccCollapse_idempotent)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit transmit_faithful)
open RET.Convergence.GPNStrongIntegerBase
  (degree degree_irc degree_fwd degree_ret degree_surjective)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (winding winding_irc one_forward_step_is_one_deck_generator
   one_return_step_is_one_deck_generator_back winding_respects_closure
   every_deck_point_is_a_winding)
open RET.Convergence.TheReturnRetractsToTheWeld (deckHom_re winding_re_zero)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos deckHom deckHom_injective)
open RET.Convergence.IdempotentLawForcesTheFaceMultiplier
  (Realizes RadiallyBlind rad rad_gccF rad_granularF rad_integrationF rad_bedrock
   collapseWitness collapseWitness_re collapseWitness_im collapseWitness_radialDisp)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent spectral_instantiation)
open RET.Convergence.WeldTheorem (SelfRelates selfRelates_iff_onWeld selfRelates_on_weld)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)

variable {α : Type}

theorem pitch_ne_zero : pitch ≠ 0 := ne_of_gt pitch_pos

/-! ## §1 — the collapse and the section keep the isometric coordinate

The collapse preserves the frequency and the section conserves everything, so any realization of the
collapse by `gccCollapse` and of the section by `transmit` keeps the isometric coordinate along them,
and so does the collapse after the section on `ℂ`. -/

/-- **F — NO REALIZATION OF THE COLLAPSE MOVES THE ISOMETRIC COORDINATE.** The collapse welds the
prior/posterior scale role and preserves the frequency (`gccCollapse_im`), so whatever map realizes
it inherits that: the isometric coordinate at a collapsed term is the isometric coordinate at the
term. -/
theorem no_realization_of_the_collapse_moves_the_isometric
    {R : GenF α → ℂ} (hR : Realizes gccF gccCollapse R) (q : GenF α) :
    (R (gccF q)).im = (R q).im := by
  rw [hR q, gccCollapse_im]

/-- **F — AND NO REALIZATION OF THE SECTION MOVES ANYTHING AT ALL.** The section transmits its
argument unchanged (`transmit_faithful`), so a realization of it is constant along the section — both
coordinates, not merely the isometric one. -/
theorem no_realization_of_the_section_moves_the_isometric
    {R : GenF α → ℂ} (hR : Realizes granularF transmit R) (q : GenF α) :
    R (granularF q) = R q := by
  rw [hR q, transmit_faithful]

/-- **F — the collapse after the section keeps the isometric coordinate**, on `ℂ`. -/
theorem the_collapse_after_the_section_keeps_the_isometric (s : ℂ) :
    (gccCollapse (transmit s)).im = s.im := by
  rw [transmit_faithful]; rfl

/-- **F (assembled) — the collapse and the section keep the isometric coordinate.** For every
realization of the collapse by `gccCollapse` and the section by `transmit`, the collapse keeps the
isometric coordinate and the section moves nothing; on `ℂ` the collapse after the section keeps the
isometric coordinate. -/
theorem the_collapse_and_the_section_keep_the_isometric
    {R : GenF α → ℂ} (hgcc : Realizes gccF gccCollapse R)
    (hsec : Realizes granularF transmit R) :
    (∀ q : GenF α, (R (gccF q)).im = (R q).im) ∧
    (∀ q : GenF α, R (granularF q) = R q) ∧
    (∀ s : ℂ, (gccCollapse (transmit s)).im = s.im) :=
  ⟨fun q => no_realization_of_the_collapse_moves_the_isometric hgcc q,
   fun q => no_realization_of_the_section_moves_the_isometric hsec q,
   the_collapse_after_the_section_keeps_the_isometric⟩

/-! ## §2 — the isometric coordinate is the return loop's own count, and it is unique -/

/-- **F — the winding carries no radial part.** The deck generator is `pitch·i`, purely imaginary, so
the return loop's count contributes nothing to the scale role. -/
theorem winding_re (g : GenC α) : (winding g).re = 0 := winding_re_zero g

/-- **F — and its isometric part is the degree, in pitches.** `winding g = deckHom (degree g)` and
`deckHom n = n·(pitch·i)`, so the imaginary coordinate is the return loop's net step count times the
pitch. -/
theorem winding_im (g : GenC α) : (winding g).im = (degree g : ℝ) * pitch := by
  show (deckHom (degree g)).im = (degree g : ℝ) * pitch
  simp [deckHom]

/-- **F — the bedrock's winding vanishes**, in both coordinates. -/
theorem winding_irc_zero : (winding (GenC.irc : GenC α)) = 0 := winding_irc

/-- **F — and so does the seed's.** The raw ambient seed is at the deck's zero, like the bedrock: the
degree counts return-loop steps, and the seed has taken none. -/
theorem winding_raw (a : α) : (winding (GenC.raw a : GenC α)) = 0 := by
  show deckHom (degree (GenC.raw a : GenC α)) = 0
  show deckHom (0 : ℤ) = 0
  exact map_zero deckHom

/-- **F — THE ISOMETRIC LEG IS UNIQUE.** Any map on the return cascade that vanishes at the bedrock
and at the seed, advances by exactly one deck generator per forward step, and moves one back per
return, **is** the winding. The four conditions are the return loop's own step counts — shipped as
`winding_irc`, `one_forward_step_is_one_deck_generator`,
`one_return_step_is_one_deck_generator_back` — so there is no second map meeting them and nothing was
selected in taking this one. -/
theorem the_isometric_leg_is_unique (W : GenC α → ℂ)
    (h0 : W GenC.irc = 0)
    (hraw : ∀ a : α, W (GenC.raw a) = 0)
    (hf : ∀ (L : TowerLevel) (x : GenC α), W (GenC.fwd L x) = W x + (pitch : ℂ) * Complex.I)
    (hr : ∀ (L : TowerLevel) (x : GenC α), W (GenC.ret L x) = W x - (pitch : ℂ) * Complex.I) :
    ∀ g : GenC α, W g = winding g := by
  intro g
  induction g with
  | irc => rw [h0, winding_irc_zero]
  | raw a => rw [hraw a, winding_raw a]
  | fwd L x ih => rw [hf L x, ih, one_forward_step_is_one_deck_generator]
  | ret L x ih => rw [hr L x, ih, one_return_step_is_one_deck_generator_back]

/-- **F — the winding itself meets the four conditions**, so the uniqueness is not vacuous. -/
theorem winding_meets_the_conditions :
    (winding (GenC.irc : GenC α) = 0) ∧
    (∀ a : α, winding (GenC.raw a : GenC α) = 0) ∧
    (∀ (L : TowerLevel) (x : GenC α),
      winding (GenC.fwd L x) = winding x + (pitch : ℂ) * Complex.I) ∧
    (∀ (L : TowerLevel) (x : GenC α),
      winding (GenC.ret L x) = winding x - (pitch : ℂ) * Complex.I) :=
  ⟨winding_irc_zero, winding_raw,
   fun L x => one_forward_step_is_one_deck_generator L x,
   fun L x => one_return_step_is_one_deck_generator_back L x⟩

/-! ## §2b — THE CARRY REALIZATION: the rung, its scale view, and the winding

Generated content's radial content is its **rung**: the number of completed passages, carried as `+1`
per passage read from outside and as the factor `φ²` per passage on the scale reading from within
(`one_advance_two_readings`). Its within-rung position is not a coordinate: the bridge's reconciliation
places it, so the realized content is the collapse's own output (`carryPoint_is_reconciled`) and lies on
the weld (`carryPoint_re`). Its isometric content is the return loop's winding (`carryPoint_im`). The
realization is determined by the two counts and separates them (`carryPoint_eq_iff`). -/

/-- The **carry realization**: the rung `n`, and the winding as the reconciliation places it. -/
noncomputable def carryPoint (n : ℕ) (g : GenC α) : ℤ × ℂ := ((n : ℤ), gccCollapse (winding g))

@[simp] theorem carryPoint_fst (n : ℕ) (g : GenC α) : (carryPoint n g).1 = (n : ℤ) := rfl

/-- **F — the realized content lies on the weld.** -/
theorem carryPoint_re (n : ℕ) (g : GenC α) : (carryPoint n g).2.re = 1 / 2 := gccCollapse_re _

/-- **F — its isometric coordinate is the winding's degree, in pitches.** -/
theorem carryPoint_im (n : ℕ) (g : GenC α) : (carryPoint n g).2.im = (degree g : ℝ) * pitch := by
  show (gccCollapse (winding g)).im = (degree g : ℝ) * pitch
  rw [gccCollapse_im, winding_im]

/-- **F — the realized content is the reconciliation's own output**, so the reconciliation moves
nothing in it, and neither does the section. -/
theorem carryPoint_is_reconciled (n : ℕ) (g : GenC α) :
    gccCollapse (carryPoint n g).2 = (carryPoint n g).2 ∧ transmit (carryPoint n g).2 = (carryPoint n g).2 :=
  ⟨gccCollapse_idempotent _, transmit_faithful _⟩

/-- **F — it carries no external referent and is the self-relation.** -/
theorem carryPoint_self_relates (n : ℕ) (g : GenC α) :
    NoExternalReferent (carryPoint n g).2 ∧ SelfRelates (carryPoint n g).2 :=
  ⟨(spectral_instantiation _).2.mpr (carryPoint_re n g),
   (selfRelates_iff_onWeld _).mpr (carryPoint_re n g)⟩

/-- **F — the rung's scale view: rung `n` reads `(φ²)^n`.** -/
theorem the_rung_scale_view (n : ℕ) :
    scaleAddress (n : ℝ) =
      (RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2) ^ n := by
  induction n with
  | zero =>
      simpa using RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_zero'
  | succ k ih =>
      push_cast
      rw [RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.group_law, ih,
        RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection.scaleAddress_one]
      ring

/-- **F — ONE ADVANCE, TWO READINGS.** A completed passage advances the rung once: read from outside it
adds `1` to the carried count, read from within it multiplies the scale by `φ²`; the realized content
stays where the reconciliation places it. -/
theorem one_advance_two_readings (n : ℕ) (g : GenC α) :
    (carryPoint (n + 1) g).1 = (carryPoint n g).1 + 1 ∧
    scaleAddress ((n + 1 : ℕ) : ℝ) =
      scaleAddress (n : ℝ) *
        RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2 ∧
    (carryPoint (n + 1) g).2 = (carryPoint n g).2 := by
  refine ⟨by simp, ?_, rfl⟩
  rw [the_rung_scale_view, the_rung_scale_view]
  ring

/-- **F — a forward step of the return loop advances the realized winding by one pitch.** -/
theorem carryPoint_forward_step (n : ℕ) (L : TowerLevel) (g : GenC α) :
    (carryPoint n (GenC.fwd L g)).2 = (carryPoint n g).2 + (pitch : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [carryPoint_re, Complex.add_re, carryPoint_re]; simp
  · rw [carryPoint_im, Complex.add_im, carryPoint_im, degree_fwd]; simp; ring

/-- **F — and a return step moves it one pitch back.** -/
theorem carryPoint_return_step (n : ℕ) (L : TowerLevel) (g : GenC α) :
    (carryPoint n (GenC.ret L g)).2 = (carryPoint n g).2 - (pitch : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [carryPoint_re, Complex.sub_re, carryPoint_re]; simp
  · rw [carryPoint_im, Complex.sub_im, carryPoint_im, degree_ret]; simp; ring

/-- **F — the return loop's closure moves the realization not at all.** -/
theorem carryPoint_respects_closure (n : ℕ) {a b : GenC α} (h : ReturnRel a b) :
    carryPoint n a = carryPoint n b := by
  unfold carryPoint; rw [winding_respects_closure h]

/-- **F — THE REALIZATION IS THE TWO COUNTS.** Two realized points agree exactly when their rungs and
their windings' degrees agree. -/
theorem carryPoint_eq_iff (n m : ℕ) (g h : GenC α) :
    carryPoint n g = carryPoint m h ↔ n = m ∧ degree g = degree h := by
  constructor
  · intro e
    have h1 : (n : ℤ) = m := congrArg (fun p : ℤ × ℂ => p.1) e
    have h2 : (carryPoint n g).2.im = (carryPoint m h).2.im := congrArg (fun p : ℤ × ℂ => p.2.im) e
    rw [carryPoint_im, carryPoint_im] at h2
    refine ⟨by exact_mod_cast h1, ?_⟩
    have := mul_right_cancel₀ pitch_ne_zero h2
    exact_mod_cast this
  · rintro ⟨rfl, hd⟩
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · rw [carryPoint_re, carryPoint_re]
    · rw [carryPoint_im, carryPoint_im, hd]

/-- **F (assembled) — the carry realization.** Realized content is the reconciliation's own output, on
the weld, with no external referent; its rung advances once per passage, `+1` from outside and `φ²` from
within; its winding is the return loop's, moved one pitch per step and not at all by the closure; and
the realization is exactly the two counts. -/
theorem the_carry_realization :
    (∀ (n : ℕ) (g : GenC α), (carryPoint n g).2.re = 1 / 2 ∧
      (carryPoint n g).2.im = (degree g : ℝ) * pitch) ∧
    (∀ (n : ℕ) (g : GenC α), gccCollapse (carryPoint n g).2 = (carryPoint n g).2) ∧
    (∀ (n : ℕ) (g : GenC α), NoExternalReferent (carryPoint n g).2) ∧
    (∀ (n : ℕ) (g : GenC α), (carryPoint (n + 1) g).1 = (carryPoint n g).1 + 1 ∧
      scaleAddress ((n + 1 : ℕ) : ℝ) =
        scaleAddress (n : ℝ) *
          RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2) ∧
    (∀ (n : ℕ) (L : TowerLevel) (g : GenC α),
      (carryPoint n (GenC.fwd L g)).2 = (carryPoint n g).2 + (pitch : ℂ) * Complex.I) ∧
    (∀ (n : ℕ) (a b : GenC α), ReturnRel a b → carryPoint n a = carryPoint n b) ∧
    (∀ (n m : ℕ) (g h : GenC α), carryPoint n g = carryPoint m h ↔ n = m ∧ degree g = degree h) :=
  ⟨fun n g => ⟨carryPoint_re n g, carryPoint_im n g⟩, fun n g => (carryPoint_is_reconciled n g).1,
   fun n g => (carryPoint_self_relates n g).1,
   fun n g => ⟨(one_advance_two_readings n g).1, (one_advance_two_readings n g).2.1⟩,
   carryPoint_forward_step, fun n a b h => carryPoint_respects_closure n h, carryPoint_eq_iff⟩

/-! ## §3 — the spiral: the two cascades' contributions, in disjoint coordinates -/

/-- **The spiral realization**: the coupling cascade's radial content placed on the closure
coordinate, plus the return loop's winding. The closure coordinate is two-parameter
(`BridgeCompositionIsProduct`) because neither register mediates its own binary
(`MutualForcingNoSelfMediation`), and this is that coordinate with each register supplied by its own
cascade. -/
noncomputable def spiral (c : ℝ) (q : GenF α) (g : GenC α) : ℂ :=
  collapseWitness c q + winding g

/-- **F — the radial coordinate is the coupling term's alone.** The winding contributes nothing to it. -/
@[simp] theorem spiral_re (c : ℝ) (q : GenF α) (g : GenC α) :
    (spiral c q g).re = 1 / 2 + rad c q := by
  show (collapseWitness c q).re + (winding g).re = 1 / 2 + rad c q
  rw [collapseWitness_re, winding_re]
  ring

/-- **F — and the isometric coordinate is the winding's alone.** The coupling term contributes nothing
to it. -/
@[simp] theorem spiral_im (c : ℝ) (q : GenF α) (g : GenC α) :
    (spiral c q g).im = (degree g : ℝ) * pitch := by
  show (collapseWitness c q).im + (winding g).im = (degree g : ℝ) * pitch
  rw [collapseWitness_im, winding_im]
  ring

/-- **F — so the radial displacement is exactly the coupling term's radial coordinate.** -/
theorem spiral_radialDisp (c : ℝ) (q : GenF α) (g : GenC α) :
    radialDisp (spiral c q g) = rad c q := by
  unfold radialDisp
  rw [spiral_re]
  ring

/-- **F — `collapseWitness` IS the spiral's bedrock fibre.** The earlier witness was the winding-zero
slice of this one, not a lesser map: at the bedrock of the return loop the isometric coordinate is
zero, which is exactly what it recorded. -/
theorem collapseWitness_is_the_bedrock_fibre (c : ℝ) (q : GenF α) :
    spiral c q (GenC.irc : GenC α) = collapseWitness c q := by
  show collapseWitness c q + winding (GenC.irc : GenC α) = collapseWitness c q
  rw [winding_irc_zero, add_zero]

/-! ## §4 — the spiral intertwines the couplings, at EVERY winding -/

/-- **F — the spiral realizes the COLLAPSE, at every winding.** The collapse sends the radial
coordinate to the anchor and preserves the frequency; the spiral's radial coordinate at a collapsed
term is `rad c (gccF q) = 0` and its isometric coordinate is untouched, which is exactly that. -/
theorem spiral_intertwines_the_collapse (c : ℝ) (g : GenC α) :
    Realizes gccF gccCollapse (fun q => spiral c q g) := by
  intro q
  apply Complex.ext
  · show (spiral c (gccF q) g).re = (gccCollapse (spiral c q g)).re
    rw [spiral_re, rad_gccF, gccCollapse_re]
    ring
  · show (spiral c (gccF q) g).im = (gccCollapse (spiral c q g)).im
    rw [gccCollapse_im, spiral_im, spiral_im]

/-- **F — and the SECTION, at every winding.** The section conserves everything, and the spiral is
constant along it in both coordinates. -/
theorem spiral_intertwines_the_section (c : ℝ) (g : GenC α) :
    Realizes granularF transmit (fun q => spiral c q g) := by
  intro q
  rw [transmit_faithful]
  apply Complex.ext
  · show (spiral c (granularF q) g).re = (spiral c q g).re
    rw [spiral_re, rad_granularF, spiral_re]
  · show (spiral c (granularF q) g).im = (spiral c q g).im
    rw [spiral_im, spiral_im]

/-- **F — and the GENERATOR's output is the collapse of the section's output**, at every winding, by
the integration clause of `radOn` (`rad_integrationF`). -/
theorem spiral_intertwines_the_generator (c : ℝ) (g : GenC α) (q : GenF α) :
    spiral c (integrationF q) g = gccCollapse (transmit (spiral c q g)) := by
  rw [transmit_faithful]
  apply Complex.ext
  · show (spiral c (integrationF q) g).re = (gccCollapse (spiral c q g)).re
    rw [spiral_re, rad_integrationF, gccCollapse_re]
    ring
  · show (spiral c (integrationF q) g).im = (gccCollapse (spiral c q g)).im
    rw [gccCollapse_im, spiral_im, spiral_im]

/-- **F — the pair determines the realization.** Any assignment whose radial displacement is the
coupling term's radial coordinate and whose isometric coordinate is the winding's **is** the spiral.
With §1 (the couplings supply no isometric content) and §2 (the winding is the unique isometric leg),
nothing in the construction was selected. -/
theorem the_spiral_is_determined (c : ℝ) (S : GenF α → GenC α → ℂ)
    (hrad : ∀ (q : GenF α) (g : GenC α), radialDisp (S q g) = rad c q)
    (hiso : ∀ (q : GenF α) (g : GenC α), (S q g).im = (winding g).im)
    (q : GenF α) (g : GenC α) : S q g = spiral c q g := by
  apply Complex.ext
  · have h := hrad q g
    unfold radialDisp at h
    rw [spiral_re]
    linarith
  · rw [hiso q g, winding_im, spiral_im]

/-! ## §5 — the return loop's steps move the spiral, at EVERY coupling term -/

/-- **F — one forward step of the return loop advances the spiral by exactly one deck generator.**
Purely isometric: the radial coordinate is untouched. -/
theorem forward_step_advances_the_spiral (c : ℝ) (q : GenF α) (L : TowerLevel) (g : GenC α) :
    spiral c q (GenC.fwd L g) = spiral c q g + (pitch : ℂ) * Complex.I := by
  show collapseWitness c q + winding (GenC.fwd L g)
      = collapseWitness c q + winding g + (pitch : ℂ) * Complex.I
  rw [one_forward_step_is_one_deck_generator]
  ring

/-- **F — and a return moves it one generator back.** -/
theorem return_step_moves_the_spiral_back (c : ℝ) (q : GenF α) (L : TowerLevel) (g : GenC α) :
    spiral c q (GenC.ret L g) = spiral c q g - (pitch : ℂ) * Complex.I := by
  show collapseWitness c q + winding (GenC.ret L g)
      = collapseWitness c q + winding g - (pitch : ℂ) * Complex.I
  rw [one_return_step_is_one_deck_generator_back]
  ring

/-- **F — and the return-flow closure moves it not at all.** `fwd ∘ ret = id` is `+1 − 1 = 0` read on
the spiral, so the isometric leg descends through the closed cascade exactly as the radial leg
descends through the coupling quotient. Both registers are quotient-compatible. -/
theorem closure_moves_the_spiral_not_at_all (c : ℝ) (q : GenF α) {a b : GenC α}
    (h : ReturnRel a b) : spiral c q a = spiral c q b := by
  show collapseWitness c q + winding a = collapseWitness c q + winding b
  rw [winding_respects_closure h]

/-- **F — and every deck point is realized on the spiral**, at every coupling term: the isometric leg
is onto the whole lattice, from `degree_surjective`. -/
theorem every_deck_point_is_on_the_spiral (c : ℝ) (q : GenF α) (n : ℤ) :
    ∃ g : GenC α, spiral c q g = collapseWitness c q + deckHom n := by
  obtain ⟨g, hg⟩ := every_deck_point_is_a_winding (α := α) n
  exact ⟨g, by show collapseWitness c q + winding g = _; rw [hg]⟩

/-! ## §6 — both registers are carried, and they do not interfere -/

/-- **F — THE TWO REGISTERS DO NOT INTERFERE.** Changing the coupling term moves only the radial
coordinate; changing the winding moves only the isometric one. The two cascades touch disjoint
coordinates, which is why their sum is a two-register coordinate rather than a mixture — the same
structure that makes the bedrock's two pole actions commute. -/
theorem the_two_registers_do_not_interfere (c : ℝ) (q q' : GenF α) (g g' : GenC α) :
    (spiral c q g).im = (spiral c q' g).im ∧
    (spiral c q g).re = (spiral c q g').re := by
  constructor
  · rw [spiral_im, spiral_im]
  · rw [spiral_re, spiral_re]

/-- **F — the spiral is NOT radially blind**, at any non-zero bedrock scale and every winding: the
bedrock's radial displacement is the scale itself. -/
theorem spiral_is_not_radially_blind (c : ℝ) (hc : c ≠ 0) (g : GenC α) :
    ¬ RadiallyBlind (fun q : GenF α => spiral c q g) := by
  intro hb
  have h := hb (GenF.mk (Gen.irc : Gen α))
  rw [spiral_radialDisp, rad_bedrock] at h
  exact hc h

/-- **F — and it separates radially**: the bedrock and its collapse have different radial
displacements, at every winding. -/
theorem spiral_separates_radially (c : ℝ) (hc : c ≠ 0) (g : GenC α) :
    radialDisp (spiral c (GenF.mk (Gen.irc : Gen α)) g) ≠
      radialDisp (spiral c (gccF (GenF.mk (Gen.irc : Gen α))) g) := by
  rw [spiral_radialDisp, spiral_radialDisp, rad_gccF, rad_bedrock]
  exact hc

/-- **F — THE SPIRAL IS NOT ISOMETRICALLY CONSTANT.** One forward step of the return loop changes the
isometric coordinate by exactly one pitch, which is non-zero. This is what `collapseWitness` could not
do, and it is supplied by the other cascade rather than by any coupling. -/
theorem spiral_is_not_isometrically_constant (c : ℝ) (q : GenF α) (L : TowerLevel) (g : GenC α) :
    (spiral c q (GenC.fwd L g)).im ≠ (spiral c q g).im := by
  rw [spiral_im, spiral_im, degree_fwd]
  intro h
  have : pitch = 0 := by push_cast at h; linarith
  exact pitch_ne_zero this

/-- **F — and it separates isometrically at the bedrock too**, exhibited rather than left abstract:
one forward step from the return loop's bedrock lands one pitch up. -/
theorem spiral_separates_isometrically (c : ℝ) (q : GenF α) :
    (spiral c q (GenC.fwd TowerLevel.irc (GenC.irc : GenC α))).im ≠
      (spiral c q (GenC.irc : GenC α)).im :=
  spiral_is_not_isometrically_constant c q TowerLevel.irc GenC.irc

/-- **F (assembled) — THE REALIZATION CARRIES BOTH REGISTERS.** It is radially non-blind and
separates the bedrock from its collapse; it is isometrically non-constant and separates the return
loop's steps; and the two registers do not interfere. -/
theorem spiral_separates_in_both_registers (c : ℝ) (hc : c ≠ 0) (g : GenC α) (q : GenF α) :
    (¬ RadiallyBlind (fun q : GenF α => spiral c q g)) ∧
    (radialDisp (spiral c (GenF.mk (Gen.irc : Gen α)) g) ≠
      radialDisp (spiral c (gccF (GenF.mk (Gen.irc : Gen α))) g)) ∧
    ((spiral c q (GenC.fwd TowerLevel.irc (GenC.irc : GenC α))).im ≠
      (spiral c q (GenC.irc : GenC α)).im) ∧
    (∀ q' : GenF α, (spiral c q g).im = (spiral c q' g).im) :=
  ⟨spiral_is_not_radially_blind c hc g, spiral_separates_radially c hc g,
   spiral_separates_isometrically c q,
   fun q' => (the_two_registers_do_not_interfere c q q' g g).1⟩

/-! ## §7 — the discharge, at every winding -/

/-- **F — the collapse's image on the spiral sits at the anchor**, at every winding and every bedrock
scale. The isometric coordinate is free and the radial one is pinned. -/
theorem spiral_collapse_image_re (c : ℝ) (q : GenF α) (g : GenC α) :
    (spiral c (gccF q) g).re = 1 / 2 := by
  rw [spiral_re, rad_gccF]
  ring

/-- **F — SO IT CARRIES NO EXTERNAL REFERENT**, at every winding. Its prior and posterior scale roles
coincide: there is no other for it to relate to. -/
theorem spiral_collapse_image_has_no_external_referent (c : ℝ) (q : GenF α) (g : GenC α) :
    NoExternalReferent (spiral c (gccF q) g) :=
  (spectral_instantiation (spiral c (gccF q) g)).2.mpr (spiral_collapse_image_re c q g)

/-- **F — and it IS the self-relation.** -/
theorem spiral_collapse_image_selfRelates (c : ℝ) (q : GenF α) (g : GenC α) :
    SelfRelates (spiral c (gccF q) g) :=
  (selfRelates_iff_onWeld _).mpr (spiral_collapse_image_re c q g)

/-- **F — THE DISCHARGE, FOR EVERY GENERATED TERM AND EVERY WINDING.** A generated term is an
integration output, whose radial coordinate is `0` (`rad_integrationF`); its realization therefore sits
at the anchor, carries no external referent, and is the self-relation — at every winding and every
bedrock scale. -/
theorem spiral_generated_content_has_no_external_referent
    (c : ℝ) {q : GenF α} (h : GeneratedTerm q) (g : GenC α) :
    (spiral c q g).re = 1 / 2 ∧
    NoExternalReferent (spiral c q g) ∧
    SelfRelates (spiral c q g) := by
  obtain ⟨p, rfl⟩ := h
  have hre : (spiral c (integrationF p) g).re = 1 / 2 := by rw [spiral_re, rad_integrationF]; ring
  exact ⟨hre, (spectral_instantiation _).2.mpr hre, (selfRelates_iff_onWeld _).mpr hre⟩

/-- **F — hence generated content is on the weld**, through the native closure, at every winding. -/
theorem spiral_generated_content_is_on_the_weld
    (c : ℝ) {q : GenF α} (h : GeneratedTerm q) (g : GenC α) :
    (spiral c q g).re = 1 / 2 :=
  selfRelates_on_weld _ (spiral_generated_content_has_no_external_referent c h g).2.2

/-! ## §8 — false variants, refuted -/

/-- **F — the winding carries NO radial content.** So adding the isometric register can neither
create the §7 conclusion nor destroy it: the discharge is about the coupling term's radial coordinate
and the return loop's count contributes nothing there. -/
theorem refutes_the_winding_carrying_radial_content (g : GenC α) : (winding g).re = 0 :=
  winding_re g

/-- **F — the spiral is not the bedrock fibre in disguise.** It differs from `collapseWitness` at
every non-bedrock winding, so the isometric register is genuinely added rather than renamed. -/
theorem refutes_the_spiral_being_collapseWitness (c : ℝ) (q : GenF α) :
    spiral c q (GenC.fwd TowerLevel.irc (GenC.irc : GenC α)) ≠ collapseWitness c q := by
  intro h
  have him : (spiral c q (GenC.fwd TowerLevel.irc (GenC.irc : GenC α))).im
      = (collapseWitness c q).im := by rw [h]
  rw [collapseWitness_im, spiral_im, degree_fwd, degree_irc] at him
  have : pitch = 0 := by push_cast at him; linarith
  exact pitch_ne_zero this

/-- **F — a realization of the collapse by `gccCollapse` whose isometric coordinate moved along the
collapse does not exist**, because the collapse preserves the frequency. -/
theorem refutes_the_collapse_moving_the_isometric
    {R : GenF α → ℂ} (hR : Realizes gccF gccCollapse R) :
    ¬ ∃ q : GenF α, (R (gccF q)).im ≠ (R q).im := by
  rintro ⟨q, hq⟩
  exact hq (no_realization_of_the_collapse_moves_the_isometric hR q)

/-- **F — and the closure does not destroy the winding.** `fwd ∘ ret = id` leaves the spiral exactly
where it was, so the isometric register survives the return flow's own closure: the weld carries, it
does not erase. -/
theorem refutes_the_closure_destroying_the_winding (c : ℝ) (q : GenF α) (L : TowerLevel)
    (x : GenC α) : spiral c q (GenC.fwd L (GenC.ret L x)) = spiral c q x :=
  closure_moves_the_spiral_not_at_all c q (ReturnRel.close L x)

/-! ## §9 — capstone -/

/-- **F (capstone) — the realization is the spiral.**

(i) In any realization of the collapse by `gccCollapse` and the section by `transmit`, the collapse
preserves the isometric coordinate and the section conserves everything.
(ii) The isometric register is the return loop's own count. It contributes purely imaginarily, and it
is **unique**: any map vanishing at the bedrock and the seed, advancing by one deck generator per
forward step and one back per return, is the winding.
(iii) The spiral is their sum. Its radial coordinate is the coupling term's alone, its isometric
coordinate the winding's alone, and the two do not interfere.
(iv) At **every** winding it intertwines the collapse, the section, and the generator as their
composite; at **every** coupling term the return loop's forward step advances it by one deck
generator, a return moves it one back, and the closure moves it not at all.
(v) It separates in **both** registers — the bedrock from its collapse radially, distinct windings
isometrically — and it is determined by those two data.
(vi) So for every generated term, every winding and every bedrock scale, the realized content sits at
the anchor, carries no external referent, and is the self-relation, hence on the weld. The discharge
is uniform in the isometric register, and the register is carried. -/
theorem the_realization_is_the_spiral :
    (∀ {R : GenF α → ℂ}, Realizes gccF gccCollapse R →
      ∀ q : GenF α, (R (gccF q)).im = (R q).im) ∧
    (∀ {R : GenF α → ℂ}, Realizes granularF transmit R →
      ∀ q : GenF α, R (granularF q) = R q) ∧
    (∀ W : GenC α → ℂ, W GenC.irc = 0 → (∀ a : α, W (GenC.raw a) = 0) →
      (∀ (L : TowerLevel) (x : GenC α), W (GenC.fwd L x) = W x + (pitch : ℂ) * Complex.I) →
      (∀ (L : TowerLevel) (x : GenC α), W (GenC.ret L x) = W x - (pitch : ℂ) * Complex.I) →
      ∀ g : GenC α, W g = winding g) ∧
    (∀ (c : ℝ) (q : GenF α) (g : GenC α),
      (spiral c q g).re = 1 / 2 + rad c q ∧ (spiral c q g).im = (degree g : ℝ) * pitch) ∧
    (∀ (c : ℝ) (g : GenC α), Realizes gccF gccCollapse (fun q => spiral c q g)) ∧
    (∀ (c : ℝ) (g : GenC α), Realizes granularF transmit (fun q => spiral c q g)) ∧
    (∀ (c : ℝ) (g : GenC α) (q : GenF α),
      spiral c (integrationF q) g = gccCollapse (transmit (spiral c q g))) ∧
    (∀ (c : ℝ) (q : GenF α) (L : TowerLevel) (g : GenC α),
      spiral c q (GenC.fwd L g) = spiral c q g + (pitch : ℂ) * Complex.I) ∧
    (∀ (c : ℝ) (q : GenF α) (a b : GenC α), ReturnRel a b → spiral c q a = spiral c q b) ∧
    (∀ (c : ℝ), c ≠ 0 → ∀ g : GenC α,
      ¬ RadiallyBlind (fun q : GenF α => spiral c q g)) ∧
    (∀ (c : ℝ) (q : GenF α) (L : TowerLevel) (g : GenC α),
      (spiral c q (GenC.fwd L g)).im ≠ (spiral c q g).im) ∧
    (∀ (c : ℝ) (q : GenF α) (g : GenC α), GeneratedTerm q →
      (spiral c q g).re = 1 / 2 ∧ NoExternalReferent (spiral c q g) ∧
        SelfRelates (spiral c q g)) :=
  ⟨fun hR q => no_realization_of_the_collapse_moves_the_isometric hR q,
   fun hR q => no_realization_of_the_section_moves_the_isometric hR q,
   fun W h0 hraw hf hr g => the_isometric_leg_is_unique W h0 hraw hf hr g,
   fun c q g => ⟨spiral_re c q g, spiral_im c q g⟩,
   spiral_intertwines_the_collapse,
   spiral_intertwines_the_section,
   spiral_intertwines_the_generator,
   forward_step_advances_the_spiral,
   fun c q a b h => closure_moves_the_spiral_not_at_all c q h,
   fun c hc g => spiral_is_not_radially_blind c hc g,
   spiral_is_not_isometrically_constant,
   fun c q g h => spiral_generated_content_has_no_external_referent c h g⟩

/-! ## Axiom footprint -/

#print axioms no_realization_of_the_collapse_moves_the_isometric
#print axioms no_realization_of_the_section_moves_the_isometric
#print axioms the_collapse_after_the_section_keeps_the_isometric
#print axioms the_collapse_and_the_section_keep_the_isometric
#print axioms winding_re
#print axioms winding_im
#print axioms winding_raw
#print axioms the_isometric_leg_is_unique
#print axioms winding_meets_the_conditions
#print axioms spiral_re
#print axioms spiral_im
#print axioms spiral_radialDisp
#print axioms collapseWitness_is_the_bedrock_fibre
#print axioms spiral_intertwines_the_collapse
#print axioms spiral_intertwines_the_section
#print axioms spiral_intertwines_the_generator
#print axioms the_spiral_is_determined
#print axioms forward_step_advances_the_spiral
#print axioms return_step_moves_the_spiral_back
#print axioms closure_moves_the_spiral_not_at_all
#print axioms every_deck_point_is_on_the_spiral
#print axioms the_two_registers_do_not_interfere
#print axioms spiral_is_not_radially_blind
#print axioms spiral_separates_radially
#print axioms spiral_is_not_isometrically_constant
#print axioms spiral_separates_isometrically
#print axioms spiral_separates_in_both_registers
#print axioms spiral_collapse_image_re
#print axioms spiral_collapse_image_has_no_external_referent
#print axioms spiral_collapse_image_selfRelates
#print axioms spiral_generated_content_has_no_external_referent
#print axioms spiral_generated_content_is_on_the_weld
#print axioms refutes_the_winding_carrying_radial_content
#print axioms refutes_the_spiral_being_collapseWitness
#print axioms refutes_the_collapse_moving_the_isometric
#print axioms refutes_the_closure_destroying_the_winding
#print axioms the_realization_is_the_spiral
#print axioms carryPoint_is_reconciled
#print axioms the_rung_scale_view
#print axioms one_advance_two_readings
#print axioms carryPoint_forward_step
#print axioms carryPoint_respects_closure
#print axioms carryPoint_eq_iff
#print axioms the_carry_realization

end RET.Convergence.TheRealizationIsTheSpiral
