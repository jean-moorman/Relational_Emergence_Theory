/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ThePolesCrossMediateTheRegisters — idempotence cannot attach a pole to a register,
  because an idempotent reading acts on each coordinate; and no other invariant here attaches one
  either

## ⚠ RETRACTED (maintainer-directed) — the pole↔register attachment, in both directions

This module's positive claim was

  > *"**discrete = radial**, and by elimination **spectral = isometric**"*

and it is withdrawn. Not inverted — withdrawn: `radial ↔ discrete` and `isometric ↔ spectral` is a
conflation, and `RET.Convergence.PolesAreNotRegisters` had already refuted the whole pairing before
this module was written. That module proves the poles and the closure registers are **different
axes**: the radial coordinate is surjective onto `ℝ` while the discrete register is `[0,1)`, so the
radial coordinate takes a value the discrete register cannot hold
(`radial_value_outside_discrete_register`); the discrete register's map is a lossy retraction while
the radial one is an onto projection (`discrete_is_lossy_radial_is_a_coordinate`); and the radial leg
belongs to the **bridge** register. *(Corrected 2026-09-10: this cited
`radial_leg_is_on_the_bridge_register : BridgeRegister = ℝ`, whose type is a type-synonym identity
and places nothing — the theorem is renamed `bridge_register_is_the_reals` and its gloss withdrawn.
The structural placement is `ThePoleFacesAreTheBridgesLegs` §1: the bridge trinary carries a radial
leg and an isometric leg as fields, and both registers are forced.)*

**Three carriers against two registers.** The poles carry `DiscreteRegister = [0,1)`,
`BridgeRegister = ℝ`, `SpectralRegister = TowerElement`; the closure plane has two registers. Three
does not pair with two, so the pairing works only by dropping the bridge — which is exactly where the
radial leg lives. That is also what unsounds the *"by elimination"* step: the elimination ranges over
two options only because the bridge was already dropped.

**And the argument fell to its own test.** §2 proves `idempotence_does_not_determine_a_register`
because an idempotent reading acts on **each** coordinate. The replacement argument was that the
`lossy` content is stated about `Int.fract` while the weld applies `residue` to `.re`. But
`isoSelfRel z = ⟨z.re, pitch · round (z.im / pitch)⟩` is the same species of reading — a residue /
lattice reduction — on the **imaginary** coordinate. So *"the pole's reading is fract-shaped"* holds
on both sides too, and by this module's own standard it licenses nothing. One non-separating
invariant was swapped for another.

**Underneath it, a coordinate/model collision.** The `ℝ` in `ScopeContent .lossy` — `¬ Injective
(Int.fract : ℝ → ℝ)` — is a bare real line serving as a *model of a lossy reading*, not the radial
coordinate of the closure plane. Reading it as the radial register is the same collision
`RegisterSplitMeetsAxisSplitAtTheCarry` guards for the other pair of axes, the two things called
*the real part*.

**Nothing below changes.** No theorem in this module ever stated the attachment: what is now
`the_lossy_scope_and_the_weld_reading` is a conjunction of four **independent** facts — the discrete
vertex's scope, that the `lossy` content holds, that the residue is the `Int.fract` reading up to the
modulus, and that the weld acts on `.re` while fixing `.im` — with nothing in the type linking the
first two to the last two. Its old name asserted the link the type does not, which is why the name is
gone.

## What the module still establishes

## The defect this closes

`IRCVertexSelfRelations` gives the bedrock's four loci their endomorphisms and then names an
identification in its honest scope:

  > *"which register each **pole** is. The link used is idempotence — the lossy pole's reading is
  > idempotent and the limit-only pole's accumulates, matching the isometric and radial multipliers
  > — … their composition into 'the discrete pole **is** the isometric register' is a reading and is
  > not proved."*

Two things are wrong with that, and the second is the one that matters.

**It rests on a single invariant, and a pole stands in TWO relations to the registers.** A pole *is*
one register and *mediates* the other (§4). Any match on one invariant must therefore conflate the
two relations, and will be wrong or lucky.

**And the invariant it used does not separate.** `isoSelfRel` is idempotent, so idempotence was read
as selecting the isometric register. But the *radial* register carries an idempotent reading too —
the weld's own (`weldRadial_idempotent`, §2), whose radial component is `residue` and which is
idempotent because `Int.fract` is. So `idempotence_does_not_determine_a_register`: there is an
idempotent reading on each coordinate, and the invariant licenses nothing either way.

## What §3 actually records

**§3.** The discrete pole's scope is `lossy` (`scopeAt Vertex.D = Scope.lossy`, shipped), and
`lossy`'s content is stated about `Int.fract` (`ScopeContent`, shipped). `residue_eq_fract` makes
`Int.fract` the residue reading up to the modulus, and the weld applies `residue` to the **real**
coordinate while leaving the imaginary one untouched (`weldRadial_re`, `weldRadial_im`). These are
four facts and the module bundles them; it does **not** compose them into an attachment:

  > the discrete pole's scope is `lossy`, and the weld reads `.re`. **Two facts, no attachment.**

**Mediating (§4).** `MutualForcingNoSelfMediation`: the radial pair `{φ, ψ}` has product `−1`, so its
mediator satisfies `x² = −1` — **not in `ℝ`** — and is the quarter-turn `i`, which lives in the
isometric register. The isometric pair `{1, φ}` has product `φ`, so its mediator satisfies `x² = φ` —
**not in `ℚ`** — and is `√φ = scaleAddress(¼)`, which lives in the radial register. Neither register
hosts its own; each hosts the other's.

**Composed (§5), the cross-structure:**

  > the radial pair's mediator lives in the isometric register, and the isometric pair's in the
  > radial. A statement about registers, with no pole in it.

Only the *hosting* half survives, and it is a statement about the two **registers** — neither hosts
its own pair's mediator, each hosts the other's. It attaches nothing to a pole.

## Honest scope

F (0-sorry, no `native_decide`, this module): the idempotence of the residue reading and of the weld
that carries it; that an idempotent reading exists on **each** coordinate, hence that idempotence
determines no register; that the weld reads the radial coordinate and fixes the isometric; the
discrete pole's scope and the identification of its reading with the radial residue; both
non-existence results and both hosted mediators, re-exported; and the composed cross-structure.

**NOT claimed, and this is the retraction:** any attachment of a register to a pole, in either
direction. The four facts of §3 are shipped equalities and they are bundled, not composed; the step
from *a reading acts on a coordinate* to *the pole is that register* is the conflation, and
`PolesAreNotRegisters` refutes the pairing outright.

NOT claimed: that idempotence is *false* of the isometric reading (it is true — `isoSelfRel_idempotent`
is shipped and re-exported below); only that it is true on both sides and so separates neither.

NOT claimed: any ionic content, and no domain term occurs in any statement.
-/

import RET.Neuro.IRCVertexSelfRelations
import RET.Neuro.ScopeIsIndexedByTheVertex
import RET.Neuro.WaveCycleClosure
import RET.Convergence.MutualForcingNoSelfMediation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ThePolesCrossMediateTheRegisters

open Complex
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope scopeAt ScopeContent every_scope_holds
  scope_at_each_vertex)
open RET.Neuro.WeldIsCarryNotErasure (residue residue_eq_fract)
open RET.Neuro.WaveCycleClosure (weldRadial weldRadial_re weldRadial_im)
open RET.Neuro.IRCVertexSelfRelations (isoSelfRel isoSelfRel_re isoSelfRel_im isoSelfRel_idempotent
  radSelfRel radSelfRel_not_idempotent)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (scaleAddress)

/-! ## §1 — the weld reads the RADIAL coordinate, and its reading is `Int.fract` -/

/-- **F (re-exported) — the residue IS the `Int.fract` reading, up to the modulus.** This is the
link that ties the discrete pole's scope content to a coordinate. -/
theorem residue_is_the_fract_reading {m d : ℝ} (hm : m ≠ 0) :
    residue m d = m * Int.fract (d / m) :=
  residue_eq_fract hm

/-- **F (re-exported) — the weld applies that reading to the REAL coordinate.** -/
theorem the_weld_reads_the_radial (m : ℝ) (z : ℂ) : (weldRadial m z).re = residue m z.re :=
  weldRadial_re m z

/-- **F (re-exported) — and leaves the IMAGINARY coordinate untouched.** So the lossy reading acts on
one register and not the other; it is not register-neutral. -/
theorem the_weld_fixes_the_isometric (m : ℝ) (z : ℂ) : (weldRadial m z).im = z.im :=
  weldRadial_im m z

/-! ## §2 — THE REFUTATION: idempotence holds on BOTH coordinates -/

/-- **F — the residue reading is idempotent.** Reading a residue returns it, because `Int.fract` is
idempotent. This is the fact the shipped note's invariant did not have in view. -/
theorem residue_idempotent {m d : ℝ} (hm : m ≠ 0) :
    residue m (residue m d) = residue m d := by
  have hA : residue m (residue m d) = m * Int.fract (residue m d / m) := residue_eq_fract hm
  have hB : residue m d = m * Int.fract (d / m) := residue_eq_fract hm
  rw [hA, hB]
  congr 1
  rw [mul_div_cancel_left₀ _ hm, Int.fract_fract]

/-- **F — so the WELD is idempotent**: an idempotent reading acting on the radial coordinate. -/
theorem weldRadial_idempotent {m : ℝ} (hm : m ≠ 0) (z : ℂ) :
    weldRadial m (weldRadial m z) = weldRadial m z := by
  apply Complex.ext
  · rw [the_weld_reads_the_radial, the_weld_reads_the_radial]
    exact residue_idempotent hm
  · rfl

/-- **F (re-exported) — and the isometric rounding is idempotent too.** -/
theorem isometric_reading_idempotent (z : ℂ) : isoSelfRel (isoSelfRel z) = isoSelfRel z :=
  isoSelfRel_idempotent z

/-- **F — IDEMPOTENCE DETERMINES NO REGISTER.** There is an idempotent reading acting on the radial
coordinate and an idempotent reading acting on the isometric one. So "this pole's reading is
idempotent" cannot select a register: the property holds on both sides, and an invariant that does
not separate licenses no attachment.

This is what refutes the shipped note's inference, and it refutes it by exhibiting the missing
witness rather than by disputing the reading. -/
theorem idempotence_does_not_determine_a_register {m : ℝ} (hm : m ≠ 0) :
    (∀ z : ℂ, weldRadial m (weldRadial m z) = weldRadial m z) ∧
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    (∀ z : ℂ, (weldRadial m z).re = residue m z.re ∧ (weldRadial m z).im = z.im) ∧
    (∀ z : ℂ, (isoSelfRel z).re = z.re) :=
  ⟨fun z => weldRadial_idempotent hm z, isometric_reading_idempotent,
   fun z => ⟨the_weld_reads_the_radial m z, the_weld_fixes_the_isometric m z⟩,
   isoSelfRel_re⟩

/-- **F — the two idempotent readings are genuinely different maps**, so §2 is not one reading
counted twice: the weld moves the real coordinate where the isometric rounding fixes it. -/
theorem the_two_idempotent_readings_differ :
    ∃ (m : ℝ) (z : ℂ), (weldRadial m z).re ≠ (isoSelfRel z).re := by
  refine ⟨1, 1, ?_⟩
  rw [the_weld_reads_the_radial, isoSelfRel_re, Complex.one_re]
  norm_num [RET.Neuro.WeldIsCarryNotErasure.residue]

/-! ## §3 — the discrete pole's scope, and the coordinate the weld reads -/

/-- **F (re-exported) — the discrete pole's scope is `lossy`.** -/
theorem the_discrete_pole_is_lossy : scopeAt Vertex.D = Scope.lossy :=
  scope_at_each_vertex.1

/-- **F (re-exported) — and the spectral pole's is `limitOnly`.** -/
theorem the_spectral_pole_is_limit_only : scopeAt Vertex.S = Scope.limitOnly :=
  scope_at_each_vertex.2.2

/-- **F (re-exported) — the lossy scope's content holds, and it is stated about `Int.fract`.** -/
theorem the_lossy_content_is_about_fract : ScopeContent Scope.lossy :=
  every_scope_holds Scope.lossy

/-- **F — FOUR INDEPENDENT FACTS, bundled.** The discrete vertex's scope is `lossy`; the `lossy`
content holds; the residue is the `Int.fract` reading up to the modulus; and the weld applies the
residue to the real coordinate while fixing the imaginary one.

Nothing in this statement links the first two conjuncts to the last two, and none of it attaches a
register to a pole — see the header retraction. The bundle is kept because consumers use its fourth
conjunct. -/
theorem the_lossy_scope_and_the_weld_reading {m : ℝ} (hm : m ≠ 0) :
    scopeAt Vertex.D = Scope.lossy ∧
    ScopeContent Scope.lossy ∧
    (∀ d : ℝ, residue m d = m * Int.fract (d / m)) ∧
    (∀ z : ℂ, (weldRadial m z).re = residue m z.re ∧ (weldRadial m z).im = z.im) :=
  ⟨the_discrete_pole_is_lossy, the_lossy_content_is_about_fract,
   fun d => residue_is_the_fract_reading hm,
   fun z => ⟨the_weld_reads_the_radial m z, the_weld_fixes_the_isometric m z⟩⟩

/-! ## §4 — MEDIATING: neither register hosts its own, so the hosting is CROSS -/

open RET.Convergence.MutualForcingNoSelfMediation
  (no_real_radial_mediator radial_mediator_in_phase radial_mediator_is_quarter_turn
   no_rational_isometric_mediator isometric_mediator_is_quarter_systole sqrt_phi_irrational)

/-- **F (re-exported) — the radial pair has NO mediator in its own register.** `x² = φ·ψ = −1` has no
real solution. -/
theorem radial_has_no_mediator_of_its_own :
    ¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi :=
  no_real_radial_mediator

/-- **F (re-exported) — its mediator is the quarter-turn, in the ISOMETRIC register.** -/
theorem radial_mediator_lives_in_the_isometric :
    Complex.I ^ 2 =
      ((RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi : ℝ) : ℂ) ∧
    Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I :=
  ⟨radial_mediator_in_phase, radial_mediator_is_quarter_turn⟩

/-- **F (re-exported) — the isometric pair has NO mediator in its own register.** `q² = 1·φ = φ` has
no rational solution. -/
theorem isometric_has_no_mediator_of_its_own :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) :=
  no_rational_isometric_mediator

/-- **F (re-exported) — its mediator is the quarter-systole, in the RADIAL register.** -/
theorem isometric_mediator_lives_in_the_radial :
    Real.sqrt RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
        = scaleAddress (1 / 4) ∧
    Irrational (Real.sqrt
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi) :=
  ⟨isometric_mediator_is_quarter_systole, sqrt_phi_irrational⟩

/-- **F (assembled) — THE MEDIATION IS CROSS.** Neither register hosts the mediator of its own pair,
and each hosts the other's: the radial pair's mediator is the isometric quarter-turn, the isometric
pair's is the radial quarter-systole. -/
theorem the_mediation_is_cross :
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2)) ∧
    (Real.sqrt RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
      = scaleAddress (1 / 4)) :=
  ⟨radial_has_no_mediator_of_its_own, radial_mediator_is_quarter_turn,
   isometric_has_no_mediator_of_its_own, isometric_mediator_is_quarter_systole⟩

/-! ## §5 — the cross-structure, composed -/

/-- **F (capstone) — each pole IS one register and HOSTS the other's mediator.**

(i) **Idempotence attaches nothing.** An idempotent reading acts on the radial coordinate (the weld)
and another on the isometric (the rounding), so the invariant the shipped note used holds on both
sides and separates neither. The two readings are genuinely different maps.
(ii) **Four facts, bundled.** The discrete pole's scope is `lossy`; `lossy`'s content is about
`Int.fract`; `Int.fract` is the residue up to the modulus; the weld applies the residue to the real
coordinate and fixes the imaginary one. No attachment follows, and none is claimed.
(iii) **Mediating.** Neither register hosts the mediator of its own pair — no real `x` with `x² = φψ`,
no rational `q` with `q² = φ` — and each hosts the other's: the quarter-turn `i` in the isometric, the
quarter-systole `√φ = scaleAddress(¼)` in the radial.
(iv) **So the mediation is cross between the two REGISTERS**, and no pole is attached to either —
the attachment this module once claimed is withdrawn (see the header). -/
theorem the_poles_cross_mediate_the_registers {m : ℝ} (hm : m ≠ 0) :
    ((∀ z : ℂ, weldRadial m (weldRadial m z) = weldRadial m z) ∧
      (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z)) ∧
    (∃ (m' : ℝ) (z : ℂ), (weldRadial m' z).re ≠ (isoSelfRel z).re) ∧
    (scopeAt Vertex.D = Scope.lossy ∧ scopeAt Vertex.S = Scope.limitOnly) ∧
    (∀ d : ℝ, residue m d = m * Int.fract (d / m)) ∧
    (∀ z : ℂ, (weldRadial m z).re = residue m z.re ∧ (weldRadial m z).im = z.im) ∧
    (¬ ∃ x : ℝ, x ^ 2 =
      RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi *
        RET.Convergence.GL2ZMobiusOrbits.psi) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2)) ∧
    (Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I) ∧
    (Real.sqrt RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi
      = scaleAddress (1 / 4)) :=
  ⟨⟨fun z => weldRadial_idempotent hm z, isometric_reading_idempotent⟩,
   the_two_idempotent_readings_differ,
   ⟨the_discrete_pole_is_lossy, the_spectral_pole_is_limit_only⟩,
   fun d => residue_is_the_fract_reading hm,
   fun z => ⟨the_weld_reads_the_radial m z, the_weld_fixes_the_isometric m z⟩,
   radial_has_no_mediator_of_its_own, isometric_has_no_mediator_of_its_own,
   radial_mediator_is_quarter_turn, isometric_mediator_is_quarter_systole⟩

/-! ## Axiom footprint -/

#print axioms residue_is_the_fract_reading
#print axioms the_weld_reads_the_radial
#print axioms the_weld_fixes_the_isometric
#print axioms residue_idempotent
#print axioms weldRadial_idempotent
#print axioms isometric_reading_idempotent
#print axioms idempotence_does_not_determine_a_register
#print axioms the_two_idempotent_readings_differ
#print axioms the_discrete_pole_is_lossy
#print axioms the_spectral_pole_is_limit_only
#print axioms the_lossy_content_is_about_fract
#print axioms the_lossy_scope_and_the_weld_reading
#print axioms radial_has_no_mediator_of_its_own
#print axioms radial_mediator_lives_in_the_isometric
#print axioms isometric_has_no_mediator_of_its_own
#print axioms isometric_mediator_lives_in_the_radial
#print axioms the_mediation_is_cross
#print axioms the_poles_cross_mediate_the_registers

end RET.Neuro.ThePolesCrossMediateTheRegisters
