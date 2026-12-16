/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.IRCVertexSelfRelations — four actions on `ℂ`, `isoSelfRel`, `radSelfRel`, `bridgeSelfRel`
  and `ambientFace`: the first two are separated by idempotence; their composite `bridgeSelfRel` is fixed
  exactly where both are; and `ambientFace` lands in and fixes that locus

## What this module supplies

`Convergence/IntrinsicRecursiveCoupling` proves that the IRC's ambient carrier, Nothing's arrow, has the identity as
its only endomorphism, so every endomorphism of that carrier assigned to an IRC is the identity
(`IntrinsicRecursiveCoupling.every_endomorphism_assigned_to_an_irc_is_the_ambients`). The loci themselves are distinct:
`viewsOf` gives `∅, {D}, {B}, {S}`, and `CanonicalCouplingOrder.irc_loci_are_differentiated` uses that
difference to force the collapse at position II. This module supplies four actions on `ℂ`, each from
shipped structure, with proper fixed-point sets; they are not endomorphisms of the IRC's carrier.

## The two actions, one per coordinate, and idempotence separates them

The closure acts on the two coordinates differently — it **scales** the radial and **preserves** the
isometric — and `RegenerationIsRadial` turns that into a dichotomy: an idempotent action's
multiplier is `0` or `1`, so the register whose multiplier exceeds `1` provably cannot be idempotent
and the register that preserves provably is.

That is the poles' own signature, in `ScopeIsIndexedByTheVertex`'s vocabulary. The lossy pole's
content is *"the reading is idempotent, so repeating it is not more data"* — iterating it never
separates a fibre (`lossy_is_not_determined_even_by_the_whole`). The limit-only pole's is that no
bounded stage determines the content while the whole family does — it accumulates. So:

  > **idempotent, all-or-none, no accumulation** — the isometric action, `isoSelfRel`, whose fixed
  > locus is the deck lattice (`isoSelfRel_fixed_iff`, `isoSelfRel_idempotent`);
  > **non-idempotent, graded, accumulating** — the radial action, the shipped
  > `internalSelfRel φ²`, whose fixed locus is the weld line and which provably cannot be idempotent
  > since `φ² ∉ {0,1}`.

Nothing here chooses a multiplier: `φ²` is the shipped trace-scaling factor and `pitch` the shipped
deck generator.

## The bridge is the weld, and it is neither pole

The two actions touch disjoint coordinates — one only the real part, one only the imaginary — so
they **commute** (`the_poles_commute`) and their composite is fixed exactly where both are
(`bridgeSelfRel_fixed_iff`). That composite is the bridge's endomorphism, and its fixed locus is the
intersection: on the line **and** on the lattice.

`the_bridge_is_neither_pole` shows the containment is strict in both directions — there are points
fixed by each pole and not by the bridge — so the bridge is a first-class third locus rather than a
relabelling of either. It is not a third *register*: `no_second_binary` bars that, and nothing here
introduces one. It is the fixed point of the two registers' joint action, which is what a mediator
is (`MutualForcingNoSelfMediation.pairExchange_fixed_iff`), and it is where an event that is
all-or-none *and* accumulating can live, since those are the two poles' separate signatures and the
bridge is where both hold at once.

## The ambient is prior and posterior to all three

`ambientFace` collapses the radial coordinate onto the weld and rounds the winding onto the lattice
— the shipped `gccCollapse` followed by the isometric action. Then:

  > **posterior** — everything lands in the bridge's fixed locus
  > (`ambient_lands_in_the_bridge_locus`): whatever is done, the return arrives there;
  > **prior** — it is the identity on that locus (`ambient_fixes_the_bridge_locus`): it supplies the
  > locus the three act relative to rather than moving it.

Both at once, which is Part IX's ambient — the prior *and* the posterior of self-relation — and not
a choice between them. `ambientFace_idempotent` records that the two readings are one map.

## What is proved

F (0-sorry, no `native_decide`, this module): the two register actions and their fixed loci; the
idempotence of one and the provable non-idempotence of the other; that they commute; the bridge's
endomorphism, its fixed locus as the intersection, and the strictness of that containment in both
directions; the ambient's face, its idempotence, and that it lands in and fixes the bridge's locus.

## ⚠ RETRACTED 2026-09-04 — the register attachment, and it was backwards

This block previously read:

  > *"IDENTIFIED (named): which register each **pole** is. The link used is idempotence — the lossy
  > pole's reading is idempotent and the limit-only pole's accumulates, matching the isometric and
  > radial multipliers — and both halves are shipped theorems, but their composition into 'the
  > discrete pole **is** the isometric register' is a reading and is not proved."*

**The pairing is inverted, and the invariant it rested on separates nothing.**
`ThePolesCrossMediateTheRegisters` derives the attachment and refutes the inference:

* **the invariant does not separate.** Idempotence was read as selecting the isometric register
  because `isoSelfRel_idempotent`. But the *radial* register carries an idempotent reading too —
  the weld's own, whose radial component is `residue` and which is idempotent because `Int.fract`
  is (`residue_idempotent`, `weldRadial_idempotent`). With an idempotent reading on **each**
  coordinate, "this pole's reading is idempotent" licenses no attachment either way.
* **and the inverse attachment does not hold either.** The chain offered for it — `lossy`'s content
  is about `Int.fract`, and the weld applies the residue to the **real** coordinate — fails the same
  test: `isoSelfRel` rounds `.im` onto the pitch lattice, which is a residue reading on the *other*
  coordinate. Being fract-shaped separates no register, exactly as idempotence did not. The bundle of
  facts that argument used is now `the_lossy_scope_and_the_weld_reading`, named for what it states.
* **and a pole has TWO relations to the registers, which is why one invariant could not get both.**
  Each pole *is* one register and *hosts the other's mediator*: neither register hosts the mediator
  of its own pair (`no_real_radial_mediator`, `no_rational_isometric_mediator`), and each hosts the
  other's — the quarter-turn `i` in the isometric, the quarter-systole `√φ = scaleAddress(¼)` in the
  radial. The withdrawn note's invariant was detecting the *mediating* half and reporting it as the
  *being* half.

**And the replacement is withdrawn too (maintainer-directed).** `radial ↔ discrete` and
`isometric ↔ spectral` is a conflation in *either* direction, and `Convergence.PolesAreNotRegisters`
refutes the pairing outright: the poles and the closure registers are different axes, the poles carry
three registers against the closure plane's two, and the radial leg belongs to the **bridge**. So no
pole is attached to a register here — neither the original pairing nor its inverse. What survives is
the *hosting* statement, and it is about the two registers alone: neither hosts the mediator of its
own pair, and each hosts the other's.

**Nothing below changes.** Every theorem in this module is stated on the actions themselves —
`isoSelfRel`, `radSelfRel`, `bridgeSelfRel`, `ambientFace` — and none consumed the attachment, so the
retraction removes a docstring claim and no content. `IdempotenceSeparatesAmbientFromBridge`, which
uses idempotence to separate the four *endomorphisms*, is untouched and was already explicit that it
"does not use — or repair — the attachment of a register to a pole"; its column is a separation
*within* a fixed register assignment, which is a different question and remains correct.

NOT claimed: any ionic content. No domain term occurs in any statement, and nothing here attaches a
species to a locus.
-/

import RET.Convergence.InternalSelfRelationClosure
import RET.Convergence.TheIdentificationIsTheCollapse
import RET.Neuro.RegenerationIsRadial
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.IRCVertexSelfRelations

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_re)
open RET.Convergence.InternalSelfRelationClosure
  (internalSelfRel internalSelfRel_re internalSelfRel_im internalSelfRel_fixed_iff_onLine)
open RET.Convergence.TheIdentificationIsTheCollapse (phiSq_is_not_idempotent)

theorem pitch_ne_zero : pitch ≠ 0 := ne_of_gt pitch_pos

/-! ## §1 — the two coordinate actions -/

/-- The **isometric action**: round the winding onto the deck lattice. Its generator is the shipped
`pitch`, and the lattice `pitch·ℤ` is the one `weld_forces_integer_deck` uses. It touches the
imaginary coordinate and nothing else. -/
noncomputable def isoSelfRel (z : ℂ) : ℂ := ⟨z.re, pitch * (round (z.im / pitch) : ℝ)⟩

@[simp] theorem isoSelfRel_re (z : ℂ) : (isoSelfRel z).re = z.re := rfl
@[simp] theorem isoSelfRel_im (z : ℂ) :
    (isoSelfRel z).im = pitch * (round (z.im / pitch) : ℝ) := rfl

/-- The **radial action**: the shipped descended trace-scaling at the forced factor `φ²`. It
touches the real coordinate and nothing else. -/
noncomputable def radSelfRel (z : ℂ) : ℂ := internalSelfRel (phi ^ 2) z

@[simp] theorem radSelfRel_re (z : ℂ) : (radSelfRel z).re = 1 / 2 + phi ^ 2 * (z.re - 1 / 2) := rfl
@[simp] theorem radSelfRel_im (z : ℂ) : (radSelfRel z).im = z.im := rfl

/-! ## §2 — their fixed loci -/

/-- **F — the isometric action is fixed exactly on the deck lattice.** All-or-none: the admissible
values are the integer multiples of the pitch and nothing lies between two of them. -/
theorem isoSelfRel_fixed_iff (z : ℂ) :
    isoSelfRel z = z ↔ ∃ n : ℤ, z.im = (n : ℝ) * pitch := by
  constructor
  · intro h
    refine ⟨round (z.im / pitch), ?_⟩
    have him : (isoSelfRel z).im = z.im := by rw [h]
    rw [isoSelfRel_im] at him
    linarith [him]
  · rintro ⟨n, hn⟩
    apply Complex.ext
    · rfl
    · rw [isoSelfRel_im, hn]
      have hdiv : (n : ℝ) * pitch / pitch = (n : ℝ) := by
        field_simp [pitch_ne_zero]
      rw [hdiv, round_intCast]
      ring

/-- **F — the radial action is fixed exactly on the weld line.** Graded: its failures come
arbitrarily small. (The shipped `internalSelfRel_fixed_iff_onLine` at the forced factor.) -/
theorem radSelfRel_fixed_iff (z : ℂ) : radSelfRel z = z ↔ z.re = 1 / 2 := by
  constructor
  · intro h
    exact (internalSelfRel_fixed_iff_onLine (phi ^ 2) phiSq_is_not_idempotent.2 z).mp h.symm
  · intro h
    exact ((internalSelfRel_fixed_iff_onLine (phi ^ 2) phiSq_is_not_idempotent.2 z).mpr h).symm

/-! ## §3 — idempotence separates the two poles -/

/-- **F — the isometric action is idempotent.** Rounding a lattice point returns it, so repeating
the reading is not more data — the lossy pole's own signature, on this action. -/
theorem isoSelfRel_idempotent (z : ℂ) : isoSelfRel (isoSelfRel z) = isoSelfRel z := by
  refine (isoSelfRel_fixed_iff (isoSelfRel z)).mpr ⟨round (z.im / pitch), ?_⟩
  rw [isoSelfRel_im]
  ring

/-- **F — and the radial action provably is not.** Its multiplier `φ²` is neither `0` nor `1`,
and an idempotent face's is one of those — so it accumulates, which is the limit-only pole's
signature. -/
theorem radSelfRel_not_idempotent : ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) :=
  RET.Convergence.TheIdentificationIsTheCollapse.internal_face_is_not_idempotent

/-- **F — so the two poles differ in kind, not in label.** One repeats without gain and the other
cannot fail to build on itself. -/
theorem the_poles_differ :
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) :=
  ⟨isoSelfRel_idempotent, radSelfRel_not_idempotent⟩

/-! ## §4 — the bridge: the weld of the two -/

/-- **The bridge's endomorphism**: the two poles' actions composed. They touch disjoint
coordinates, so the composite is their joint action rather than a third one. -/
noncomputable def bridgeSelfRel (z : ℂ) : ℂ := radSelfRel (isoSelfRel z)

/-- **F — the two poles commute.** One moves only the real coordinate and the other only the
imaginary, so the order of composition is not a datum. -/
theorem the_poles_commute (z : ℂ) : radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z) := by
  apply Complex.ext <;> simp [radSelfRel_re, isoSelfRel_im]

/-- **F — THE BRIDGE IS THE WELD.** Its fixed locus is exactly the intersection of the two poles':
on the line **and** on the lattice. So the bridge's self-relation holds precisely where both
registers are clear, which is `closure_needs_both_registers` read on these actions. -/
theorem bridgeSelfRel_fixed_iff (z : ℂ) :
    bridgeSelfRel z = z ↔ (z.re = 1 / 2 ∧ ∃ n : ℤ, z.im = (n : ℝ) * pitch) := by
  constructor
  · intro h
    have hre : (bridgeSelfRel z).re = z.re := by rw [h]
    have him : (bridgeSelfRel z).im = z.im := by rw [h]
    have hre' : 1 / 2 + phi ^ 2 * (z.re - 1 / 2) = z.re := by
      simpa [bridgeSelfRel, radSelfRel_re, isoSelfRel_re] using hre
    have him' : pitch * (round (z.im / pitch) : ℝ) = z.im := by
      simpa [bridgeSelfRel, radSelfRel_im, isoSelfRel_im] using him
    refine ⟨?_, ⟨round (z.im / pitch), by linarith [him']⟩⟩
    have hz : (phi ^ 2 - 1) * (z.re - 1 / 2) = 0 := by linarith [hre']
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact absurd (by linarith : phi ^ 2 = 1) phiSq_is_not_idempotent.2
    · linarith
  · rintro ⟨hre, hlat⟩
    have hiso : isoSelfRel z = z := (isoSelfRel_fixed_iff z).mpr hlat
    show radSelfRel (isoSelfRel z) = z
    rw [hiso]
    exact (radSelfRel_fixed_iff z).mpr hre

/-- **F — equivalently: the bridge is fixed exactly where both poles are.** -/
theorem bridge_is_both_poles (z : ℂ) :
    bridgeSelfRel z = z ↔ (radSelfRel z = z ∧ isoSelfRel z = z) := by
  rw [bridgeSelfRel_fixed_iff, radSelfRel_fixed_iff, isoSelfRel_fixed_iff]

/-! ## §5 — the bridge is neither pole -/

theorem pitch_lattice_zero : ∃ n : ℤ, (0 : ℝ) = (n : ℝ) * pitch := ⟨0, by simp⟩

/-- **F — a point fixed by the radial pole and not by the bridge.** On the line, off the lattice:
the bridge is strictly finer than the radial pole. -/
theorem bridge_strictly_finer_than_radial :
    ∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z := by
  refine ⟨⟨1 / 2, pitch / 2⟩, (radSelfRel_fixed_iff _).mpr rfl, ?_⟩
  intro h
  obtain ⟨-, n, hn⟩ := (bridgeSelfRel_fixed_iff _).mp h
  have hn' : pitch / 2 = (n : ℝ) * pitch := hn
  have h2 : (2 * n - 1 : ℝ) * pitch = 0 := by linarith [hn']
  have hne : (2 * n - 1 : ℝ) = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h pitch_ne_zero
  have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast hne
  omega

/-- **F — and a point fixed by the isometric pole and not by the bridge.** On the lattice, off the
line. So the containment is strict in both directions and the bridge is a genuine third locus. -/
theorem bridge_strictly_finer_than_isometric :
    ∃ z : ℂ, isoSelfRel z = z ∧ bridgeSelfRel z ≠ z := by
  refine ⟨⟨0, 0⟩, (isoSelfRel_fixed_iff _).mpr pitch_lattice_zero, ?_⟩
  intro h
  obtain ⟨hre, -⟩ := (bridgeSelfRel_fixed_iff _).mp h
  norm_num at hre

/-- **F (assembled) — the bridge is neither pole.** Each pole fixes something the bridge does not,
so the three loci are three and the bridge is not a relabelling of either. -/
theorem the_bridge_is_neither_pole :
    (∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z) ∧
    (∃ z : ℂ, isoSelfRel z = z ∧ bridgeSelfRel z ≠ z) :=
  ⟨bridge_strictly_finer_than_radial, bridge_strictly_finer_than_isometric⟩

/-! ## §6 — the ambient: prior and posterior to all three -/

/-- **The ambient's face**: the shipped collapse onto the weld, followed by the isometric action.
It carries no locus of its own — it is the collapse the three act relative to. -/
noncomputable def ambientFace (z : ℂ) : ℂ := isoSelfRel (gccCollapse z)

@[simp] theorem ambientFace_re (z : ℂ) : (ambientFace z).re = 1 / 2 := by
  show (gccCollapse z).re = 1 / 2
  exact gccCollapse_re z

@[simp] theorem ambientFace_im (z : ℂ) :
    (ambientFace z).im = pitch * (round (z.im / pitch) : ℝ) := rfl

/-- **F — POSTERIOR: everything lands in the bridge's locus.** Whatever is done, the ambient's face
returns it to the weld — on the line and on the lattice at once. -/
theorem ambient_lands_in_the_bridge_locus (z : ℂ) :
    bridgeSelfRel (ambientFace z) = ambientFace z := by
  refine (bridgeSelfRel_fixed_iff _).mpr ⟨ambientFace_re z, ?_⟩
  exact ⟨round (z.im / pitch), by rw [ambientFace_im]; ring⟩

/-- **F — PRIOR: it is the identity on that locus.** The ambient does not move the locus the three
act relative to; it supplies it. -/
theorem ambient_fixes_the_bridge_locus (z : ℂ) (h : bridgeSelfRel z = z) : ambientFace z = z := by
  obtain ⟨hre, hlat⟩ := (bridgeSelfRel_fixed_iff z).mp h
  apply Complex.ext
  · rw [ambientFace_re, hre]
  · rw [ambientFace_im]
    have := (isoSelfRel_fixed_iff z).mpr hlat
    have him : (isoSelfRel z).im = z.im := by rw [this]
    rw [isoSelfRel_im] at him
    exact him

/-- **F — and the two readings are one map.** The ambient's face is idempotent, so being the place
everything returns to and being the place nothing moves from are not two faces to choose between. -/
theorem ambientFace_idempotent (z : ℂ) : ambientFace (ambientFace z) = ambientFace z :=
  ambient_fixes_the_bridge_locus _ (ambient_lands_in_the_bridge_locus z)

/-- **F (assembled) — prior AND posterior, at once.** Everything lands in the bridge's locus and
nothing on it is moved. Neither statement is the other's alternative: the ambient is the collapse
the trinary acts relative to, and it is where the trinary returns. -/
theorem the_ambient_is_prior_and_posterior :
    (∀ z : ℂ, bridgeSelfRel (ambientFace z) = ambientFace z) ∧
    (∀ z : ℂ, bridgeSelfRel z = z → ambientFace z = z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) :=
  ⟨ambient_lands_in_the_bridge_locus, ambient_fixes_the_bridge_locus, ambientFace_idempotent⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the four actions on `ℂ`.**

(i) The two poles are the two registers' actions: the isometric one rounds onto the deck lattice
and is fixed exactly there; the radial one scales by the forced `φ²` and is fixed exactly on the
weld line.
(ii) Idempotence separates them, and not by choice — the isometric action repeats without gain,
while the radial action's multiplier is neither `0` nor `1` and so it provably cannot be idempotent.
(iii) The two touch disjoint coordinates, hence commute; their composite is the bridge, whose fixed
locus is exactly the intersection — on the line **and** on the lattice.
(iv) The bridge is neither pole: each pole fixes a point the bridge does not, so the containment is
strict in both directions and the third locus is genuine. No third register is introduced.
(v) The ambient's face lands everything in the bridge's locus and fixes that locus pointwise — it is
posterior and prior at once, and idempotent, so the two are one map and not alternatives. -/
theorem irc_vertex_self_relations :
    (∀ z : ℂ, isoSelfRel z = z ↔ ∃ n : ℤ, z.im = (n : ℝ) * pitch) ∧
    (∀ z : ℂ, radSelfRel z = z ↔ z.re = 1 / 2) ∧
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    (¬ ∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) ∧
    (∀ z : ℂ, radSelfRel (isoSelfRel z) = isoSelfRel (radSelfRel z)) ∧
    (∀ z : ℂ, bridgeSelfRel z = z ↔ (radSelfRel z = z ∧ isoSelfRel z = z)) ∧
    ((∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z) ∧
      (∃ z : ℂ, isoSelfRel z = z ∧ bridgeSelfRel z ≠ z)) ∧
    (∀ z : ℂ, bridgeSelfRel (ambientFace z) = ambientFace z) ∧
    (∀ z : ℂ, bridgeSelfRel z = z → ambientFace z = z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) :=
  ⟨isoSelfRel_fixed_iff, radSelfRel_fixed_iff, isoSelfRel_idempotent, radSelfRel_not_idempotent,
   the_poles_commute, bridge_is_both_poles, the_bridge_is_neither_pole,
   ambient_lands_in_the_bridge_locus, ambient_fixes_the_bridge_locus, ambientFace_idempotent⟩

/-! ## Axiom footprint -/

#print axioms isoSelfRel_fixed_iff
#print axioms radSelfRel_fixed_iff
#print axioms isoSelfRel_idempotent
#print axioms radSelfRel_not_idempotent
#print axioms the_poles_differ
#print axioms the_poles_commute
#print axioms bridgeSelfRel_fixed_iff
#print axioms bridge_is_both_poles
#print axioms bridge_strictly_finer_than_radial
#print axioms bridge_strictly_finer_than_isometric
#print axioms the_bridge_is_neither_pole
#print axioms ambient_lands_in_the_bridge_locus
#print axioms ambient_fixes_the_bridge_locus
#print axioms ambientFace_idempotent
#print axioms the_ambient_is_prior_and_posterior
#print axioms irc_vertex_self_relations

end RET.Neuro.IRCVertexSelfRelations
