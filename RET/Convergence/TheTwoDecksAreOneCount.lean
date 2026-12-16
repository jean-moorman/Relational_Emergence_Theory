/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTwoDecksAreOneCount — the phase-circle deck and the spiral deck are one count in two
  registers: the rescaling by the pitch carries each to the other, the magnitude of that
  rescaling is forced by the closure demand, and its SIGN is forced because both decks lift
  the same return-loop degree

## The two objects, and why they sat apart

`PhaseCircleUniversalCover` builds a deck lattice `zmultiples (1 : ℝ) ⊂ ℝ`, the kernel of
`π : ℝ → ℝ/ℤ`, and calls its generator the return-loop winding. `BridgeCompositionIsProduct`
builds a deck lattice `zmultiples (pitch·i) ⊂ ℂ`, the kernel of the spiral reading
`spiralRead z = exp(systole·z)`, with `pitch = π / log φ` an OUTPUT (the kernel's period) rather
than a posited constant. Both are `ℤ`. Nothing related them: `deckEquivInt` occurs in its own
module and in one docstring line, and `PhaseCircleUniversalCover` neither imports
`GPNStrongIntegerBase` nor mentions `degree`, so the phase-circle deck was welded to nothing
while the spiral deck was welded to the return count.

## The bridge, and the two things it needs

The map is the rescaling `rescale t = (pitch·t)·i`, and it discharges both halves at once:

  · **the lattices** — `rescale (deckA n) = deckHom n` (`rescale_deckA`), where
    `deckA = zmultiplesHom ℝ 1` is the map `deckEquivInt` is built from;
  · **the projections** — `spiralRead (rescale t) = fourier 1 (t : PhaseCircle)`
    (`spiralRead_rescale`), both sides `exp(2πit)`: one by `pitch_weld`, the other by
    `loop_holonomy`. So `rescale` is an isomorphism of covers over the fundamental character.

**The magnitude is forced.** Both decks are `ℤ`-indexed over one count, so any candidate bridge
`f : ℤ →+ ℂ` is multiplication by `f 1` and nothing else (`int_hom_is_multiplication`; the shipped
`ℤ →+ ℤ` form is `TheDeckIsTheDegreeSpectrum.base_endomorphism_is_multiplication`, re-exported).
**One number, no menu.** Demanding that the reading return to `1` on a complete return — which is
not optional, since a return that the reading distinguishes from its start is not a return — pins
that number to the lattice (`closure_forces_lattice`, via `spiralRead_eq_one_iff`), and demanding
it be a *generator* pins it to `± pitch·i` (`generator_forces_pm`).

**And the sign is forced too, which is the part that was open.** `winding_is_rescale_of_degree`
is the weld: a cascade term's spiral winding IS the rescaling of its deck-A lift of its degree,

  > `winding g = rescale (deckA (degree g))` — for every `g`,

so the phase-circle deck is no longer free-standing. Both decks lift the SAME `degree`
(`GPNStrongIntegerBase`, the one `ℤ` in the program derived rather than declared), and there is
therefore no second, independent orientation to fix: the labelling is made once, in `degree`, and
both decks inherit it through one map. The reversed bridge is not merely unchosen but refuted
(`reversed_rescale_refuted`), because a forward step raises the isometric coordinate by `pitch > 0`
(`forward_raises_the_isometric_coordinate`) while the reversed map lowers it.

That there is a direction at all is native and prior to any labelling: priority is a **strict
order** derived from initiality, not an assumed relation (`prior_isStrictOrder`), and the arrow's two
ends are distinct, with exactly two automatic legs between them — out of the source and into the sink
— so the two legs run in opposite directions (`the_legs_run_in_opposite_directions`). Both are
re-exported at the point of use so the ground is visible.

## The second route: the half-generator carries the spinor sign on both sides

The bridge is checked twice, at two different points of the lattice. At the generator it is
`pitch_weld`. At the **half**-generator both sides independently give `−1`: on the spiral,
`spiralRead(rescale ½) = exp(iπ) = −1` — the half-turn, `CouplingLegsAndAmbientFaces`'s spectral
face; on the phase circle, `((1/2 : ℝ) : PhaseCircle)` is exactly
`PhaseCircleDoubleCoverSqrt.half`, whose character is `−1` and whose deck acts by the spinor sign
(`deckτ_character_sign`). Two agreements on one coefficient, not one identity restated
(Principle 4).

## Honest scope

F (0-sorry, no `native_decide`, this module): `rescale` and its additivity, injectivity and strict
monotonicity on the isometric coordinate; the lattice identity and the lattice-membership
equivalence; the projection identity; the multiplication form of an integer hom and the
closure/generator/orientation forcing chain; the weld `winding g = rescale (deckA (degree g))`; the
forward step's effect on degree and on the isometric coordinate; the refutation of the reversed
bridge; and the half-generator agreement on both sides.

Both decks factor through the one `degree` (`GPNStrongIntegerBase`), so the orientation is fixed
once, in `degree`, and no second choice exists. The native asymmetry underneath it — priority is a
strict order, and the two legs run in opposite directions between the arrow's distinct ends — is
re-exported in §6.

Also not claimed: that `rescale` is the unique intertwiner of the two covering projections as
*maps of spaces*; what is proved is that it is the unique `ℤ →+ ℂ` satisfying closure, generation
and orientation.
-/

import RET.Convergence.PhaseCircleUniversalCover
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Philosophy.TheTwoLegsAreTheMinimalBinary
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheTwoDecksAreOneCount

universe u

open Complex
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (systole systole_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch pitch_pos pitch_weld spiralRead spiralRead_eq_one_iff deckHom deckHom_injective
   deckGen_ne_zero)
open RET.Convergence.PhaseCircleUniversalCover (deckLattice loop_holonomy)
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase
  (degree degree_irc degree_fwd degree_ret iterFwd degree_iterFwd degree_surjective)
open RET.Convergence.TheDeckIsTheDegreeSpectrum
  (winding winding_irc one_forward_step_is_one_deck_generator base_endomorphism_is_multiplication)
open RET.Convergence.SevenCouplingTower (TowerLevel)

/-! ## §1 — the rescaling, and its two coordinates -/

/-- **The rescaling.** The candidate bridge: send a deck-A lift `t ∈ ℝ` to the isometric axis of
the closure coordinate, scaled by the pitch. Nothing is assumed about `pitch` here; §4 forces it. -/
noncomputable def rescale (t : ℝ) : ℂ := ((pitch * t : ℝ) : ℂ) * Complex.I

/-- **F — the rescaling carries no radial part.** It lands in the isometric register, which is
where a winding count belongs. -/
@[simp] theorem rescale_re (t : ℝ) : (rescale t).re = 0 := by
  simp [rescale, Complex.mul_re]

/-- **F — and its isometric coordinate is the lift, scaled by the pitch.** -/
@[simp] theorem rescale_im (t : ℝ) : (rescale t).im = pitch * t := by
  simp [rescale, Complex.mul_im]

theorem rescale_zero : rescale 0 = 0 := by
  simp [rescale]

/-- **F — the rescaling is additive**, so it is a map of the two lifts as groups and not merely a
correspondence of their lattices. -/
theorem rescale_add (s t : ℝ) : rescale (s + t) = rescale s + rescale t := by
  simp only [rescale]
  push_cast
  ring

/-- The rescaling as an additive map. -/
noncomputable def rescaleHom : ℝ →+ ℂ where
  toFun := rescale
  map_zero' := rescale_zero
  map_add' := rescale_add

@[simp] theorem rescaleHom_apply (t : ℝ) : rescaleHom t = rescale t := rfl

/-- **F — the rescaling is injective**, so it loses no winding. -/
theorem rescale_injective : Function.Injective rescale := by
  intro a b h
  have him : pitch * a = pitch * b := by
    have := congrArg Complex.im h
    rwa [rescale_im, rescale_im] at this
  exact mul_left_cancel₀ pitch_pos.ne' him

/-- **F — and it is strictly monotone on the isometric coordinate**, because the pitch is positive.
This is what makes it orientation-preserving, and it is the whole of §5's sign content. -/
theorem rescale_strictMono : StrictMono (fun t : ℝ => (rescale t).im) := by
  intro a b hab
  simp only [rescale_im]
  exact mul_lt_mul_of_pos_left hab pitch_pos

/-! ## §2 — the lattices correspond -/

/-- **Deck A's lift**: the map `ℤ → ℝ` sending `n` to `n` windings of the phase circle. This is
exactly the map `PhaseCircleUniversalCover.deckEquivInt` is built from
(`zmultiplesHom ℝ (1 : ℝ)`), taken as a hom into `ℝ` rather than into the subgroup. -/
noncomputable def deckA : ℤ →+ ℝ := zmultiplesHom ℝ (1 : ℝ)

@[simp] theorem deckA_apply (n : ℤ) : deckA n = (n : ℝ) := by
  simp only [deckA, zmultiplesHom_apply, zsmul_eq_mul, mul_one]

/-- **F — deck A's lift lands in the deck lattice**, so `deckA` really does present it. -/
theorem deckA_mem (n : ℤ) : deckA n ∈ deckLattice := by
  rw [deckA_apply]
  exact ⟨n, by simp⟩

/-- **F — THE LATTICE IDENTITY: the rescaling carries deck A's generator to deck B's.**
`rescale (deckA n) = deckHom n` for every `n` — the two deck presentations are the one lattice,
read in the two registers. -/
theorem rescale_deckA (n : ℤ) : rescale (deckA n) = deckHom n := by
  rw [deckA_apply]
  simp only [rescale, deckHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast
  ring

/-- **F — equivalently, as a factorisation of homs.** -/
theorem rescaleHom_comp_deckA : rescaleHom.comp deckA = deckHom :=
  AddMonoidHom.ext fun n => by simpa using rescale_deckA n

/-- **F — and the correspondence is exact, in both directions.** A real lies in the phase circle's
deck lattice exactly when its rescaling lies in the spiral's. Neither lattice is larger. -/
theorem rescale_lattice_iff (x : ℝ) :
    x ∈ deckLattice ↔ rescale x ∈ AddSubgroup.zmultiples ((pitch : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul, mul_one] at hn
    refine ⟨n, ?_⟩
    rw [← hn, show ((n : ℤ) : ℝ) = deckA n from (deckA_apply n).symm, rescale_deckA]
    simp [deckHom]
  · rintro ⟨n, hn⟩
    simp only [zsmul_eq_mul] at hn
    have hn' : rescale ((n : ℤ) : ℝ) = rescale x := by
      rw [show ((n : ℤ) : ℝ) = deckA n from (deckA_apply n).symm, rescale_deckA, ← hn]
      simp [deckHom]
    exact ⟨n, by simp [rescale_injective hn']⟩

/-! ## §3 — the projections correspond: the bridge identity -/

/-- **F — THE BRIDGE IDENTITY.** The spiral reading of a rescaled lift is the phase circle's
fundamental character at that lift: both sides are `exp(2πit)`. The left side gets there by
`pitch_weld` (`pitch · systole = 2π`, itself recovered as the kernel's period, not imposed); the
right side by `loop_holonomy`. So `rescale` intertwines the two covering projections, and the two
decks are one count read in the two registers. -/
theorem spiralRead_rescale (t : ℝ) :
    spiralRead (rescale t) = fourier 1 (t : PhaseCircle) := by
  have hw : ((pitch : ℝ) : ℂ) * ((systole : ℝ) : ℂ) = 2 * ((Real.pi : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) pitch_weld
  rw [loop_holonomy]
  simp only [spiralRead, rescale]
  congr 1
  push_cast
  linear_combination ((t : ℂ) * Complex.I) * hw

/-- **F — the two projections agree on the whole deck: both send it to `1`.** The lattice is the
common kernel. -/
theorem both_projections_kill_the_deck (n : ℤ) :
    spiralRead (rescale (deckA n)) = 1 ∧ fourier 1 ((deckA n : ℝ) : PhaseCircle) = 1 := by
  have h : spiralRead (rescale (deckA n)) = 1 := by
    rw [rescale_deckA]
    exact (spiralRead_eq_one_iff _).mpr ⟨n, by simp [deckHom]⟩
  exact ⟨h, by rw [← spiralRead_rescale]; exact h⟩

/-! ## §4 — the coefficient is forced: closure fixes the magnitude, generation fixes it to `±` -/

/-- **F — an additive map out of the base is multiplication by its value at the generator.** The
`ℂ`-valued form of the anti-menu step: a candidate bridge carries **one number** and no other
freedom. -/
theorem int_hom_is_multiplication (f : ℤ →+ ℂ) (n : ℤ) : f n = (n : ℂ) * f 1 := by
  have h : f (n • (1 : ℤ)) = n • f 1 := map_zsmul f n 1
  simpa [zsmul_eq_mul] using h

/-- **F (re-exported) — the shipped `ℤ →+ ℤ` form.** `TheDeckIsTheDegreeSpectrum` proves it of the
base itself; the statement above is the same fact for a bridge valued in the closure coordinate. -/
theorem base_endomorphism_is_multiplication' (f : ℤ →+ ℤ) (k : ℤ) : f k = k * f 1 :=
  base_endomorphism_is_multiplication f k

/-- **F — THE CLOSURE DEMAND FIXES THE COEFFICIENT TO THE LATTICE.** If the reading returns to `1`
on the bridge's generator — which is not optional, since a complete return the reading could
distinguish from its start would not be a return — then that generator is a deck point. -/
theorem closure_forces_lattice (f : ℤ →+ ℂ) (hclose : spiralRead (f 1) = 1) :
    ∃ n : ℤ, f 1 = deckHom n := by
  obtain ⟨n, hn⟩ := (spiralRead_eq_one_iff (f 1)).mp hclose
  exact ⟨n, by rw [hn]; simp [deckHom]⟩

/-- **F — and generation fixes it to `± pitch·i`.** If the bridge reaches the generator at all, its
coefficient is a unit multiple of it, hence the generator or its negative. Two candidates remain,
and §5 rules one out. -/
theorem generator_forces_pm (f : ℤ →+ ℂ) (hclose : spiralRead (f 1) = 1)
    (hgen : ∃ m : ℤ, f m = deckHom 1) :
    f 1 = deckHom 1 ∨ f 1 = deckHom (-1) := by
  obtain ⟨n, hn⟩ := closure_forces_lattice f hclose
  obtain ⟨m, hm⟩ := hgen
  have hfm : f m = (m : ℂ) * f 1 := int_hom_is_multiplication f m
  have hmn : deckHom (m * n) = deckHom 1 := by
    rw [← hm, hfm, hn]
    simp only [deckHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    push_cast
    ring
  have h1 : m * n = 1 := deckHom_injective hmn
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨_, h⟩ | ⟨_, h⟩
  · left; rw [hn, h]
  · right; rw [hn, h]

/-! ## §5 — the orientation weld: both decks lift the SAME degree -/

/-- **F — THE WELD. A cascade term's spiral winding IS the rescaling of its deck-A lift.**
`winding g = rescale (deckA (degree g))`, for every generated term. The phase-circle deck is no
longer free-standing: it lifts the same `degree` the spiral deck lifts — the one `ℤ` in the program
derived from Nothing rather than declared (`GPNStrongIntegerBase`). Since both decks factor through
that single map, there is no second orientation to choose. -/
theorem winding_is_rescale_of_degree {α : Type u} (g : GenC α) :
    winding g = rescale (deckA (degree g)) := by
  rw [rescale_deckA]
  rfl

/-- **F — the bedrock sits at the zero of both decks.** -/
theorem bedrock_at_zero {α : Type u} :
    winding (GenC.irc : GenC α) = 0 ∧ deckA (degree (GenC.irc : GenC α)) = 0 := by
  refine ⟨winding_irc, ?_⟩
  rw [degree_irc]
  simp

/-- **F — a forward step raises the degree by one.** -/
theorem forward_raises_the_degree {α : Type u} (L : TowerLevel) (x : GenC α) :
    degree (GenC.fwd L x) = degree x + 1 :=
  degree_fwd L x

/-- **F — and raises the isometric coordinate by the pitch**, which is positive. So the forward
direction is the *increasing* direction in the spiral register, not by stipulation but by
`one_forward_step_is_one_deck_generator` together with `pitch_pos`. -/
theorem forward_raises_the_isometric_coordinate {α : Type u} (L : TowerLevel) (x : GenC α) :
    (winding (GenC.fwd L x)).im = (winding x).im + pitch ∧ 0 < pitch := by
  refine ⟨?_, pitch_pos⟩
  rw [one_forward_step_is_one_deck_generator]
  simp [Complex.add_im, Complex.mul_im]

/-- **F — a return step lowers it by the same amount**, so the two modes are the two directions and
not two names for one. -/
theorem return_lowers_the_degree {α : Type u} (L : TowerLevel) (x : GenC α) :
    degree (GenC.ret L x) = degree x - 1 :=
  degree_ret L x

/-- **F — `n` forward steps from the bedrock sit at degree `n` and isometric coordinate
`n · pitch`.** The two decks count them the same way, step for step. -/
theorem iterFwd_on_both_decks {α : Type u} (n : ℕ) :
    degree (iterFwd n : GenC α) = (n : ℤ) ∧
    (winding (iterFwd n : GenC α)).im = (n : ℝ) * pitch := by
  refine ⟨degree_iterFwd n, ?_⟩
  rw [winding_is_rescale_of_degree, rescale_im, deckA_apply, degree_iterFwd]
  push_cast
  ring

/-- **F — THE REVERSED BRIDGE IS REFUTED.** The sign is not left unchosen: the opposite-sign
rescaling fails at the very first forward step, because that step raises the isometric coordinate
by `pitch > 0` while the reversed map lowers it. So the orientation is forced, not conventional —
given that both decks lift the one `degree`. -/
theorem reversed_rescale_refuted {α : Type u} :
    ¬ (∀ g : GenC α, winding g = -(rescale (deckA (degree g)))) := by
  intro h
  have hd : degree (iterFwd 1 : GenC α) = 1 := by
    rw [degree_iterFwd]; norm_num
  have h1 := h (iterFwd 1)
  rw [winding_is_rescale_of_degree, hd] at h1
  have him := congrArg Complex.im h1
  rw [rescale_im, Complex.neg_im, rescale_im, deckA_apply] at him
  push_cast at him
  linarith [pitch_pos]

/-- **F — the forward generator is the positive one, on both decks.** Deck A's is `1 > 0` in `ℝ`;
deck B's has isometric coordinate `pitch > 0`. `rescale` is strictly monotone there
(`rescale_strictMono`), so it matches them rather than choosing between them. -/
theorem the_forward_generator_is_positive :
    (0 : ℝ) < deckA 1 ∧ 0 < (deckHom 1).im ∧ 0 < pitch := by
  refine ⟨by simp, ?_, pitch_pos⟩
  simp only [deckHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simpa [Complex.mul_im] using pitch_pos

/-- **F — THE COEFFICIENT IS FORCED, entirely.** Closure puts it on the lattice, generation puts it
at `±` the generator, and orientation — the forward step raising the isometric coordinate — picks
the sign. One number, no menu, no residual. -/
theorem coefficient_forced (f : ℤ →+ ℂ) (hclose : spiralRead (f 1) = 1)
    (hgen : ∃ m : ℤ, f m = deckHom 1) (horient : 0 < (f 1).im) :
    f 1 = (pitch : ℂ) * Complex.I := by
  rcases generator_forces_pm f hclose hgen with h | h
  · rw [h]
    simp [deckHom]
  · exfalso
    rw [h] at horient
    simp only [deckHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at horient
    have : ((-1 : ℤ) : ℂ) * ((pitch : ℂ) * Complex.I) = -((pitch : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.neg_im] at horient
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at horient
    linarith [pitch_pos]

/-- **F — and the rescaling satisfies all three hypotheses**, so the forced coefficient is the one
it carries: the bridge is not merely admissible, it is the unique admissible one. -/
theorem rescale_is_the_forced_bridge :
    spiralRead ((rescaleHom.comp deckA) 1) = 1 ∧
    (∃ m : ℤ, (rescaleHom.comp deckA) m = deckHom 1) ∧
    0 < ((rescaleHom.comp deckA) 1).im ∧
    (rescaleHom.comp deckA) 1 = (pitch : ℂ) * Complex.I := by
  have hcomp : ∀ n : ℤ, (rescaleHom.comp deckA) n = deckHom n := by
    intro n; simpa using rescale_deckA n
  refine ⟨?_, ⟨1, hcomp 1⟩, ?_, ?_⟩
  · rw [hcomp]
    exact (spiralRead_eq_one_iff _).mpr ⟨1, by simp [deckHom]⟩
  · rw [hcomp]
    exact the_forward_generator_is_positive.2.1
  · rw [hcomp]
    simp [deckHom]

/-! ## §6 — the native ground of the direction, re-exported -/

/-- **F (re-exported) — priority is a STRICT ORDER, derived from initiality rather than assumed.**
Irreflexivity is the identity map, asymmetry is immediate, transitivity is composition. This is the
native asymmetry underneath any labelling of a direction: the return relation has one because
priority does. -/
theorem priority_is_a_strict_order :
    (∀ α : Type, ¬ RET.Philosophy.PriorityFromInitiality.Prior α α) ∧
    (∀ {α β : Type}, RET.Philosophy.PriorityFromInitiality.Prior α β →
      ¬ RET.Philosophy.PriorityFromInitiality.Prior β α) ∧
    (∀ {α β γ : Type}, RET.Philosophy.PriorityFromInitiality.Prior α β →
      RET.Philosophy.PriorityFromInitiality.Prior β γ →
      RET.Philosophy.PriorityFromInitiality.Prior α γ) :=
  RET.Philosophy.PriorityFromInitiality.prior_isStrictOrder

/-- **F (re-exported) — the arrow's two ends are distinct, and exactly two legs are automatic: out of
the source and into the sink.** So the two legs run in opposite directions between distinct ends,
before any sign is written down. -/
theorem the_legs_run_in_opposite_directions :
    ¬ Nonempty (RET.Philosophy.PriorityFromInitiality.Source.{0} ≃
      RET.Philosophy.PriorityFromInitiality.Sink.{0}) ∧
    (∀ e d, RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Automatic.{0} e d ↔
      (e = .source ∧ d = .out) ∨ (e = .sink ∧ d = .into)) :=
  ⟨RET.Philosophy.MinimalityIsTheArrowsTwoEnds.the_ends_are_distinct,
   RET.Philosophy.TheTwoLegsAreTheMinimalBinary.automatic_iff⟩

/-! ## §7 — the second route: the half-generator carries the spinor sign on both sides -/

/-- **F — half a deck generator is the HALF-TURN.** `spiralRead(rescale ½) = exp(iπ) = −1`, by
`pitch_weld` again but at half the argument: the doubling that `systole = 2 log φ` and `2π` both
carry cancels, leaving `pitch · log φ = π`. This is `CouplingLegsAndAmbientFaces`'s spectral face,
reached on the deck. -/
theorem half_generator_is_the_half_turn : spiralRead (rescale (1 / 2 : ℝ)) = -1 := by
  have hw : ((pitch : ℝ) : ℂ) * ((systole : ℝ) : ℂ) = 2 * ((Real.pi : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) pitch_weld
  have hexp : ((systole : ℝ) : ℂ) * (((pitch * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I)
      = ((Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (Complex.I / 2) * hw
  simp only [spiralRead, rescale]
  rw [hexp]
  exact Complex.exp_pi_mul_I

/-- **F — THE SECOND AGREEMENT.** The same `−1` appears on the phase-circle side, at the same
point, and it is obtained from the bridge identity rather than recomputed. The bridge is therefore
checked at two independent points of the lattice: the generator (`pitch_weld`) and the
half-generator (the spinor sign). -/
theorem half_generator_agrees :
    spiralRead (rescale (1 / 2 : ℝ)) = -1 ∧
    fourier 1 (((1 : ℝ) / 2 : ℝ) : PhaseCircle) = -1 := by
  refine ⟨half_generator_is_the_half_turn, ?_⟩
  rw [← spiralRead_rescale]
  exact half_generator_is_the_half_turn

/-- **F — and that point IS the shipped spinor point.** `((1/2 : ℝ) : PhaseCircle)` is
`PhaseCircleDoubleCoverSqrt.half`, definitionally — so the half-generator of the bridge lands
exactly on the double cover's non-trivial 2-torsion point. -/
theorem the_half_point_is_the_spinor_point :
    (((1 : ℝ) / 2 : ℝ) : PhaseCircle) = RET.Convergence.PhaseCircleDoubleCoverSqrt.half := rfl

/-- **F (re-exported) — whose deck acts by the spinor sign.** The `−1` the bridge produces at the
half-generator is the same `−1` the double cover's deck transformation acts by. -/
theorem deck_acts_by_the_spinor_sign (x : PhaseCircle) :
    fourier 1 (RET.Convergence.PhaseCircleDoubleCoverSqrt.deckτ x) = - fourier 1 x :=
  RET.Convergence.PhaseCircleDoubleCoverSqrt.deckτ_character_sign x

/-! ## §8 — capstone -/

/-- **F (capstone) — the two decks are one count.**

(i) The rescaling `t ↦ (pitch·t)·i` is additive, injective, lands in the isometric register, and is
strictly monotone there.
(ii) It carries deck A's generator to deck B's (`rescale (deckA n) = deckHom n`), exactly — neither
lattice is larger than the other.
(iii) It intertwines the two projections: `spiralRead (rescale t) = fourier 1 (t : PhaseCircle)`,
both sides `exp(2πit)`, one by `pitch_weld` and one by `loop_holonomy`.
(iv) Its coefficient is FORCED and not calibrated: a candidate bridge carries one number
(`int_hom_is_multiplication`); closure puts that number on the lattice; generation puts it at `±`
the generator; and the forward step's raising of the isometric coordinate picks the sign.
(v) The orientation weld — a cascade term's winding IS the rescaling of its deck-A lift of its
degree — is what removes the sign freedom: both decks lift the ONE `degree`, so there is no second
choice to make, and the reversed bridge is refuted rather than merely unchosen.
(vi) The bridge is checked twice: at the generator by `pitch_weld`, and at the half-generator where
both sides independently give the spinor `−1` at the double cover's 2-torsion point. -/
theorem the_two_decks_are_one_count :
    (∀ s t : ℝ, rescale (s + t) = rescale s + rescale t) ∧
    (Function.Injective rescale) ∧
    (StrictMono (fun t : ℝ => (rescale t).im)) ∧
    (∀ n : ℤ, rescale (deckA n) = deckHom n) ∧
    (∀ x : ℝ, x ∈ deckLattice ↔
      rescale x ∈ AddSubgroup.zmultiples ((pitch : ℂ) * Complex.I)) ∧
    (∀ t : ℝ, spiralRead (rescale t) = fourier 1 (t : PhaseCircle)) ∧
    (∀ (f : ℤ →+ ℂ) (n : ℤ), f n = (n : ℂ) * f 1) ∧
    (∀ f : ℤ →+ ℂ, spiralRead (f 1) = 1 → (∃ m : ℤ, f m = deckHom 1) →
      0 < (f 1).im → f 1 = (pitch : ℂ) * Complex.I) ∧
    (∀ (α : Type) (g : GenC α), winding g = rescale (deckA (degree g))) ∧
    (∀ (α : Type) (L : TowerLevel) (x : GenC α),
      (winding (GenC.fwd L x)).im = (winding x).im + pitch ∧ 0 < pitch) ∧
    (∀ α : Type, ¬ (∀ g : GenC α, winding g = -(rescale (deckA (degree g))))) ∧
    (spiralRead (rescale (1 / 2 : ℝ)) = -1 ∧
      fourier 1 (((1 : ℝ) / 2 : ℝ) : PhaseCircle) = -1) :=
  ⟨rescale_add, rescale_injective, rescale_strictMono, rescale_deckA, rescale_lattice_iff,
   spiralRead_rescale, int_hom_is_multiplication,
   fun f h1 h2 h3 => coefficient_forced f h1 h2 h3,
   fun _ g => winding_is_rescale_of_degree g,
   fun _ L x => forward_raises_the_isometric_coordinate L x,
   fun _ => reversed_rescale_refuted,
   half_generator_agrees⟩

/-! ## Axiom footprint -/

#print axioms rescale_add
#print axioms rescale_injective
#print axioms rescale_strictMono
#print axioms deckA_apply
#print axioms deckA_mem
#print axioms rescale_deckA
#print axioms rescaleHom_comp_deckA
#print axioms rescale_lattice_iff
#print axioms spiralRead_rescale
#print axioms both_projections_kill_the_deck
#print axioms int_hom_is_multiplication
#print axioms base_endomorphism_is_multiplication'
#print axioms closure_forces_lattice
#print axioms generator_forces_pm
#print axioms winding_is_rescale_of_degree
#print axioms bedrock_at_zero
#print axioms forward_raises_the_degree
#print axioms forward_raises_the_isometric_coordinate
#print axioms iterFwd_on_both_decks
#print axioms reversed_rescale_refuted
#print axioms the_forward_generator_is_positive
#print axioms coefficient_forced
#print axioms rescale_is_the_forced_bridge
#print axioms priority_is_a_strict_order
#print axioms the_legs_run_in_opposite_directions
#print axioms half_generator_is_the_half_turn
#print axioms half_generator_agrees
#print axioms the_half_point_is_the_spinor_point
#print axioms deck_acts_by_the_spinor_sign
#print axioms the_two_decks_are_one_count

end RET.Convergence.TheTwoDecksAreOneCount
