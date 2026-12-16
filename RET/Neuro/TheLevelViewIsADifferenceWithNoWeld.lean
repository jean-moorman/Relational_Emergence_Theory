/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheLevelViewIsADifferenceWithNoWeld — the level's view is a bounded difference from the
  locus where it vanishes, never an absolute value; its own half-exchange fixes nothing, so the level
  hosts no return face for it and the mediator lies outside; and **boundedness does not type a
  register**, because both components are bounded

## What this builds

`LevelLatticeIsBothRegisters` constructs `levelView z = (residue base z.re, residue pitch z.im)` and
proves it vanishes exactly on the level lattice (`levelView_eq_zero_iff`) and is constant on that
lattice's cosets (`levelView_invariant`). Those two facts already say what a *difference from a
locus* is: a quantity that is zero on the locus and blind to displacement by it.

This module draws the consequences that were not drawn, and finds a negative that constrains how the
result may be read.

* **It is a difference, not a value.** Two distinct contents carry the same view
  (`the_view_has_no_absolute_value`), exhibited at one modulus step — so no absolute reading exists
  and only differences are content. This is Move 4's priority-to-localization at the level: the level
  cannot say *where* it is, only how far it stands from its own locus.
* **It is bounded, in both components** (`the_view_is_bounded`), by the level's own two moduli. The
  bound is derived from the carry — `residue_lt` — and not assumed.
* **Its half-exchange fixes nothing.** `crossHalf` is an involution (shipped) and is fixed-point-free
  (`crossHalf_ne_self`, one line: both branches move by half a modulus). By
  `ReturnFaceIsTheSymmetrization.no_returnFace_of_fixedPointFree` — *an involution that fixes nothing
  admits no return face* — the level therefore **hosts no return face for its own view**
  (`the_exchange_hosts_no_return_face`), and the exchange's weld is empty
  (`the_exchanges_weld_is_empty`).

  That is `no_corner_is_a_weld` and `cycle_welds_are_empty` in the register where the view actually
  lives, and it is the level's form of *no register hosts its own mediator*: whatever mediates the
  two halves is not a value the view takes.
* **And its two moves are the closure cycle's two half-turns** — the crossing and the unit carry,
  intertwined with `flexOf` and `dualOf` (`TheCellCarriesTheClosureCycle`), re-exported at the point
  of use.

## ⚠ RETRACTED 2026-09-04 — two framings, both importing a classical shape

The first version of this header posed two things as open that RET already settles, and both had one
cause: **a classical object smuggled in as the target**.

**(1) "Which locus is the boundary?"** The withdrawn honest-scope note read:

  > *"NOT claimed: that the locus here and `TheCellIsTheLevelsTrinary.CarryLocus` coincide. They do
  > not … Which of the two a boundary should be is an open derivation and is not settled here."*

That treats a boundary as a **region** — a set of contents one must choose between. RET forbids it.
GPN-strong gives Nothing no external sink, so a return cannot destroy and must carry; a carry is
division with remainder and has **exactly two outputs**; and `the_locus_is_not_a_third_output` proves
the depth is recovered from the two with the pair faithful, so **there is no third datum for a
boundary to be**. `DeckLegsCarryTheTwoScopes.no_third_region_of_the_deck` and `cycle_welds_are_empty`
are the same statement in two further registers. A boundary is the *condition that an output
vanishes*, never a region between two — so `InLevelLattice` and `CarryLocus` were never two
candidates. `closure_iff_both_components_vanish` exhibits the actual relation: one is the
conjunction, the other one conjunct.

**(2) "The certification grounds fail."** The withdrawn section reported that `bounded` and
`reference-free` do not discriminate between the registers, and concluded that two of
`ConductanceVoltageCurrent`'s three stated grounds are unavailable. The theorems are kept — they are
true — but the conclusion drawn from them imported **a potential is a scalar**, and so asked which
register the scalar sits in.

There is no such scalar. The view is a **pair**, and neither register hosts its own mediator (`i`
absent from `ℝ`, `√φ` from `ℚ`), so the two are irreducibly two and whatever relates them is a
*bridge across* them rather than a value *within* one. Both components are bounded and reference-free
**because the object has two coordinates**, which is why a certification analysis locates its
properties twice. That is not a defect in any register assignment; it is what a two-conjunct object
looks like when tested one invariant at a time.

## The pair, and why no single component can stand in for it

`closure_needs_both_registers` states it upstream — *"a single-variable account of excitability is
missing a conjunct, not merely coarse"* — and §3 proves the level's form:

  > `closure_iff_both_components_vanish` — closure is **both** components vanishing;
  > `no_reading_of_the_radial_alone_decides` / `no_reading_of_the_isometric_alone_decides` — **no**
  > function of one component decides closure, because two contents agreeing in that component
  > differ in whether they close.

So the two components are not two candidate readings of one quantity to be adjudicated. They are the
two conjuncts of one condition, and any scalar reading has silently dropped one.

## Honest scope

F (0-sorry, no `native_decide`, this module): that the view vanishes exactly on the locus and is
constant on its cosets, re-exported; that two distinct contents share a view, so no absolute value
exists; the boundedness of both components; that closure is both components vanishing and that **no
reading of either component alone decides it**, with both witnesses computed; that boundedness and
reference-freedom each hold of both components; that the half-exchange is fixed-point-free, hence
hosts no return face and has an empty weld; and the intertwining of the view's two moves with the
cycle's two half-turns.

**Two new objects**: the fixed-point-freeness with the return-face consequence drawn from it, and the
two-conjunct separation of §3. Everything else is composition of shipped content.

NOT claimed: that either component *is* any domain quantity. No domain term occurs in any statement.

On `TheCellIsTheLevelsTrinary.CarryLocus`: it is the **radial conjunct** of the condition here, by
`closure_iff_both_components_vanish`. That is a relation between a conjunction and one of its
conjuncts, not a competition between two candidate boundaries — see the header retraction.
-/

import RET.Neuro.TheCellCarriesTheClosureCycle
import RET.Neuro.LevelLatticeIsBothRegisters
import RET.Neuro.ConductanceVoltageCurrent
import RET.Convergence.ReturnFaceIsTheSymmetrization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheLevelViewIsADifferenceWithNoWeld

open RET.Neuro.WeldIsCarryNotErasure (base residue carried base_eq_three residue_lt residue_nonneg)
open RET.Neuro.LevelLatticeIsBothRegisters
  (levelView InLevelLattice levelView_eq_zero_iff levelView_invariant level_strictly_larger
   base_real_pos base_real_ne)
open RET.Neuro.TheCellCarriesTheClosureCycle
  (crossHalf crossHalf_involutive stateOf stateOf_crossHalf stateOf_unit_carry flexOf dualOf)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsInvolution IsReturnFace Weld no_returnFace_of_fixedPointFree)
open RET.Convergence.CarryIsLocalizationAndExtension (residue_zero residue_half)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)

/-! ## §1 — the view vanishes exactly on the locus, and is blind to it -/

/-- **F (re-exported) — the view vanishes exactly on the locus.** This is what makes it a difference
*from* that locus rather than a quantity that happens to be small there. -/
theorem the_view_vanishes_exactly_on_the_locus (z : ℂ) :
    levelView z = (0, 0) ↔ InLevelLattice z :=
  levelView_eq_zero_iff z

/-- **F (re-exported) — and it is constant on the locus's cosets.** Displacing by any element of the
locus is invisible to the level. -/
theorem the_view_is_blind_to_the_locus (z l : ℂ) (hl : InLevelLattice l) :
    levelView (z + l) = levelView z :=
  levelView_invariant z l hl

/-- **F — SO THERE IS NO ABSOLUTE VALUE.** Two distinct contents carry the same view, exhibited at
one modulus step. The level cannot say where it is; it can only say how far it stands from its own
locus, which is Move 4's priority to localization read at a level. -/
theorem the_view_has_no_absolute_value :
    ∃ z w : ℂ, z ≠ w ∧ levelView z = levelView w := by
  refine ⟨((base : ℝ) : ℂ), 0, ?_, ?_⟩
  · intro h
    have hre : ((base : ℝ) : ℂ).re = (0 : ℂ).re := by rw [h]
    rw [Complex.ofReal_re, Complex.zero_re, base_eq_three] at hre
    norm_num at hre
  · have h := levelView_invariant 0 ((base : ℝ) : ℂ) level_strictly_larger.1
    simpa using h

/-! ## §2 — the view is bounded, in both components -/

/-- **F — the view is confined to the level's own two moduli.** Derived from the carry
(`residue_lt`), not assumed: past a modulus the content has ascended and the level reads the
remainder. -/
theorem the_view_is_bounded (z : ℂ) :
    (0 ≤ (levelView z).1 ∧ (levelView z).1 < (base : ℝ)) ∧
    (0 ≤ (levelView z).2 ∧ (levelView z).2 < pitch) := by
  constructor
  · exact ⟨residue_nonneg base_real_pos, residue_lt base_real_pos⟩
  · exact ⟨residue_nonneg pitch_pos, residue_lt pitch_pos⟩

/-! ## §3 — the view is a PAIR: no single component decides closure -/

/-- **F — closure is BOTH components vanishing.** The level's locus is a conjunction, so the two
components are two conjuncts of one condition and not two readings of one quantity. -/
theorem closure_iff_both_components_vanish (z : ℂ) :
    InLevelLattice z ↔ ((levelView z).1 = 0 ∧ (levelView z).2 = 0) := by
  constructor
  · intro h
    have hv := (levelView_eq_zero_iff z).mpr h
    exact ⟨by rw [hv], by rw [hv]⟩
  · rintro ⟨h1, h2⟩
    refine (levelView_eq_zero_iff z).mp ?_
    have hp : levelView z = ((levelView z).1, (levelView z).2) := rfl
    rw [hp, h1, h2]

/-- **F — the empty content closes.** -/
theorem zero_is_closed : InLevelLattice (0 : ℂ) := by
  rw [closure_iff_both_components_vanish]
  constructor
  · show residue (base : ℝ) (0 : ℝ) = 0
    exact residue_zero _
  · show residue pitch (0 : ℝ) = 0
    exact residue_zero _

/-- A content whose **radial** component vanishes and whose isometric one does not. -/
noncomputable def offIsometric : ℂ := ⟨0, pitch / 2⟩

/-- A content whose **isometric** component vanishes and whose radial one does not. -/
noncomputable def offRadial : ℂ := ⟨(base : ℝ) / 2, 0⟩

theorem levelView_offIsometric :
    (levelView offIsometric).1 = 0 ∧ (levelView offIsometric).2 = pitch / 2 := by
  constructor
  · show residue (base : ℝ) (0 : ℝ) = 0
    exact residue_zero _
  · show residue pitch (pitch / 2) = pitch / 2
    exact residue_half pitch_pos

theorem levelView_offRadial :
    (levelView offRadial).1 = (base : ℝ) / 2 ∧ (levelView offRadial).2 = 0 := by
  constructor
  · show residue (base : ℝ) ((base : ℝ) / 2) = (base : ℝ) / 2
    exact residue_half base_real_pos
  · show residue pitch (0 : ℝ) = 0
    exact residue_zero _

/-- **F — a content can have the radial conjunct and fail to close.** -/
theorem offIsometric_not_closed : ¬ InLevelLattice offIsometric := by
  rw [closure_iff_both_components_vanish]
  rintro ⟨-, h2⟩
  rw [levelView_offIsometric.2] at h2
  linarith [pitch_pos]

/-- **F — and a content can have the isometric conjunct and fail to close.** -/
theorem offRadial_not_closed : ¬ InLevelLattice offRadial := by
  rw [closure_iff_both_components_vanish]
  rintro ⟨h1, -⟩
  rw [levelView_offRadial.1] at h1
  linarith [base_real_pos]

/-- **F — NO READING OF THE RADIAL COMPONENT ALONE DECIDES CLOSURE.** The empty content and a
content displaced by half a pitch agree in their radial component and differ in whether they close,
so no function whatever of that component can settle it. -/
theorem no_reading_of_the_radial_alone_decides :
    ¬ ∃ f : ℝ → Prop, ∀ z : ℂ, InLevelLattice z ↔ f ((levelView z).1) := by
  rintro ⟨f, hf⟩
  have h0 : f ((levelView (0 : ℂ)).1) := (hf 0).mp zero_is_closed
  have hz : (levelView offIsometric).1 = (levelView (0 : ℂ)).1 := by
    rw [levelView_offIsometric.1]
    show (0 : ℝ) = residue (base : ℝ) (0 : ℝ)
    exact (residue_zero _).symm
  exact offIsometric_not_closed ((hf offIsometric).mpr (by rw [hz]; exact h0))

/-- **F — AND NO READING OF THE ISOMETRIC COMPONENT ALONE DECIDES IT EITHER.** So a scalar account
of closure is not coarse but incomplete: it has dropped a conjunct. -/
theorem no_reading_of_the_isometric_alone_decides :
    ¬ ∃ f : ℝ → Prop, ∀ z : ℂ, InLevelLattice z ↔ f ((levelView z).2) := by
  rintro ⟨f, hf⟩
  have h0 : f ((levelView (0 : ℂ)).2) := (hf 0).mp zero_is_closed
  have hz : (levelView offRadial).2 = (levelView (0 : ℂ)).2 := by
    rw [levelView_offRadial.2]
    show (0 : ℝ) = residue pitch (0 : ℝ)
    exact (residue_zero _).symm
  exact offRadial_not_closed ((hf offRadial).mpr (by rw [hz]; exact h0))

/-! ### §3b — hence the invariants show up on both coordinates

The two theorems below were reported as a *negative about the register grounds*. They are kept and
are true; what they show is that the object is a **pair**, so a test applied one invariant at a time
finds its properties twice. -/

/-- **F — each component is bounded by a positive modulus of its own.** So a test asking only
*"is this reading confined"* returns the same answer on both, and cannot pick one. -/
theorem bounded_holds_of_both_components (z : ℂ) :
    (∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).1 ∧ (levelView z).1 < M) ∧
    (∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).2 ∧ (levelView z).2 < M) :=
  ⟨⟨(base : ℝ), base_real_pos, residue_nonneg base_real_pos, residue_lt base_real_pos⟩,
   ⟨pitch, pitch_pos, residue_nonneg pitch_pos, residue_lt pitch_pos⟩⟩

/-- **F — and reference-freedom likewise.** `levelView_invariant` is a statement about the pair, so
*"are only differences measurable"* holds of each component separately. The second of the two
certifications, also failing to discriminate. -/
theorem reference_freedom_holds_of_both_components (z l : ℂ) (hl : InLevelLattice l) :
    (levelView (z + l)).1 = (levelView z).1 ∧ (levelView (z + l)).2 = (levelView z).2 := by
  rw [levelView_invariant z l hl]
  exact ⟨rfl, rfl⟩

/-- **F (assembled) — the invariants are present on both coordinates.** Both components are bounded
and both are reference-free, which is what a two-conjunct object looks like when tested one
invariant at a time — the shape `ThePolesCrossMediateTheRegisters` identified for idempotence, here
for boundedness and reference-freedom.

*Renamed 2026-09-04 from `neither_certification_types_the_register`, whose name asserted the
withdrawn framing (see the header retraction): the moral is not that a register assignment lacks
grounds, but that the object being tested is the pair.* -/
theorem both_invariants_hold_of_both_components (z l : ℂ) (hl : InLevelLattice l) :
    ((∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).1 ∧ (levelView z).1 < M) ∧
      (∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).2 ∧ (levelView z).2 < M)) ∧
    ((levelView (z + l)).1 = (levelView z).1 ∧ (levelView (z + l)).2 = (levelView z).2) :=
  ⟨bounded_holds_of_both_components z, reference_freedom_holds_of_both_components z l hl⟩

/-- **F (re-exported) — what DOES separate the two registers**, unchanged. The isometric admissible
values are separated by a whole pitch; radial disagreements come arbitrarily small. This is the
discriminant that survives §3, and it is about the registers' *admissible values*, not about a
reading's boundedness. -/
theorem the_registers_are_still_separated :
    (∀ n m : ℤ, n ≠ m → pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) :=
  RET.Neuro.ConductanceVoltageCurrent.registers_are_lattice_versus_continuum

/-! ## §4 — the half-exchange fixes nothing, so the level hosts no return face for its view -/

/-- **F — THE HALF-EXCHANGE IS FIXED-POINT-FREE.** Both branches displace by half a modulus, and a
positive modulus has no zero half. One line, and it is what §4 turns on. -/
theorem crossHalf_ne_self {m : ℝ} (hm : 0 < m) (d : ℝ) : crossHalf m d ≠ d := by
  unfold crossHalf
  by_cases h : residue m d < m / 2
  · rw [if_pos h]; intro hc; linarith
  · rw [if_neg h]; intro hc; linarith

/-- **F — and it is an involution** (shipped), so it is a genuine exchange of the two halves rather
than a drift. -/
theorem crossHalf_is_an_involution {m : ℝ} (hm : 0 < m) : IsInvolution (crossHalf m) :=
  fun d => crossHalf_involutive hm d

/-- **F — SO THE LEVEL HOSTS NO RETURN FACE FOR ITS OWN VIEW.** An involution that fixes nothing
admits no return face on an inhabited type; the half-exchange fixes nothing; the reals are
inhabited. So no map carries the two halves onto one in the way a weld requires — the mediator of
the two halves is not a value the view takes.

This is `no_corner_is_a_weld` and `cycle_welds_are_empty` in the register the view lives in, and the
level's form of *no register hosts its own mediator*. -/
theorem the_exchange_hosts_no_return_face {m : ℝ} (hm : 0 < m) (C : ℝ → ℝ) :
    ¬ IsReturnFace (crossHalf m) C :=
  no_returnFace_of_fixedPointFree (fun d => crossHalf_ne_self hm d) C

/-- **F — equivalently, the exchange's weld is empty.** There is no content at which the two halves
coincide, so the locus where they meet lies outside the level's own view. -/
theorem the_exchanges_weld_is_empty {m : ℝ} (hm : 0 < m) :
    Weld (crossHalf m) = (∅ : Set ℝ) := by
  ext d
  simp only [Weld, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  exact crossHalf_ne_self hm d

/-! ## §5 — the view's two moves ARE the closure cycle's two half-turns -/

/-- **F (re-exported) — the intertwining.** The crossing is the radial half-turn on the level's
states and the unit carry is the register half-turn, at every depth. So the view's dynamics is the
closure cycle rather than something acting alongside it. -/
theorem the_views_two_moves_are_the_cycles_half_turns {m : ℝ} (hm : 0 < m) (d : ℝ) :
    stateOf m (crossHalf m d) = flexOf (stateOf m d) ∧
    stateOf m (d + m) = dualOf (stateOf m d) :=
  ⟨stateOf_crossHalf hm d, stateOf_unit_carry hm d⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the level's view is a bounded difference with no weld of its own.**

(i) It vanishes exactly on the locus and is constant on that locus's cosets, so it is a difference
*from* the locus; and two distinct contents share a view, so no absolute reading exists.
(ii) It is bounded in both components by the level's own moduli, derived from the carry.
(iii) **It is a pair, and no single component stands in for it**: closure is both components
vanishing, and no reading of either component alone decides closure — two contents agreeing in one
component differ in whether they close. A scalar account has dropped a conjunct.
(iv) Hence boundedness and reference-freedom each hold of *both* components; what separates the
registers is their admissible values — isometric a lattice, radial a continuum.
(v) The view's own half-exchange is a fixed-point-free involution, so the level hosts **no return
face** for it and the exchange's weld is empty: the mediator of the two halves is not a value the
view takes.
(vi) And the view's two moves are the closure cycle's two half-turns, intertwined at every depth. -/
theorem the_level_view_is_a_difference_with_no_weld {m : ℝ} (hm : 0 < m) :
    (∀ z : ℂ, levelView z = (0, 0) ↔ InLevelLattice z) ∧
    (∀ z l : ℂ, InLevelLattice l → levelView (z + l) = levelView z) ∧
    (∃ z w : ℂ, z ≠ w ∧ levelView z = levelView w) ∧
    (∀ z : ℂ, (0 ≤ (levelView z).1 ∧ (levelView z).1 < (base : ℝ)) ∧
      (0 ≤ (levelView z).2 ∧ (levelView z).2 < pitch)) ∧
    (∀ z : ℂ, InLevelLattice z ↔ ((levelView z).1 = 0 ∧ (levelView z).2 = 0)) ∧
    (¬ ∃ f : ℝ → Prop, ∀ z : ℂ, InLevelLattice z ↔ f ((levelView z).1)) ∧
    (¬ ∃ f : ℝ → Prop, ∀ z : ℂ, InLevelLattice z ↔ f ((levelView z).2)) ∧
    (∀ z : ℂ,
      (∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).1 ∧ (levelView z).1 < M) ∧
      (∃ M : ℝ, 0 < M ∧ 0 ≤ (levelView z).2 ∧ (levelView z).2 < M)) ∧
    ((∀ n k : ℤ, n ≠ k → pitch ≤ |(n : ℝ) * pitch - (k : ℝ) * pitch|) ∧
      (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε)) ∧
    (∀ d : ℝ, crossHalf m d ≠ d) ∧
    (∀ C : ℝ → ℝ, ¬ IsReturnFace (crossHalf m) C) ∧
    (Weld (crossHalf m) = (∅ : Set ℝ)) ∧
    (∀ d : ℝ, stateOf m (crossHalf m d) = flexOf (stateOf m d) ∧
      stateOf m (d + m) = dualOf (stateOf m d)) :=
  ⟨levelView_eq_zero_iff, fun z l hl => levelView_invariant z l hl,
   the_view_has_no_absolute_value, the_view_is_bounded,
   closure_iff_both_components_vanish,
   no_reading_of_the_radial_alone_decides, no_reading_of_the_isometric_alone_decides,
   bounded_holds_of_both_components, the_registers_are_still_separated,
   fun d => crossHalf_ne_self hm d,
   fun C => the_exchange_hosts_no_return_face hm C,
   the_exchanges_weld_is_empty hm,
   fun d => the_views_two_moves_are_the_cycles_half_turns hm d⟩

/-! ## Axiom footprint -/

#print axioms the_view_vanishes_exactly_on_the_locus
#print axioms the_view_is_blind_to_the_locus
#print axioms the_view_has_no_absolute_value
#print axioms the_view_is_bounded
#print axioms closure_iff_both_components_vanish
#print axioms zero_is_closed
#print axioms levelView_offIsometric
#print axioms levelView_offRadial
#print axioms offIsometric_not_closed
#print axioms offRadial_not_closed
#print axioms no_reading_of_the_radial_alone_decides
#print axioms no_reading_of_the_isometric_alone_decides
#print axioms bounded_holds_of_both_components
#print axioms reference_freedom_holds_of_both_components
#print axioms both_invariants_hold_of_both_components
#print axioms the_registers_are_still_separated
#print axioms crossHalf_ne_self
#print axioms crossHalf_is_an_involution
#print axioms the_exchange_hosts_no_return_face
#print axioms the_exchanges_weld_is_empty
#print axioms the_views_two_moves_are_the_cycles_half_turns
#print axioms the_level_view_is_a_difference_with_no_weld

end RET.Neuro.TheLevelViewIsADifferenceWithNoWeld
