/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.ClosureCycleIsForcedAtEveryLevel — `RegisterTypedCycle`: what every cycle of two binary
  coordinates and two half-turns typed against them has — the half-turns commute, the four-move
  alternation closes, no state is fixed by any move, the carrier has four elements, and the half-turns are
  determined by the coordinates; and on the cover one traversal advances the scale by one systole

## The structure

A `RegisterTypedCycle A` carries two coordinates `addr face : A → ZMod 2`, two involutions `flex`,
`dual`, the typing (`flex` moves `addr` and keeps `face`, `dual` the reverse) and `faithful` (the two
coordinates determine the state).

## What every such cycle has (§2)

| output | theorem |
|---|---|
| the two half-turns commute | `half_turns_commute` (through `faithful`) |
| all three non-identity moves are fixed-point-free | `flex_ne`, `dual_ne`, `twist_ne` |
| the four-move alternation closes | `cycle_closes` |
| four distinct corners exhausting the carrier | `four_corners_distinct`, `four_corners_exhaust` |
| exactly four elements | `card_is_four` |
| the half-turns are determined by the coordinates | `cycle_is_unique` |

`faithfulness_is_load_bearing` (§6b) exhibits eight states meeting every typing axiom but `faithful`,
on which the half-turns fail to commute and the alternation fails to close.

A native instance and the uniqueness of the structure up to a unique coordinate-preserving equivalence
are in `Convergence/TheClosureCycleIsAPairOfLegs` (`legCycle`, `every_cycle_is_the_leg_cycle`).

## The cover (§5)

`flexLift` adds half a systole to the real coordinate and `dualLift` one pitch to the imaginary one. One
traversal advances the real coordinate by one systole (`cycle_radial_gain`), `exp systole = φ²`
(`radial_gain_is_phi_squared`), the imaginary coordinate by two pitches (`cycle_isometric_gain`), and the
corner class returns (`cycle_returns_the_corner`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Neuro.ConnectionIsAPair
import RET.Neuro.BranchSegmentStratum
import RET.Neuro.DeckLegsCarryTheTwoScopes
import RET.Convergence.OrientationBinaryAndSystoleDoubling
import RET.Convergence.BridgeIsTheSelfDualBody
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.ClosureCycleIsForcedAtEveryLevel

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)

/-! ## §1 — the structure: two registers, one binary each, typed -/

/-- A **register-typed closure structure**: two coordinates and two
half-turns typed against them.

Nothing here mentions a cardinality, a Klein group, or a cycle. Every one of those is derived in
§2. The fields are: one binary per register (`addr`, `face`, with `faithful` saying there is no
third coordinate); each half-turn an involution; and the register typing — `flex` moves the scale
address and preserves the register face, `dual` the reverse. -/
structure RegisterTypedCycle (A : Type) where
  /-- The radial half-turn. -/
  flex : A → A
  /-- The register half-turn. -/
  dual : A → A
  /-- The radial coordinate's binary — the scale address. -/
  addr : A → ZMod 2
  /-- The isometric coordinate's binary — the register face. -/
  face : A → ZMod 2
  /-- `flex` is an involution. -/
  flex_invol : ∀ a, flex (flex a) = a
  /-- `dual` is an involution. -/
  dual_invol : ∀ a, dual (dual a) = a
  /-- The radial half-turn moves the scale address. -/
  flex_moves_addr : ∀ a, addr (flex a) = addr a + 1
  /-- And preserves the register face. -/
  flex_fixes_face : ∀ a, face (flex a) = face a
  /-- The register half-turn preserves the scale address. -/
  dual_fixes_addr : ∀ a, addr (dual a) = addr a
  /-- And moves the register face. -/
  dual_moves_face : ∀ a, face (dual a) = face a + 1
  /-- The two coordinates determine the state. -/
  faithful : ∀ a b, addr a = addr b → face a = face b → a = b

variable {A : Type} (C : RegisterTypedCycle A)

/-- The **product move** — both registers at once. -/
def twist (a : A) : A := C.flex (C.dual a)

private theorem succ_ne (x : ZMod 2) : x + 1 ≠ x := by revert x; decide

private theorem two_cases (x y : ZMod 2) : y = x ∨ y = x + 1 := by revert x y; decide

/-! ## §2 — everything else is an output -/

/-- **F — the radial half-turn is fixed-point-free.** It moves the scale address, and in a binary
nothing is its own successor. -/
theorem flex_ne (a : A) : C.flex a ≠ a := by
  intro h
  have h1 : C.addr (C.flex a) = C.addr a + 1 := C.flex_moves_addr a
  rw [h] at h1
  exact succ_ne (C.addr a) h1.symm

/-- **F — so is the register half-turn.** -/
theorem dual_ne (a : A) : C.dual a ≠ a := by
  intro h
  have h1 : C.face (C.dual a) = C.face a + 1 := C.dual_moves_face a
  rw [h] at h1
  exact succ_ne (C.face a) h1.symm

/-- **F — and the two half-turns are never equal at a point.** They disagree on the scale address,
which is the register typing doing the separating. -/
theorem flex_ne_dual (a : A) : C.flex a ≠ C.dual a := by
  intro h
  have h1 : C.addr (C.flex a) = C.addr a + 1 := C.flex_moves_addr a
  rw [h, C.dual_fixes_addr] at h1
  exact succ_ne (C.addr a) h1.symm

/-- **F — THE TWO HALF-TURNS COMMUTE, and this is derived.** Both composites carry the scale
address to `addr a + 1` and the register face to `face a + 1`, and the two coordinates determine the
state (`faithful`). -/
theorem half_turns_commute (a : A) : C.dual (C.flex a) = C.flex (C.dual a) := by
  refine C.faithful _ _ ?_ ?_
  · rw [C.dual_fixes_addr, C.flex_moves_addr, C.flex_moves_addr, C.dual_fixes_addr]
  · rw [C.dual_moves_face, C.flex_fixes_face, C.flex_fixes_face, C.dual_moves_face]

/-- **F — the product move is an involution.** -/
theorem twist_invol (a : A) : twist C (twist C a) = a := by
  show C.flex (C.dual (C.flex (C.dual a))) = a
  rw [half_turns_commute C (C.dual a), C.dual_invol, C.flex_invol]

/-- **F — and it is fixed-point-free too**, so all three non-identity moves genuinely move every
state. -/
theorem twist_ne (a : A) : twist C a ≠ a := by
  intro h
  have h1 : C.addr (C.flex (C.dual a)) = C.addr (C.dual a) + 1 := C.flex_moves_addr (C.dual a)
  rw [C.dual_fixes_addr] at h1
  have h2 : C.flex (C.dual a) = a := h
  rw [h2] at h1
  exact succ_ne (C.addr a) h1.symm

/-- **F — THE CYCLE CLOSES.** Alternating the two half-turns four times returns every state to
itself. This is not checked over four constructors; it follows from the two involutions and their
derived commutation. -/
theorem cycle_closes (a : A) : C.dual (C.flex (C.dual (C.flex a))) = a := by
  rw [← half_turns_commute C (C.flex a), C.dual_invol, C.flex_invol]

/-- **F — NEITHER REGISTER CLOSES ALONE.** Each half-turn squares to the identity, so iterating one
of them returns without ever reaching the other's corners; and the two are never equal, so one
cannot stand in for the other. -/
theorem single_register_does_not_close (a : A) :
    C.flex (C.flex a) = a ∧ C.dual (C.dual a) = a ∧ C.flex a ≠ C.dual a :=
  ⟨C.flex_invol a, C.dual_invol a, flex_ne_dual C a⟩

/-- **F — and sharper: the register half-turn's image is not on the radial half-turn's orbit.** The
orbit of `a` under `flex` alone is `{a, flex a}`, and `dual a` is in neither. -/
theorem flex_orbit_misses_the_dual (a : A) : C.dual a ≠ a ∧ C.dual a ≠ C.flex a :=
  ⟨dual_ne C a, fun h => flex_ne_dual C a h.symm⟩

/-- **F — THE FOUR CORNERS ARE DISTINCT.** All six pairs, each separated by one of the two
coordinates. The four is not written down anywhere in the structure. -/
theorem four_corners_distinct (a : A) :
    a ≠ C.flex a ∧ a ≠ C.dual a ∧ a ≠ twist C a ∧
    C.flex a ≠ C.dual a ∧ C.flex a ≠ twist C a ∧ C.dual a ≠ twist C a := by
  refine ⟨fun h => flex_ne C a h.symm, fun h => dual_ne C a h.symm,
    fun h => twist_ne C a h.symm, flex_ne_dual C a, ?_, ?_⟩
  · intro h
    have h1 : C.face (C.flex a) = C.face a := C.flex_fixes_face a
    have h2 : C.face (C.flex (C.dual a)) = C.face a + 1 := by
      rw [C.flex_fixes_face, C.dual_moves_face]
    have h3 : C.flex a = C.flex (C.dual a) := h
    rw [h3, h2] at h1
    exact succ_ne (C.face a) h1
  · intro h
    have h3 : C.flex (C.dual a) = C.dual a := h.symm
    exact flex_ne C (C.dual a) h3

/-- **F — and they exhaust the carrier**: every state is one of the four corners of every state. -/
theorem four_corners_exhaust (a b : A) :
    b = a ∨ b = C.flex a ∨ b = C.dual a ∨ b = twist C a := by
  rcases two_cases (C.addr a) (C.addr b) with hx | hx <;>
    rcases two_cases (C.face a) (C.face b) with hy | hy
  · exact Or.inl (C.faithful _ _ hx hy)
  · refine Or.inr (Or.inr (Or.inl (C.faithful _ _ ?_ ?_)))
    · rw [hx, C.dual_fixes_addr]
    · rw [hy, C.dual_moves_face]
  · refine Or.inr (Or.inl (C.faithful _ _ ?_ ?_))
    · rw [hx, C.flex_moves_addr]
    · rw [hy, C.flex_fixes_face]
  · refine Or.inr (Or.inr (Or.inr (C.faithful _ _ ?_ ?_)))
    · show C.addr b = C.addr (C.flex (C.dual a))
      rw [hx, C.flex_moves_addr, C.dual_fixes_addr]
    · show C.face b = C.face (C.flex (C.dual a))
      rw [hy, C.flex_fixes_face, C.dual_moves_face]

/-- **F — the coordinates are a bijection onto the pair of binaries.** Injective because there is no
third coordinate; surjective because the four corners realize all four combinations. -/
theorem coords_bijective (h : Nonempty A) :
    Function.Bijective (fun a : A => (C.addr a, C.face a)) := by
  constructor
  · intro a b hab
    exact C.faithful a b (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  · rintro ⟨x, y⟩
    obtain ⟨a⟩ := h
    rcases two_cases (C.addr a) x with hx | hx <;> rcases two_cases (C.face a) y with hy | hy
    · exact ⟨a, by simp [hx, hy]⟩
    · exact ⟨C.dual a, by simp [C.dual_fixes_addr, C.dual_moves_face, hx, hy]⟩
    · exact ⟨C.flex a, by simp [C.flex_moves_addr, C.flex_fixes_face, hx, hy]⟩
    · refine ⟨C.flex (C.dual a), ?_⟩
      simp only [C.flex_moves_addr, C.flex_fixes_face, C.dual_fixes_addr, C.dual_moves_face,
        Prod.mk.injEq]
      exact ⟨hx.symm, hy.symm⟩

/-- **F — SO THE CARRIER HAS EXACTLY FOUR ELEMENTS.** The four corners of the closure cycle are an
**output** of two registers carrying one binary each, not a cardinality put in by hand. -/
theorem card_is_four (C : RegisterTypedCycle A) [Fintype A] (h : Nonempty A) :
    Fintype.card A = 4 := by
  have hb := Fintype.card_congr (Equiv.ofBijective _ (coords_bijective C h))
  simpa using hb

/-- **F — no state is fixed by `flex`, `dual` or their product.** -/
theorem no_corner_is_a_weld (a : A) :
    C.flex a ≠ a ∧ C.dual a ≠ a ∧ twist C a ≠ a :=
  ⟨flex_ne C a, dual_ne C a, twist_ne C a⟩

/-- **F — the half-turns are determined by the coordinates**: two register-typed structures with the
same two coordinates have the same half-turns. -/
theorem cycle_is_unique (C' : RegisterTypedCycle A)
    (ha : ∀ x, C'.addr x = C.addr x) (hf : ∀ x, C'.face x = C.face x) (a : A) :
    C'.flex a = C.flex a ∧ C'.dual a = C.dual a := by
  constructor
  · refine C.faithful _ _ ?_ ?_
    · have e1 : C.addr (C'.flex a) = C'.addr (C'.flex a) := (ha _).symm
      rw [e1, C'.flex_moves_addr, ha, C.flex_moves_addr]
    · have e1 : C.face (C'.flex a) = C'.face (C'.flex a) := (hf _).symm
      rw [e1, C'.flex_fixes_face, hf, C.flex_fixes_face]
  · refine C.faithful _ _ ?_ ?_
    · have e1 : C.addr (C'.dual a) = C'.addr (C'.dual a) := (ha _).symm
      rw [e1, C'.dual_fixes_addr, ha, C.dual_fixes_addr]
    · have e1 : C.face (C'.dual a) = C'.face (C'.dual a) := (hf _).symm
      rw [e1, C'.dual_moves_face, hf, C.dual_moves_face]

/-- **F — the two half-turns are different maps**: one moves the address and the other keeps it. -/
theorem the_two_half_turns_cannot_be_one (a : A) : ¬ (C.flex = C.dual) := by
  intro h
  exact flex_ne_dual C a (by rw [h])

/-! ## §3 — re-exports -/

/-- **F (re-exported) — the isometric pair's mediator is not rational.** -/
theorem isometric_product_has_no_rational_square_root :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.mediation_forces_the_continuum.2

/-- **F (re-exported) — on the jitterbug corners, two binaries flipped by the dual and kept by the flex
differ by a constant.** -/
theorem no_second_binary
    (f g : RET.Convergence.JitterbugHalfSystolePassage.Corner → ZMod 2)
    (hf : (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = f c + 1) ∧
          (∀ c, f (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = f c))
    (hg : (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.dualOp c) = g c + 1) ∧
          (∀ c, g (RET.Convergence.JitterbugHalfSystolePassage.flexOp c) = g c))
    (c : RET.Convergence.JitterbugHalfSystolePassage.Corner) :
    f c - g c = f RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal
              - g RET.Convergence.JitterbugHalfSystolePassage.Corner.equilibriumPrimal :=
  RET.Convergence.BridgeIsTheSelfDualBody.no_second_binary f g hf hg c

/-- **F (re-exported) — the orientation character: `orient k = (−1)^k`.** -/
theorem half_turn_is_the_minimal_binary (k : ℕ) :
    RET.Convergence.OrientationBinaryAndSystoleDoubling.orient k = (-1 : ℤ) ^ k :=
  RET.Convergence.OrientationBinaryAndSystoleDoubling.orient_eq_neg_one_pow k

/-! ## §4 — the structure is inhabited -/

/-- The canonical register-typed structure: the two binaries themselves. Exhibited so that §2 is not
a theory about an empty class. -/
def canonical : RegisterTypedCycle (ZMod 2 × ZMod 2) where
  flex p := (p.1 + 1, p.2)
  dual p := (p.1, p.2 + 1)
  addr p := p.1
  face p := p.2
  flex_invol p := by
    obtain ⟨x, y⟩ := p
    have hx : (x + 1 + 1 : ZMod 2) = x := by revert x; decide
    show ((x + 1 + 1 : ZMod 2), y) = (x, y)
    rw [hx]
  dual_invol p := by
    obtain ⟨x, y⟩ := p
    have hy : (y + 1 + 1 : ZMod 2) = y := by revert y; decide
    show (x, (y + 1 + 1 : ZMod 2)) = (x, y)
    rw [hy]
  flex_moves_addr p := rfl
  flex_fixes_face p := rfl
  dual_fixes_addr p := rfl
  dual_moves_face p := rfl
  faithful a b h1 h2 := Prod.ext h1 h2

/-- **F — and it has four corners, as derived.** -/
theorem canonical_card : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide

/-- **F — its cycle closes.** -/
theorem canonical_cycle_closes (p : ZMod 2 × ZMod 2) :
    canonical.dual (canonical.flex (canonical.dual (canonical.flex p))) = p :=
  cycle_closes canonical p

/-! ## §5 — the cover: the cycle closes as a cycle and climbs -/

/-- The **radial half-turn on the cover**: half a systole in the scale coordinate, the isometric
coordinate untouched. -/
noncomputable def flexLift (z : ℂ) : ℂ := z + ((systole / 2 : ℝ) : ℂ)

/-- The **register half-turn on the cover**: one pitch in the isometric coordinate, the scale
coordinate untouched. -/
noncomputable def dualLift (z : ℂ) : ℂ := z + ((pitch : ℝ) : ℂ) * Complex.I

theorem flexLift_re (z : ℂ) : (flexLift z).re = z.re + systole / 2 := by simp [flexLift]

theorem flexLift_im (z : ℂ) : (flexLift z).im = z.im := by simp [flexLift]

theorem dualLift_re (z : ℂ) : (dualLift z).re = z.re := by simp [dualLift]

theorem dualLift_im (z : ℂ) : (dualLift z).im = z.im + pitch := by simp [dualLift]

/-- **F — the lifted half-turns commute exactly**, not merely up to the corner class. -/
theorem lifts_commute (z : ℂ) : dualLift (flexLift z) = flexLift (dualLift z) := by
  unfold flexLift dualLift; ring

/-- One traversal of the cycle, on the cover. -/
noncomputable def cycleLift (z : ℂ) : ℂ := dualLift (flexLift (dualLift (flexLift z)))

/-- **F — THE RADIAL GAIN. One traversal advances the scale coordinate by exactly one systole.**
The cycle does not return on the cover: the two half-systole steps compose. -/
theorem cycle_radial_gain (z : ℂ) : (cycleLift z).re = z.re + systole := by
  unfold cycleLift
  rw [dualLift_re, flexLift_re, dualLift_re, flexLift_re]
  ring

/-- **F — `exp systole = φ²`.** -/
theorem radial_gain_is_phi_squared : Real.exp systole = phi ^ 2 := by
  have h : systole = Real.log phi + Real.log phi := by
    show 2 * Real.log phi = Real.log phi + Real.log phi
    ring
  rw [h, Real.exp_add, Real.exp_log phi_pos]
  ring

/-- **F — THE ISOMETRIC RETURN. One traversal advances the isometric coordinate by two pitches** —
one full orientation period, so the register face returns exactly. -/
theorem cycle_isometric_gain (z : ℂ) : (cycleLift z).im = z.im + 2 * pitch := by
  unfold cycleLift
  rw [dualLift_im, flexLift_im, dualLift_im, flexLift_im]
  ring

/-- Two states share a **scale-address class** when they differ by a whole number of systoles. -/
def SameAddr (z w : ℂ) : Prop := ∃ n : ℤ, z.re - w.re = (n : ℝ) * systole

/-- Two states share a **register face** when they differ by a whole number of orientation periods.
-/
def SameFace (z w : ℂ) : Prop := ∃ n : ℤ, z.im - w.im = (n : ℝ) * (2 * pitch)

/-- Two states are at the same **corner** when both classes agree. -/
def SameCorner (z w : ℂ) : Prop := SameAddr z w ∧ SameFace z w

private theorem half_systole_not_a_period (n : ℤ) : systole / 2 ≠ (n : ℝ) * systole := by
  intro h
  have hz : (2 * (n : ℝ) - 1) * systole = 0 := by linear_combination (-2 : ℝ) * h
  rcases mul_eq_zero.mp hz with hc | hc
  · have hr : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast hr
    omega
  · exact systole_pos.ne' hc

private theorem pitch_not_a_face_period (n : ℤ) : pitch ≠ (n : ℝ) * (2 * pitch) := by
  intro h
  have hz : (2 * (n : ℝ) - 1) * pitch = 0 := by linear_combination (-1 : ℝ) * h
  rcases mul_eq_zero.mp hz with hc | hc
  · have hr : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have : (2 * n : ℤ) = 1 := by exact_mod_cast hr
    omega
  · exact pitch_pos.ne' hc

/-- **F — the radial half-turn changes the scale-address class.** Half a systole is not a whole
number of systoles, so the two presentations are genuinely two. -/
theorem flex_changes_addr (z : ℂ) : ¬ SameAddr (flexLift z) z := by
  rintro ⟨n, hn⟩
  rw [flexLift_re] at hn
  exact half_systole_not_a_period n (by linarith)

/-- **F — and preserves the register face.** -/
theorem flex_preserves_face (z : ℂ) : SameFace (flexLift z) z :=
  ⟨0, by rw [flexLift_im]; push_cast; ring⟩

/-- **F — the register half-turn changes the face class.** One pitch is half an orientation period.
-/
theorem dual_changes_face (z : ℂ) : ¬ SameFace (dualLift z) z := by
  rintro ⟨n, hn⟩
  rw [dualLift_im] at hn
  exact pitch_not_a_face_period n (by linarith)

/-- **F — and preserves the scale address.** -/
theorem dual_preserves_addr (z : ℂ) : SameAddr (dualLift z) z :=
  ⟨0, by rw [dualLift_re]; push_cast; ring⟩

/-- **F — THE CORNER RETURNS.** After one traversal both classes are restored: the cycle closes as a
cycle. Together with `cycle_radial_gain` this is the whole content — the counts return exactly and
the scale has advanced by one systole. -/
theorem cycle_returns_the_corner (z : ℂ) : SameCorner (cycleLift z) z :=
  ⟨⟨1, by rw [cycle_radial_gain]; push_cast; ring⟩,
   ⟨1, by rw [cycle_isometric_gain]; push_cast; ring⟩⟩

/-- **F — a single register does not close on the cover either.** Two radial half-turns restore the
scale-address class without ever changing the face, and two register half-turns the reverse: neither
reaches the corners the other does. -/
theorem single_register_does_not_close_on_the_cover (z : ℂ) :
    SameAddr (flexLift (flexLift z)) z ∧ SameFace (flexLift (flexLift z)) z ∧
    SameAddr (dualLift (dualLift z)) z ∧ SameFace (dualLift (dualLift z)) z ∧
    ¬ SameAddr (flexLift z) z ∧ ¬ SameFace (dualLift z) z := by
  refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨1, ?_⟩, flex_changes_addr z, dual_changes_face z⟩
  · rw [flexLift_re, flexLift_re]; push_cast; ring
  · rw [flexLift_im, flexLift_im]; push_cast; ring
  · rw [dualLift_re, dualLift_re]; push_cast; ring
  · rw [dualLift_im, dualLift_im]; push_cast; ring

/-- **F — the four corners are separated on the cover.** All six pairs, each by one of the two
classes: the four corners of §2 are realized as four genuinely distinct classes here. -/
theorem four_corners_separated_on_the_cover (z : ℂ) :
    ¬ SameAddr (flexLift z) z ∧
    ¬ SameFace (dualLift z) z ∧
    ¬ SameAddr (flexLift (dualLift z)) z ∧
    ¬ SameAddr (flexLift z) (dualLift z) ∧
    ¬ SameFace (flexLift z) (flexLift (dualLift z)) ∧
    ¬ SameAddr (dualLift z) (flexLift (dualLift z)) := by
  refine ⟨flex_changes_addr z, dual_changes_face z, ?_, ?_, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    rw [flexLift_re, dualLift_re] at hn
    exact half_systole_not_a_period n (by linarith)
  · rintro ⟨n, hn⟩
    rw [flexLift_re, dualLift_re] at hn
    exact half_systole_not_a_period n (by linarith)
  · rintro ⟨n, hn⟩
    rw [flexLift_im, flexLift_im, dualLift_im] at hn
    exact pitch_not_a_face_period (-n) (by push_cast; linarith)
  · rintro ⟨n, hn⟩
    rw [dualLift_re, flexLift_re, dualLift_re] at hn
    exact half_systole_not_a_period (-n) (by push_cast; linarith)

/-- **F — half a systole is not an integer multiple of the systole.** -/
theorem the_second_presentation_needs_the_continuum :
    ∀ n : ℤ, systole / 2 ≠ (n : ℝ) * systole :=
  half_systole_not_a_period

/-- **F (re-exported) — no rational number squares to `scaleAddress 0 · scaleAddress ½`.** -/
theorem mediation_forces_the_continuum :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) :=
  RET.Neuro.DeckLegsCarryTheTwoScopes.mediation_forces_the_continuum.2

/-! ## §6 — false variants, refuted -/

/-- **F — the register typing cannot be swapped.** A structure whose radial half-turn preserved the
scale address would make the same map both move and preserve it. -/
theorem refutes_swapped_typing (a : A) : ¬ (C.addr (C.flex a) = C.addr a) := by
  intro h
  rw [C.flex_moves_addr] at h
  exact succ_ne (C.addr a) h

/-- **F — nor can the register half-turn move the address.** -/
theorem refutes_dual_moves_addr (a : A) : ¬ (C.addr (C.dual a) = C.addr a + 1) := by
  intro h
  rw [C.dual_fixes_addr] at h
  exact succ_ne (C.addr a) h.symm

/-- **F — an inhabited finite carrier does not have three elements.** -/
theorem refutes_three_corners (C : RegisterTypedCycle A) [Fintype A] (h : Nonempty A) :
    Fintype.card A ≠ 3 := by
  rw [card_is_four C h]; decide

/-- **F — and the cycle is not the identity in fewer than four moves.** Two moves return only the
register they moved. -/
theorem refutes_two_move_closure (a : A) :
    C.flex (C.dual a) ≠ a ∧ C.dual (C.flex a) ≠ a := by
  refine ⟨twist_ne C a, ?_⟩
  rw [half_turns_commute]
  exact twist_ne C a

/-- **F — the cover's traversal is not a return.** The scale coordinate strictly increases, so the
cycle's closure is a statement about classes and never about the cover. -/
theorem refutes_cover_returns (z : ℂ) : (cycleLift z).re ≠ z.re := by
  rw [cycle_radial_gain]
  have := systole_pos
  linarith

/-! ## §6b — faithfulness is load-bearing, and the witness is exhibited

`half_turns_commute` and `cycle_is_unique` both run through `faithful`. That could have been
decoration — the typing might have forced commutation on its own. It does not, and the witness
below shows it: eight states carrying the same two binaries twice over, with a radial half-turn and
a register half-turn satisfying **every** typing axiom, faithfulness failing, and then commutation
failing and the cycle not closing.

So `faithful` is used by `half_turns_commute` and `cycle_closes`. -/

/-- A carrier with each coordinate pair realized twice — faithfulness fails. -/
def w8addr : Fin 8 → ZMod 2 := ![0, 1, 0, 1, 0, 1, 0, 1]

/-- Its register face, likewise doubled. -/
def w8face : Fin 8 → ZMod 2 := ![0, 0, 1, 1, 0, 0, 1, 1]

/-- A radial half-turn on it, correctly typed. -/
def w8flex : Fin 8 → Fin 8 := ![1, 0, 3, 2, 5, 4, 7, 6]

/-- A register half-turn on it, correctly typed — and twisted across the two copies. -/
def w8dual : Fin 8 → Fin 8 := ![2, 7, 0, 5, 6, 3, 4, 1]

/-- **F — FAITHFULNESS IS LOAD-BEARING.** Both maps are involutions, `w8flex` moves the scale
address and preserves the register face, `w8dual` preserves the address and moves the face — every
typing axiom holds. Faithfulness does not. And then the two half-turns **fail to commute** and the
four-move alternation **fails to close**.

So `half_turns_commute` and `cycle_closes` genuinely use the absence of a third coordinate; the
register typing alone does not deliver them. -/
theorem faithfulness_is_load_bearing :
    (∀ i, w8flex (w8flex i) = i) ∧
    (∀ i, w8dual (w8dual i) = i) ∧
    (∀ i, w8addr (w8flex i) = w8addr i + 1) ∧
    (∀ i, w8face (w8flex i) = w8face i) ∧
    (∀ i, w8addr (w8dual i) = w8addr i) ∧
    (∀ i, w8face (w8dual i) = w8face i + 1) ∧
    (∃ i j, i ≠ j ∧ w8addr i = w8addr j ∧ w8face i = w8face j) ∧
    (∃ i, w8dual (w8flex i) ≠ w8flex (w8dual i)) ∧
    (∃ i, w8dual (w8flex (w8dual (w8flex i))) ≠ i) := by decide

/-! ## §7 — capstone -/

/-- **F (capstone) — what every register-typed cycle has, and its cover.**

(i) The two half-turns commute; no state is fixed by `flex`, `dual` or their product; the four-move
alternation closes.
(ii) Each half-turn is an involution and the two differ at every state; every state is one of the four
corners of any state.
(iii) On the cover one traversal advances the real coordinate by one systole, with `exp systole = φ²`,
and the imaginary coordinate by two pitches; the corner class returns; `flexLift` changes the address
class and `dualLift` the face class. -/
theorem closure_cycle_is_forced :
    (∀ a : A, C.dual (C.flex a) = C.flex (C.dual a)) ∧
    (∀ a : A, C.flex a ≠ a ∧ C.dual a ≠ a ∧ twist C a ≠ a) ∧
    (∀ a : A, C.dual (C.flex (C.dual (C.flex a))) = a) ∧
    (∀ a : A, C.flex (C.flex a) = a ∧ C.dual (C.dual a) = a ∧ C.flex a ≠ C.dual a) ∧
    (∀ a b : A, b = a ∨ b = C.flex a ∨ b = C.dual a ∨ b = twist C a) ∧
    (∀ z : ℂ, (cycleLift z).re = z.re + systole) ∧
    Real.exp systole = phi ^ 2 ∧
    (∀ z : ℂ, (cycleLift z).im = z.im + 2 * pitch) ∧
    (∀ z : ℂ, SameCorner (cycleLift z) z) ∧
    (∀ z : ℂ, ¬ SameAddr (flexLift z) z ∧ ¬ SameFace (dualLift z) z) :=
  ⟨half_turns_commute C, no_corner_is_a_weld C, cycle_closes C,
   single_register_does_not_close C, four_corners_exhaust C,
   cycle_radial_gain, radial_gain_is_phi_squared, cycle_isometric_gain,
   cycle_returns_the_corner,
   fun z => ⟨flex_changes_addr z, dual_changes_face z⟩⟩

/-! ## Axiom footprint -/

#print axioms flex_ne
#print axioms dual_ne
#print axioms flex_ne_dual
#print axioms half_turns_commute
#print axioms twist_invol
#print axioms twist_ne
#print axioms cycle_closes
#print axioms single_register_does_not_close
#print axioms flex_orbit_misses_the_dual
#print axioms four_corners_distinct
#print axioms four_corners_exhaust
#print axioms coords_bijective
#print axioms card_is_four
#print axioms no_corner_is_a_weld
#print axioms cycle_is_unique
#print axioms the_two_half_turns_cannot_be_one
#print axioms isometric_product_has_no_rational_square_root
#print axioms no_second_binary
#print axioms half_turn_is_the_minimal_binary
#print axioms canonical_card
#print axioms canonical_cycle_closes
#print axioms lifts_commute
#print axioms cycle_radial_gain
#print axioms radial_gain_is_phi_squared
#print axioms cycle_isometric_gain
#print axioms flex_changes_addr
#print axioms flex_preserves_face
#print axioms dual_changes_face
#print axioms dual_preserves_addr
#print axioms cycle_returns_the_corner
#print axioms single_register_does_not_close_on_the_cover
#print axioms four_corners_separated_on_the_cover
#print axioms the_second_presentation_needs_the_continuum
#print axioms mediation_forces_the_continuum
#print axioms refutes_swapped_typing
#print axioms refutes_dual_moves_addr
#print axioms refutes_three_corners
#print axioms refutes_two_move_closure
#print axioms refutes_cover_returns
#print axioms faithfulness_is_load_bearing
#print axioms closure_cycle_is_forced

end RET.Neuro.ClosureCycleIsForcedAtEveryLevel
