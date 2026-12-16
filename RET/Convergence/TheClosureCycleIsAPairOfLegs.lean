/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheClosureCycleIsAPairOfLegs — the register-typed closure cycle is a pair of legs, each half-turn the
  leg reversal on one of them: the first is the carry's step on the leg of the rung, the second the leg
  switch; on the arena a translation by half a rung keeps the isometric coordinate and one by a deck
  generator keeps the radial one, and at the corners they are the two half-turns; and
  every register-typed cycle is this one by exactly one coordinate-preserving equivalence

## The cycle

`legCycle : RegisterTypedCycle (Leg × Leg)`. A state is the leg of the rung a stage lies on and the leg
presenting it. `flex` reverses the first, `dual` the second, and `addr`, `face` are their bits, the
degree of the leg's end mod two (`legBit`: the source's `0`, the sink's `1`, `legBit_forward_back`).
Every field of `RegisterTypedCycle` is a theorem about it, and each half-turn acts on its leg by the only
map of the legs fixing none (`legCycle_half_turns_are_the_reversal`).

The leg of the rung is on the radial register: on the depth ruler each leg is half a rung
(`TheLegsForceTheDoubling`), and the scale faces are the legs (`TheScaleFacesAreTheLegs`).

## Three presentations, built independently, and their agreement

* **The carry at depth one** (`TheCarryAndTheGluingAreForced`). A stage's leg is the half of its rung it
  lies in (`stageLeg`), its bit is the cell (`legBit_stageLeg`), and the carry's step reverses it
  (`stageLeg_next`), so `flex` is the carry's step (`flex_is_the_carry_step`), and so is every advance
  meeting `ForcedAdvance` (`flex_is_every_forced_advance`). Two steps advance the rung by one and return
  the cell (`two_steps_carry_one_rung`). Under any carry keeping the carrier and passing the sink end to
  the source end, the leg departing from the stage's leg's arrival is `flex`'s (`flex_is_the_successor`).
* **The jitterbug corners** (`TheCornersAreTheLegPresentations`). A corner's legs are its pole's leg of
  the rung and its presenting leg (`cornerLegs`); the jitterbug's flex is `flex` and its dual `dual`
  (`cornerLegs_flexOp`, `cornerLegs_dualOp`), bijectively (`cornerLegs_bijective`), and the jitterbug
  address is `0` on the forward leg and `½` on the return leg (`addr_reads_the_stage_leg`).
* **The arena** (`ArenaIsTheTwoRegisterLattice`). The rung and the deck generator are independent, so
  coordinates in them are unique (`coord_unique`). The hypothesis `δ + δ = rungGen` puts `δ` at half
  the rung, and `δ + δ = windGen + windGen` puts it at the deck generator (`radial_half_step_coord`,
  `isometric_step_coord`); so a translation by the first keeps the isometric coordinate and one by the
  second keeps the radial coordinate (`each_half_turn_keeps_the_other_register`). That each half-turn is
  a translation along one generator is the hypothesis, not derived here. Read at the parities of a point's
  half-rungs and windings (`cornerOf`), they are `flex` and `dual` (`cornerOf_radial`,
  `cornerOf_isometric`).

## Uniqueness

Every register-typed cycle on an inhabited carrier is `legCycle` by exactly one equivalence preserving
`addr` and `face`, and that equivalence carries its half-turns to `flex` and `dual`
(`every_cycle_is_the_leg_cycle`; `canonical_is_the_leg_cycle`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Neuro.ClosureCycleIsForcedAtEveryLevel
import RET.Convergence.TheCornersAreTheLegPresentations
import RET.Convergence.TheCarryAndTheGluingAreForced
import RET.Convergence.ArenaIsTheTwoRegisterLattice

namespace RET.Convergence.TheClosureCycleIsAPairOfLegs

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary
  (Leg End Leg.reverse_involutive Leg.reverse_ne_self successor_unique_of_carry legStructure
   legStructure_predicate_iff)
open RET.Philosophy.PriorityFromInitiality (Source Sink)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (RegisterTypedCycle twist half_turns_commute cycle_closes no_corner_is_a_weld four_corners_exhaust
   card_is_four coords_bijective canonical)
open RET.Convergence.TheCarryAndTheGluingAreForced
  (Stage next next_of_lt next_of_not_lt bedrockAt ForcedAdvance the_advance_is_the_carry)
open RET.Convergence.JitterbugHalfSystolePassage (Corner flexOp dualOp)
open RET.Convergence.TheCornersAreTheLegPresentations
  (Pole otherPole cornerLeg cornerPole cornerLeg_flexOp cornerPole_flexOp cornerLeg_dualOp
   cornerPole_dualOp corners_are_pole_and_leg addr_is_the_pole)
open RET.Convergence.TheLegsForceTheDoubling (legSwap legSwap_eq_reverse)

/-! ## §1 — the bit a leg carries: the degree of its end -/

/-- The degree of an end of the arrow: the source's and the sink's. -/
def endDegree : End → ℕ
  | .source => Fintype.card Source.{0}
  | .sink => Fintype.card Sink.{0}

/-- **The bit a leg carries**: the degree of its end, read mod two. -/
def legBit (l : Leg) : ZMod 2 := (endDegree l.site.1 : ZMod 2)

/-- **F — the forward leg carries the source's degree, `0`; the return leg the sink's, `1`.** -/
theorem legBit_forward_back : legBit .forward = 0 ∧ legBit .back = 1 := by
  refine ⟨?_, ?_⟩
  · show ((Fintype.card Source.{0} : ℕ) : ZMod 2) = 0
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.source_degree]; rfl
  · show ((Fintype.card Sink.{0} : ℕ) : ZMod 2) = 1
    rw [RET.Philosophy.MinimalityIsTheArrowsTwoEnds.sink_degree]; rfl

/-- **F — the bit is `1` exactly where the legs' distinction holds** (the leg's end is inhabited). -/
theorem legBit_eq_one_iff (l : Leg) : legBit l = 1 ↔ legStructure.predicate l := by
  rw [legStructure_predicate_iff]
  cases l
  · rw [legBit_forward_back.1]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rw [legBit_forward_back.2]; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **F — the reversal moves the bit.** -/
theorem legBit_reverse (l : Leg) : legBit l.reverse = legBit l + 1 := by
  obtain ⟨h0, h1⟩ := legBit_forward_back
  cases l
  · rw [show Leg.forward.reverse = Leg.back from rfl, h0, h1]; rfl
  · rw [show Leg.back.reverse = Leg.forward from rfl, h0, h1]; rfl

/-- **F — the bit separates the legs.** -/
theorem legBit_injective : Function.Injective legBit := by
  obtain ⟨h0, h1⟩ := legBit_forward_back
  intro a b h
  cases a <;> cases b
  · rfl
  · rw [h0, h1] at h; exact absurd h (by decide)
  · rw [h0, h1] at h; exact absurd h (by decide)
  · rfl

/-- **F — and every bit is a leg's.** -/
theorem legBit_surjective : Function.Surjective legBit := by
  intro x
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · exact ⟨.forward, legBit_forward_back.1⟩
  · exact ⟨.back, legBit_forward_back.2⟩

/-- The legs and their bits, as an equivalence. -/
noncomputable def legBitEquiv : Leg ≃ ZMod 2 :=
  Equiv.ofBijective legBit ⟨legBit_injective, legBit_surjective⟩

/-! ## §2 — the cycle: a pair of legs, each half-turn the reversal of one -/

/-- **The closure cycle on a pair of legs**: the stage's leg (on the radial register) and the presenting
leg. `flex` reverses the first and `dual` the second; `addr` and `face` are their bits. -/
def legCycle : RegisterTypedCycle (Leg × Leg) where
  flex x := (x.1.reverse, x.2)
  dual x := (x.1, x.2.reverse)
  addr x := legBit x.1
  face x := legBit x.2
  flex_invol x := Prod.ext (Leg.reverse_involutive x.1) rfl
  dual_invol x := Prod.ext rfl (Leg.reverse_involutive x.2)
  flex_moves_addr x := legBit_reverse x.1
  flex_fixes_face _ := rfl
  dual_fixes_addr _ := rfl
  dual_moves_face x := legBit_reverse x.2
  faithful _ _ h1 h2 := Prod.ext (legBit_injective h1) (legBit_injective h2)

/-- **F — each half-turn acts on its leg by the only map of the legs fixing none**
(`TheTwoLegsAreTheMinimalBinary.fixedPointFree_is_reverse`). -/
theorem legCycle_half_turns_are_the_reversal (f : Leg → Leg) (hf : ∀ l, f l ≠ l) (x : Leg × Leg) :
    legCycle.flex x = (f x.1, x.2) ∧ legCycle.dual x = (x.1, f x.2) := by
  rw [RET.Philosophy.TheTwoLegsAreTheMinimalBinary.fixedPointFree_is_reverse f hf]
  exact ⟨rfl, rfl⟩

/-! ## §3 — `flex` is the carry's step at depth one -/

/-- The leg of the rung a depth-one stage lies on, under the convention that the first half (cell `0`)
is the forward leg and the second the return leg. -/
def stageLeg (s : Stage 1) : Leg := if s.cell = 0 then .forward else .back

/-- **F — the stage's leg carries its cell.** -/
theorem legBit_stageLeg (s : Stage 1) : legBit (stageLeg s) = (s.cell : ZMod 2) := by
  have hs : s.cell < 2 := by simpa using s.lt
  unfold stageLeg
  rcases (show s.cell = 0 ∨ s.cell = 1 by omega) with h | h
  · rw [if_pos h, h, legBit_forward_back.1]; rfl
  · rw [if_neg (by omega), h, legBit_forward_back.2]; rfl

/-- **F — THE CARRY'S STEP REVERSES THE STAGE'S LEG.** -/
theorem stageLeg_next (s : Stage 1) : stageLeg (next s) = (stageLeg s).reverse := by
  have hs : s.cell < 2 := by simpa using s.lt
  rcases (show s.cell = 0 ∨ s.cell = 1 by omega) with h | h
  · rw [next_of_lt s (by rw [h]; norm_num)]
    simp [stageLeg, h]
  · rw [next_of_not_lt s (by rw [h]; norm_num)]
    simp [stageLeg, h, bedrockAt]

/-- **F — so `flex` is the carry's step**, read on the stage's leg. -/
theorem flex_is_the_carry_step (s : Stage 1) (m : Leg) :
    legCycle.flex (stageLeg s, m) = (stageLeg (next s), m) := by
  rw [stageLeg_next]; rfl

/-- **F — and the same holds for every advance meeting `ForcedAdvance`**, which is the carry. -/
theorem flex_is_every_forced_advance {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ForcedAdvance E adv) (s : Stage 1)
    (m : Leg) : ∃ t, adv 1 s = some (Sum.inl t) ∧ legCycle.flex (stageLeg s, m) = (stageLeg t, m) :=
  ⟨next s, the_advance_is_the_carry h 1 s, flex_is_the_carry_step s m⟩

/-- **F — two carry steps advance the rung by one and return the cell.** -/
theorem two_steps_carry_one_rung (s : Stage 1) :
    (next (next s)).rung = s.rung + 1 ∧ (next (next s)).cell = s.cell := by
  have hs : s.cell < 2 := by simpa using s.lt
  rcases (show s.cell = 0 ∨ s.cell = 1 by omega) with h | h
  · rw [next_of_lt s (by rw [h]; norm_num)]
    rw [next_of_not_lt _ (by simp [h])]
    simp [bedrockAt, h]
  · rw [next_of_not_lt s (by rw [h]; norm_num)]
    rw [next_of_lt _ (by simp [bedrockAt])]
    simp [bedrockAt, h]

/-! ## §4 — `flex` is the successor under any carry -/

/-- **F — under a carry that keeps the carrier and passes the sink end to the source end, a leg
departing from the carried arrival of the stage's leg is the stage's leg after `flex`.** -/
theorem flex_is_the_successor (c : Option End → Option End) (hc_carrier : c none = none)
    (hc_sink : c (some .sink) = some .source) (x : Leg × Leg) (l' : Leg)
    (h : l'.departure = c x.1.arrival) : legCycle.flex x = (l', x.2) := by
  rw [successor_unique_of_carry c hc_carrier hc_sink x.1 l' h]; rfl

/-! ## §5 — the jitterbug corners are this cycle -/

/-- The leg of the rung a pole sits on, under the convention matching `stageLeg`: Nothing (address `0`)
on the forward leg, the spectral pole on the return leg. -/
def poleLeg : Pole → Leg
  | .nothing => .forward
  | .spectral => .back

/-- A corner's two legs: its pole's leg of the rung, and its presenting leg. -/
def cornerLegs (c : Corner) : Leg × Leg := (poleLeg (cornerPole c), cornerLeg c)

/-- **F — the jitterbug's flex is `flex`.** -/
theorem cornerLegs_flexOp (c : Corner) : cornerLegs (flexOp c) = legCycle.flex (cornerLegs c) := by
  unfold cornerLegs
  rw [cornerLeg_flexOp, cornerPole_flexOp]
  refine Prod.ext ?_ rfl
  cases h : cornerPole c <;> rfl

/-- **F — the jitterbug's dual is `dual`.** -/
theorem cornerLegs_dualOp (c : Corner) : cornerLegs (dualOp c) = legCycle.dual (cornerLegs c) := by
  unfold cornerLegs
  rw [cornerLeg_dualOp, cornerPole_dualOp, legSwap_eq_reverse]
  rfl

/-- **F — the corners are the pairs of legs.** -/
theorem cornerLegs_bijective : Function.Bijective cornerLegs := by
  have hp : Function.Bijective poleLeg := by
    constructor
    · intro p q h; cases p <;> cases q <;> first | rfl | exact absurd h (by decide)
    · intro l; cases l
      · exact ⟨.nothing, rfl⟩
      · exact ⟨.spectral, rfl⟩
  exact (hp.prodMap Function.bijective_id).comp corners_are_pole_and_leg

/-- **F — the jitterbug address is `0` where the stage's leg is the forward leg and `½` where it is the return leg.** -/
theorem addr_reads_the_stage_leg (c : Corner) :
    RET.Convergence.ClosureCycleIsRegisterTyped.addr c =
      if (cornerLegs c).1 = .forward then 0 else 1 / 2 := by
  rw [addr_is_the_pole]
  unfold cornerLegs
  cases cornerPole c
  · rfl
  · simp [poleLeg]


/-! ## §5b — on the arena, translations along one generator

The arena is the two registers' lattice (`ArenaIsTheTwoRegisterLattice`): the rung `rungGen` and the
deck generator `windGen` are independent, so every point has unique coordinates in them. A translation
by half a rung keeps the isometric coordinate, one by a deck generator keeps the radial coordinate, and
read at the corners they are `flex` and `dual`. The hypotheses place each translation along one
generator. -/

open RET.Convergence.ArenaIsTheTwoRegisterLattice
  (rungGen windGen coord coord_add coord_rungGen coord_windGen coord_reconstructs
   generators_are_independent)

/-- **F — coordinates are unique**: a point written in the two quanta has those coordinates
(`generators_are_independent`). -/
theorem coord_unique (a b : ℝ) (z : ℂ) (h : a • rungGen + b • windGen = z) : coord z = (a, b) := by
  have hz := coord_reconstructs z
  have key : (a - (coord z).1) • rungGen + (b - (coord z).2) • windGen = 0 := by
    rw [sub_smul, sub_smul]
    have e1 : ((coord z).1 : ℝ) • rungGen = ((coord z).1 : ℂ) * rungGen := Complex.real_smul
    have e2 : ((coord z).2 : ℝ) • windGen = ((coord z).2 : ℂ) * windGen := Complex.real_smul
    rw [e1, e2]
    linear_combination h - hz
  obtain ⟨h1, h2⟩ := generators_are_independent _ _ key
  exact Prod.ext (by linarith) (by linarith)

/-- **F — a translation whose square is one rung moves only the radial coordinate, by half.** -/
theorem radial_half_step_coord {δ : ℂ} (h : δ + δ = rungGen) : coord δ = (1 / 2, 0) := by
  apply coord_unique
  have : (1 / 2 : ℝ) • rungGen + (0 : ℝ) • windGen = (1 / 2 : ℂ) * (δ + δ) := by
    rw [h, Complex.real_smul, zero_smul, add_zero]; push_cast; ring
  rw [this]; ring

/-- **F — a translation whose square is two deck generators moves only the isometric coordinate, by
one.** -/
theorem isometric_step_coord {δ : ℂ} (h : δ + δ = windGen + windGen) : coord δ = (0, 1) := by
  apply coord_unique
  have hδ : δ = windGen := by
    have : (2 : ℂ) * δ = 2 * windGen := by rw [two_mul, two_mul]; exact h
    exact mul_left_cancel₀ two_ne_zero this
  rw [hδ, zero_smul, zero_add, one_smul]

/-- **F — a translation by half a rung keeps the isometric coordinate, and one by a deck generator keeps
the radial coordinate.** -/
theorem each_half_turn_keeps_the_other_register {δr δi : ℂ} (hr : δr + δr = rungGen)
    (hi : δi + δi = windGen + windGen) (z : ℂ) :
    (coord (z + δr)).2 = (coord z).2 ∧ (coord (z + δr)).1 = (coord z).1 + 1 / 2 ∧
    (coord (z + δi)).1 = (coord z).1 ∧ (coord (z + δi)).2 = (coord z).2 + 1 := by
  obtain ⟨a1, a2⟩ := coord_add z δr
  obtain ⟨b1, b2⟩ := coord_add z δi
  rw [radial_half_step_coord hr] at a1 a2
  rw [isometric_step_coord hi] at b1 b2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all

/-- The leg of a parity: even counts on the forward leg, odd on the return leg. -/
def parityLeg (n : ℤ) : Leg := if Even n then .forward else .back

theorem parityLeg_add_one (n : ℤ) : parityLeg (n + 1) = (parityLeg n).reverse := by
  unfold parityLeg
  by_cases h : Even n
  · rw [if_pos h, if_neg (Int.even_add_one.not.mpr (not_not.mpr h))]; rfl
  · rw [if_neg h, if_pos (Int.even_add_one.mpr h)]; rfl

/-- **The corner a point of the arena lies at**: the parity of its half-rungs and of its windings. -/
noncomputable def cornerOf (z : ℂ) : Leg × Leg :=
  (parityLeg ⌊2 * (coord z).1⌋, parityLeg ⌊(coord z).2⌋)

/-- **F — the radial half-turn on the arena is `flex` on the corners.** -/
theorem cornerOf_radial {δ : ℂ} (h : δ + δ = rungGen) (z : ℂ) :
    cornerOf (z + δ) = legCycle.flex (cornerOf z) := by
  obtain ⟨a1, a2⟩ := coord_add z δ
  rw [radial_half_step_coord h] at a1 a2
  simp only at a1 a2
  unfold cornerOf
  rw [a1, a2, add_zero, show 2 * ((coord z).1 + 1 / 2) = 2 * (coord z).1 + 1 by ring,
    Int.floor_add_one, parityLeg_add_one]
  rfl

/-- **F — the isometric step on the arena is `dual` on the corners.** -/
theorem cornerOf_isometric {δ : ℂ} (h : δ + δ = windGen + windGen) (z : ℂ) :
    cornerOf (z + δ) = legCycle.dual (cornerOf z) := by
  obtain ⟨a1, a2⟩ := coord_add z δ
  rw [isometric_step_coord h] at a1 a2
  simp only at a1 a2
  unfold cornerOf
  rw [a1, a2, add_zero, Int.floor_add_one, parityLeg_add_one]
  rfl

/-! ## §6 — every register-typed cycle is this one -/

/-- The coordinate reading of a register-typed cycle in the legs. -/
noncomputable def toLegs {A : Type} (C : RegisterTypedCycle A) (a : A) : Leg × Leg :=
  (legBitEquiv.symm (C.addr a), legBitEquiv.symm (C.face a))

theorem legBit_symm (x : ZMod 2) : legBit (legBitEquiv.symm x) = x :=
  legBitEquiv.apply_symm_apply x

theorem toLegs_coords {A : Type} (C : RegisterTypedCycle A) (a : A) :
    legCycle.addr (toLegs C a) = C.addr a ∧ legCycle.face (toLegs C a) = C.face a :=
  ⟨legBit_symm _, legBit_symm _⟩

theorem toLegs_bijective {A : Type} (C : RegisterTypedCycle A) (h : Nonempty A) :
    Function.Bijective (toLegs C) := by
  have e2 : Function.Bijective (fun p : ZMod 2 × ZMod 2 => (legBitEquiv.symm p.1, legBitEquiv.symm p.2)) :=
    (legBitEquiv.symm.bijective.prodMap legBitEquiv.symm.bijective)
  exact e2.comp (coords_bijective C h)

/-- **F — the coordinate reading carries each half-turn to the leg cycle's.** -/
theorem toLegs_intertwines {A : Type} (C : RegisterTypedCycle A) (a : A) :
    toLegs C (C.flex a) = legCycle.flex (toLegs C a) ∧
    toLegs C (C.dual a) = legCycle.dual (toLegs C a) := by
  constructor
  · refine legCycle.faithful _ _ ?_ ?_
    · rw [(toLegs_coords C _).1, C.flex_moves_addr, legCycle.flex_moves_addr, (toLegs_coords C a).1]
    · rw [(toLegs_coords C _).2, C.flex_fixes_face, legCycle.flex_fixes_face, (toLegs_coords C a).2]
  · refine legCycle.faithful _ _ ?_ ?_
    · rw [(toLegs_coords C _).1, C.dual_fixes_addr, legCycle.dual_fixes_addr, (toLegs_coords C a).1]
    · rw [(toLegs_coords C _).2, C.dual_moves_face, legCycle.dual_moves_face, (toLegs_coords C a).2]

/-- **F — EVERY REGISTER-TYPED CYCLE IS THE LEG CYCLE**, by exactly one equivalence preserving the two
coordinates; that equivalence carries the half-turns to the leg reversals. -/
theorem every_cycle_is_the_leg_cycle {A : Type} (C : RegisterTypedCycle A) (h : Nonempty A) :
    ∃! e : A ≃ Leg × Leg,
      (∀ a, legCycle.addr (e a) = C.addr a ∧ legCycle.face (e a) = C.face a) ∧
      (∀ a, e (C.flex a) = legCycle.flex (e a) ∧ e (C.dual a) = legCycle.dual (e a)) := by
  refine ⟨Equiv.ofBijective _ (toLegs_bijective C h), ⟨fun a => toLegs_coords C a,
    fun a => toLegs_intertwines C a⟩, ?_⟩
  rintro e ⟨he, -⟩
  ext a
  · exact congrArg Prod.fst (legCycle.faithful _ _ ((he a).1.trans (toLegs_coords C a).1.symm)
      ((he a).2.trans (toLegs_coords C a).2.symm))
  · exact congrArg Prod.snd (legCycle.faithful _ _ ((he a).1.trans (toLegs_coords C a).1.symm)
      ((he a).2.trans (toLegs_coords C a).2.symm))

/-- **F — in particular the bare two binaries are the leg cycle.** -/
theorem canonical_is_the_leg_cycle :
    ∃! e : (ZMod 2 × ZMod 2) ≃ Leg × Leg,
      (∀ a, legCycle.addr (e a) = canonical.addr a ∧ legCycle.face (e a) = canonical.face a) ∧
      (∀ a, e (canonical.flex a) = legCycle.flex (e a) ∧
        e (canonical.dual a) = legCycle.dual (e a)) :=
  every_cycle_is_the_leg_cycle canonical ⟨(0, 0)⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the closure cycle is a pair of legs.**

(i) On pairs of legs, `flex` reversing the first and `dual` the second form a register-typed cycle;
each acts on its leg by the only map of the legs fixing none.
(ii) `flex` is the carry's step at depth one, read on the stage's leg, and two carry steps advance the
rung by one and return the cell; it is the successor under every carry keeping the carrier and passing
the sink end to the source end.
(iii) The jitterbug corners are its states: the jitterbug's flex is `flex`, its dual `dual`, and the
corners are the pairs of legs bijectively.
(iv) On the arena a translation by half a rung keeps the isometric coordinate and one by a deck
generator keeps the radial coordinate; at the corners they are `flex` and `dual`.
(v) Its half-turns commute, the four-move alternation closes, no state is fixed by any move, and its
carrier has four elements.
(vi) Every register-typed cycle on an inhabited carrier is it, by exactly one coordinate-preserving
equivalence, which carries the half-turns to `flex` and `dual`. -/
theorem the_closure_cycle_is_a_pair_of_legs :
    (∀ x : Leg × Leg, legCycle.flex x = (x.1.reverse, x.2) ∧ legCycle.dual x = (x.1, x.2.reverse)) ∧
    (∀ (f : Leg → Leg), (∀ l, f l ≠ l) → ∀ x, legCycle.flex x = (f x.1, x.2) ∧
      legCycle.dual x = (x.1, f x.2)) ∧
    (∀ (s : Stage 1) (m : Leg), legCycle.flex (stageLeg s, m) = (stageLeg (next s), m)) ∧
    (∀ s : Stage 1, (next (next s)).rung = s.rung + 1 ∧ (next (next s)).cell = s.cell) ∧
    (∀ (c : Option End → Option End), c none = none → c (some .sink) = some .source →
      ∀ (x : Leg × Leg) (l' : Leg), l'.departure = c x.1.arrival → legCycle.flex x = (l', x.2)) ∧
    (∀ c : Corner, cornerLegs (flexOp c) = legCycle.flex (cornerLegs c) ∧
      cornerLegs (dualOp c) = legCycle.dual (cornerLegs c)) ∧
    Function.Bijective cornerLegs ∧
    (∀ δr δi : ℂ, δr + δr = rungGen → δi + δi = windGen + windGen → ∀ z : ℂ,
      (coord (z + δr)).2 = (coord z).2 ∧ (coord (z + δi)).1 = (coord z).1 ∧
      cornerOf (z + δr) = legCycle.flex (cornerOf z) ∧
      cornerOf (z + δi) = legCycle.dual (cornerOf z)) ∧
    (∀ x, legCycle.dual (legCycle.flex x) = legCycle.flex (legCycle.dual x)) ∧
    (∀ x, legCycle.dual (legCycle.flex (legCycle.dual (legCycle.flex x))) = x) ∧
    (∀ x, legCycle.flex x ≠ x ∧ legCycle.dual x ≠ x ∧ twist legCycle x ≠ x) ∧
    Fintype.card (Leg × Leg) = 4 ∧
    (∀ {A : Type} (C : RegisterTypedCycle A), Nonempty A →
      ∃! e : A ≃ Leg × Leg,
        (∀ a, legCycle.addr (e a) = C.addr a ∧ legCycle.face (e a) = C.face a) ∧
        (∀ a, e (C.flex a) = legCycle.flex (e a) ∧ e (C.dual a) = legCycle.dual (e a))) :=
  ⟨fun _ => ⟨rfl, rfl⟩, legCycle_half_turns_are_the_reversal, flex_is_the_carry_step,
   two_steps_carry_one_rung, fun c h1 h2 x l' h => flex_is_the_successor c h1 h2 x l' h,
   fun c => ⟨cornerLegs_flexOp c, cornerLegs_dualOp c⟩, cornerLegs_bijective,
   fun _ _ hr hi z => ⟨(each_half_turn_keeps_the_other_register hr hi z).1,
     (each_half_turn_keeps_the_other_register hr hi z).2.2.1, cornerOf_radial hr z,
     cornerOf_isometric hi z⟩,
   half_turns_commute legCycle, cycle_closes legCycle, no_corner_is_a_weld legCycle,
   card_is_four legCycle ⟨(.forward, .forward)⟩,
   fun C h => every_cycle_is_the_leg_cycle C h⟩

#print axioms legBit_reverse
#print axioms legCycle
#print axioms stageLeg_next
#print axioms flex_is_the_carry_step
#print axioms two_steps_carry_one_rung
#print axioms flex_is_the_successor
#print axioms cornerLegs_flexOp
#print axioms cornerLegs_dualOp
#print axioms cornerLegs_bijective
#print axioms addr_reads_the_stage_leg
#print axioms coord_unique
#print axioms each_half_turn_keeps_the_other_register
#print axioms cornerOf_radial
#print axioms cornerOf_isometric
#print axioms every_cycle_is_the_leg_cycle
#print axioms canonical_is_the_leg_cycle
#print axioms the_closure_cycle_is_a_pair_of_legs

end RET.Convergence.TheClosureCycleIsAPairOfLegs
