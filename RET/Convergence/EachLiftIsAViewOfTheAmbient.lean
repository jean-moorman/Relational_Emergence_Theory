/-
Copyright (c) 2026 RET program. GPL-3.0.

# EachLiftIsAViewOfTheAmbient — read by the addresses of their steps, through the one product-respecting
  reading on the depth-2 cells that fixes the depth-2 addresses and keeps the four steps apart, the
  base and the three lifts of the doubling land on the ambient and the three views: the base on the
  ambient, the first lift on the forward leg's view, the second on the return leg's view, the third on
  the bridge; the lifts' new units and the views' positions square to `−1`, the base's unit and the
  ambient's position to `+1`; the first two lifts' new units are the forward and return views'
  positions, and at the third the bridge's position is the composite closing depth 2 while the third
  lift's new unit opens depth 3, their product being the weight-three unit the reading sends to the
  ambient

## §1 — the steps' addresses are the levels' new units

`stepAddr` sends each element of the four-element tower to an address at depth 3: the base to the null
address, the lift at doubling depth `k ≥ 1` to the singleton imaginary at the `k`-th doubling. As a
number (first doubling the lowest bit) the address is `0` at depth `0` and `2^(k−1)` at depth `k`, and its
weight is `0` or `1` (`stepAddr_is_the_depth`). The unit at each step address is the real unit at the
base and, at each lift, that lift's own new unit `⟨0, 1⟩` carried into depth 3 as an old half
(`the_steps_are_the_new_units`); these are `e1`, `e2`, `eL` (`TrinaryIsTheDepthTwoBitAddress.the_steps_are_the_singletons`).
Each new unit squares to minus the unit at its own level, and the base's to the unit
(`the_new_units_square_to_minus_one`).

## §2 — addresses combine bitwise under the product

The product of two depth-3 address units is, up to sign, the unit at the bitwise sum of the addresses
(`the_product_adds_the_addresses`). The depth-3 units at the addresses with top bit `false` are the
depth-2 units carried as an old half (`the_window_is_depth_two`).

## §3 — the depth-2 reading

`depthTwoReading (b₂, b₁, b₀) = (b₁ xor b₂, b₀ xor b₂)`. It respects the bitwise sum
(`the_reading_respects_the_product`), fixes the depth-2 addresses (`the_reading_fixes_depth_two`), and
sends exactly the null and the weight-three address to the null cell (`the_reading_forgets_the_triple`).
On the four step addresses it is a bijection onto the four cells (`the_steps_read_apart`). It is the
only map with these properties: a map on the depth-3 addresses that respects the bitwise sum, fixes the
depth-2 addresses and keeps the four steps apart is `depthTwoReading` (`the_reading_is_forced`).

## §4 — the levels land on the vertices

`liftView` sends the base to `A`, the first lift to `D`, the second to `S`, the third to `B`. Each lands on
the vertex whose cell is the reading of its step (`liftView_reads_the_steps`), and `liftView` is the only
map doing so (`liftView_is_forced`); it is a bijection (`liftView_bijective`), and it lands on the
ambient exactly at depth `0` (`lands_on_the_ambient_iff_depth_zero`). Any injective map sending the base
to `A`, the first lift to `D` and the second to `S` sends the third to `B`
(`the_third_lift_lands_on_the_bridge`).

## §5 — what the landing keeps

The unit at a level's step squares to minus the unit exactly when the position of the vertex it lands on
squares to minus the unit, and both hold exactly at positive depth (`the_quarter_turn_is_kept`). At the
base and the first two lifts the step's unit is the landing vertex's position carried as an old half
(`the_first_two_lifts_are_their_views_positions`). At the third lift they differ: the bridge's position
is the product of the forward and return views' positions, of weight `2`; the third lift's new unit has
weight `1`; the third lift's new unit times the bridge's position is minus the weight-three unit, which the
reading sends to the null cell; as numbers, the bridge's address is the sum of the first two step
addresses, `3 = hopfStem 2`, and the third step's is one more, `4 = doublingDim 2`
(`the_third_lift_meets_the_bridge_at_the_seam`). The three steps' associator is non-zero
(`TrinaryIsTheDepthTwoBitAddress.generation_is_the_three_way_product_of_the_steps`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheGranularCouplingCarriesTheLegsOnTheirPositions
import RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle
import RET.Convergence.HopfTowerIsTheDoublingDepth
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.EachLiftIsAViewOfTheAmbient

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
open RET.Foundations.GroundedRoutes.Correspondences.HopfTowerWithAmbient (HopfTowerElement)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Convergence.HopfStemFromDoublingDepth (hopfStem doublingDim)
open RET.Convergence.TrinaryIsTheDepthTwoBitAddress (addrOf addr3 wt)
open RET.Convergence.TheTrinaryIsTheMinimalBinaryAtTheTwoEnds (ends Cell ends_bijective)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (kH oneH negOneH)

/-! ## §1 — the steps' addresses are the levels' new units -/

/-- A depth-3 address `(b₂, b₁, b₀)`: `b₀` is the first doubling's bit. -/
abbrev Addr3 := Bool × Bool × Bool

/-- The unit at a depth-3 address. -/
def unitAt (p : Addr3) : OO := addr3 p.1 p.2.1 p.2.2

/-- The **step address** of a tower element: the null address at the base, the singleton imaginary at
the `k`-th doubling for the lift at depth `k`. -/
def stepAddr : HopfTowerElement → Addr3
  | .iota => (false, false, false)
  | .eta => (false, false, true)
  | .nu => (false, true, false)
  | .sigma => (true, false, false)

/-- The number an address reads as, the first doubling's bit lowest. -/
def addrNum (p : Addr3) : ℕ :=
  4 * (if p.1 then 1 else 0) + 2 * (if p.2.1 then 1 else 0) + (if p.2.2 then 1 else 0)

/-- **F — THE STEP ADDRESS IS THE DEPTH'S SINGLETON**: as a number it is `0` at depth `0` and
`2^(k−1)` at depth `k`, and its weight is `0` at depth `0` and `1` above. -/
theorem stepAddr_is_the_depth :
    ∀ k : HopfTowerElement,
      addrNum (stepAddr k) =
          (if RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0 then 0
            else 2 ^ (RET.Convergence.HopfTowerIsTheDoublingDepth.depth k - 1)) ∧
        wt (stepAddr k) =
          (if RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0 then 0 else 1) := by
  decide

/-- **F — THE UNIT AT EACH STEP ADDRESS IS THAT LEVEL'S NEW UNIT**: the real unit at the base; at each
lift the new unit `⟨0, 1⟩` of its own doubling, carried into depth 3 as an old half. These are `e1`,
`e2`, `eL`. -/
theorem the_steps_are_the_new_units :
    unitAt (stepAddr .iota) = (⟨⟨⟨1, 0⟩, 0⟩, 0⟩ : OO) ∧
    unitAt (stepAddr .eta) = (⟨⟨(⟨0, 1⟩ : CC), 0⟩, 0⟩ : OO) ∧
    unitAt (stepAddr .nu) = (⟨(⟨0, ⟨1, 0⟩⟩ : HH), 0⟩ : OO) ∧
    unitAt (stepAddr .sigma) = (⟨0, ⟨⟨1, 0⟩, 0⟩⟩ : OO) ∧
    unitAt (stepAddr .eta) = e1 ∧ unitAt (stepAddr .nu) = e2 ∧ unitAt (stepAddr .sigma) = eL := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — each lift's new unit squares to minus the unit at its own level, and the base's unit to the
unit.** -/
theorem the_new_units_square_to_minus_one :
    (⟨0, 1⟩ : CC) * ⟨0, 1⟩ = ⟨-1, 0⟩ ∧
    (⟨0, ⟨1, 0⟩⟩ : HH) * ⟨0, ⟨1, 0⟩⟩ = ⟨⟨-1, 0⟩, 0⟩ ∧
    (⟨0, ⟨⟨1, 0⟩, 0⟩⟩ : OO) * ⟨0, ⟨⟨1, 0⟩, 0⟩⟩ = ⟨⟨⟨-1, 0⟩, 0⟩, 0⟩ ∧
    (1 : ℤ) * 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §2 — addresses combine bitwise under the product -/

/-- The bitwise sum of two depth-3 addresses. -/
def xor3 (a b : Addr3) : Addr3 := (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2 b.2.2)

/-- The bitwise sum of two cells. -/
def xor2 (a b : Cell) : Cell := (xor a.1 b.1, xor a.2 b.2)

/-- **F — THE PRODUCT ADDS THE ADDRESSES**: the product of two address units is, up to sign, the unit
at the bitwise sum. -/
theorem the_product_adds_the_addresses :
    ∀ a b : Addr3, unitAt a * unitAt b = unitAt (xor3 a b) ∨
      unitAt a * unitAt b = -unitAt (xor3 a b) := by
  decide

/-- **F — the depth-3 units with top bit `false` are the depth-2 units carried as an old half.** -/
theorem the_window_is_depth_two : ∀ c : Cell, unitAt (false, c.1, c.2) = ⟨addrOf c, 0⟩ := by
  decide

/-! ## §3 — the depth-2 reading -/

/-- The **depth-2 reading** of a depth-3 address: `(b₁ xor b₂, b₀ xor b₂)`. -/
def depthTwoReading (p : Addr3) : Cell := (xor p.2.1 p.1, xor p.2.2 p.1)

/-- **F — the reading respects the bitwise sum, so the product up to sign.** -/
theorem the_reading_respects_the_product :
    ∀ a b : Addr3, depthTwoReading (xor3 a b) = xor2 (depthTwoReading a) (depthTwoReading b) := by
  decide

/-- **F — the reading fixes the depth-2 addresses.** -/
theorem the_reading_fixes_depth_two : ∀ c : Cell, depthTwoReading (false, c.1, c.2) = c := by
  decide

/-- **F — THE READING SENDS EXACTLY THE NULL AND THE WEIGHT-THREE ADDRESS TO THE NULL CELL.** -/
theorem the_reading_forgets_the_triple :
    ∀ p : Addr3, depthTwoReading p = (false, false) ↔ (p = (false, false, false) ∨ wt p = 3) := by
  decide

/-- **F — ON THE FOUR STEPS THE READING IS A BIJECTION ONTO THE FOUR CELLS.** -/
theorem the_steps_read_apart : Function.Bijective (fun k => depthTwoReading (stepAddr k)) := by
  decide

/-- **F — THE READING IS FORCED.** A map on the depth-3 addresses that respects the bitwise sum, fixes
the depth-2 addresses and keeps the four steps apart is the depth-2 reading. -/
theorem the_reading_is_forced (F : Addr3 → Cell)
    (hF : ∀ a b : Addr3, F (xor3 a b) = xor2 (F a) (F b))
    (hfix : ∀ c : Cell, F (false, c.1, c.2) = c)
    (hinj : Function.Injective (fun k => F (stepAddr k))) :
    F = depthTwoReading := by
  have h0 : F (false, false, false) = (false, false) := hfix (false, false)
  have h1 : F (false, false, true) = (false, true) := hfix (false, true)
  have h2 : F (false, true, false) = (true, false) := hfix (true, false)
  have hq : F (true, false, false) = (true, true) := by
    rcases hF3 : F (true, false, false) with ⟨p, q⟩
    cases p <;> cases q
    · exact absurd (hinj (a₁ := .sigma) (a₂ := .iota) (by simp only [stepAddr]; rw [hF3, h0]))
        (by decide)
    · exact absurd (hinj (a₁ := .sigma) (a₂ := .eta) (by simp only [stepAddr]; rw [hF3, h1]))
        (by decide)
    · exact absurd (hinj (a₁ := .sigma) (a₂ := .nu) (by simp only [stepAddr]; rw [hF3, h2]))
        (by decide)
    · rfl
  funext p
  obtain ⟨b₂, b₁, b₀⟩ := p
  cases b₂
  · rw [hfix (b₁, b₀)]
    exact (the_reading_fixes_depth_two (b₁, b₀)).symm
  · have hsplit : ((true, b₁, b₀) : Addr3) = xor3 (true, false, false) (false, b₁, b₀) := by
      cases b₁ <;> cases b₀ <;> rfl
    rw [hsplit, hF, hq, hfix (b₁, b₀)]
    cases b₁ <;> cases b₀ <;> rfl

/-! ## §4 — the levels land on the vertices -/

/-- The vertex each tower element lands on. -/
def liftView : HopfTowerElement → Vertex
  | .iota => .A
  | .eta => .D
  | .nu => .S
  | .sigma => .B

/-- **F — EACH LEVEL LANDS ON THE VERTEX WHOSE CELL IS THE READING OF ITS STEP.** -/
theorem liftView_reads_the_steps :
    ∀ k : HopfTowerElement, ends (liftView k) = depthTwoReading (stepAddr k) := by
  decide

/-- **F — and it is the only map that does.** -/
theorem liftView_is_forced (f : HopfTowerElement → Vertex)
    (hf : ∀ k, ends (f k) = depthTwoReading (stepAddr k)) : f = liftView :=
  funext fun k => ends_bijective.1 ((hf k).trans (liftView_reads_the_steps k).symm)

/-- **F — the landing is a bijection.** -/
theorem liftView_bijective : Function.Bijective liftView := by decide

/-- **F — A LEVEL LANDS ON THE AMBIENT EXACTLY AT DEPTH `0`.** -/
theorem lands_on_the_ambient_iff_depth_zero :
    ∀ k : HopfTowerElement,
      liftView k = Vertex.A ↔ RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0 := by
  decide

/-- **F — THE THIRD LIFT IS FORCED ONTO THE BRIDGE**: an injective map sending the base to `A`, the first
lift to `D` and the second to `S` sends the third to `B`. -/
theorem the_third_lift_lands_on_the_bridge (f : HopfTowerElement → Vertex)
    (hf : Function.Injective f) (hA : f .iota = .A) (hD : f .eta = .D) (hS : f .nu = .S) :
    f .sigma = .B := by
  rcases h : f .sigma with _ | _ | _ | _
  · exact absurd (hf (h.trans hD.symm)) (by decide)
  · rfl
  · exact absurd (hf (h.trans hS.symm)) (by decide)
  · exact absurd (hf (h.trans hA.symm)) (by decide)

/-! ## §5 — what the landing keeps -/

/-- **F — THE QUARTER-TURN IS KEPT.** The unit at a level's step squares to minus the unit exactly when
the position of the vertex it lands on does, and both hold exactly at positive depth. -/
theorem the_quarter_turn_is_kept :
    ∀ k : HopfTowerElement,
      (unitAt (stepAddr k) * unitAt (stepAddr k) = -unitAt (stepAddr .iota) ↔
        addrOf (ends (liftView k)) * addrOf (ends (liftView k)) = negOneH) ∧
      (addrOf (ends (liftView k)) * addrOf (ends (liftView k)) = negOneH ↔
        RET.Convergence.HopfTowerIsTheDoublingDepth.depth k ≠ 0) := by
  decide

/-- **F — at the base and the first two lifts the step's unit is the landing vertex's position, carried
as an old half.** -/
theorem the_first_two_lifts_are_their_views_positions :
    unitAt (stepAddr .iota) = ⟨addrOf (ends (liftView .iota)), 0⟩ ∧
    unitAt (stepAddr .eta) = ⟨addrOf (ends (liftView .eta)), 0⟩ ∧
    unitAt (stepAddr .nu) = ⟨addrOf (ends (liftView .nu)), 0⟩ ∧
    addrOf (ends (liftView .iota)) = oneH ∧ addrOf (ends (liftView .eta)) = iH ∧
    addrOf (ends (liftView .nu)) = jH := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — AT THE THIRD LIFT THE TWO MEET AT THE SEAM.** The third lift's new unit is not the bridge's
position; the bridge's position is the product of the forward and return views' positions, of weight
`2`, while the third lift's new unit has weight `1`; the new unit times the bridge's position is minus the
weight-three unit, which the reading sends to the null cell; as numbers the bridge's address is the sum
of the first two step addresses, `hopfStem 2`, and the third step's is one more, `doublingDim 2`. -/
theorem the_third_lift_meets_the_bridge_at_the_seam :
    unitAt (stepAddr .sigma) ≠ ⟨addrOf (ends (liftView .sigma)), 0⟩ ∧
    addrOf (ends (liftView .sigma)) =
      addrOf (ends (liftView .eta)) * addrOf (ends (liftView .nu)) ∧
    addrOf (ends (liftView .sigma)) = kH ∧
    wt (false, true, true) = 2 ∧ wt (stepAddr .sigma) = 1 ∧
    unitAt (false, true, true) = ⟨addrOf (ends (liftView .sigma)), 0⟩ ∧
    unitAt (stepAddr .sigma) * unitAt (false, true, true) = -unitAt (true, true, true) ∧
    depthTwoReading (true, true, true) = (false, false) ∧
    addrNum (false, true, true) = addrNum (stepAddr .eta) + addrNum (stepAddr .nu) ∧
    addrNum (stepAddr .sigma) = addrNum (false, true, true) + 1 ∧
    addrNum (false, true, true) = hopfStem 2 ∧ addrNum (stepAddr .sigma) = doublingDim 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## §6 — capstone -/

/-- **F (capstone) — each lift is a view of the ambient.**
(i) The step address of a tower element is the null address at the base and the singleton at the `k`-th
doubling for the lift at depth `k`; its unit is the real unit at the base and the lift's own new unit
`⟨0, 1⟩` carried into depth 3; each new unit squares to minus its level's unit; on every doubled carrier
a lift whose new unit composed with its reversal is the unit squares the new unit to minus the unit; no
ordered field and no integer hosts an element squaring to `−1`.
(ii) The product of two address units is, up to sign, the unit at the bitwise sum.
(iii) The depth-2 reading respects the bitwise sum, fixes the depth-2 addresses, forgets exactly the
null and the weight-three address, and is a bijection from the four steps onto the four cells; it is
the only map with these three properties.
(iv) The base lands on `A`, the first lift on `D`, the second on `S`, the third on `B`, each on the vertex
whose cell is its step's reading; this landing is the only such map, it is a bijection, and it lands on
the ambient exactly at depth `0`; an injective map agreeing with it at the base and the first two lifts
agrees with it at the third.
(v) The step's unit squares to minus the unit exactly when the landing vertex's position does, exactly at
positive depth; the views' positions square to `−1` and the ambient's does not.
(vi) At the base and the first two lifts the step's unit is the landing vertex's position; at the third,
the bridge's position is the product of the other two views' positions, the third lift's new unit times
it is minus the weight-three unit, and the bridge's address plus one is the third step's address. -/
theorem each_lift_is_a_view_of_the_ambient :
    (∀ k : HopfTowerElement,
      addrNum (stepAddr k) =
          (if RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0 then 0
            else 2 ^ (RET.Convergence.HopfTowerIsTheDoublingDepth.depth k - 1)) ∧
        wt (stepAddr k) =
          (if RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0 then 0 else 1)) ∧
    (unitAt (stepAddr .eta) = e1 ∧ unitAt (stepAddr .nu) = e2 ∧ unitAt (stepAddr .sigma) = eL) ∧
    ((⟨0, 1⟩ : CC) * ⟨0, 1⟩ = ⟨-1, 0⟩ ∧
      (⟨0, ⟨1, 0⟩⟩ : HH) * ⟨0, ⟨1, 0⟩⟩ = ⟨⟨-1, 0⟩, 0⟩ ∧
      (⟨0, ⟨⟨1, 0⟩, 0⟩⟩ : OO) * ⟨0, ⟨⟨1, 0⟩, 0⟩⟩ = ⟨⟨⟨-1, 0⟩, 0⟩, 0⟩) ∧
    (∀ {A : Type} [NonUnitalNonAssocRing A] [StarConj A] (one : A) (mul : CD A → CD A → CD A),
      (∀ x y z, mul x (y + z) = mul x y + mul x z) →
      mul ⟨0, one⟩ (StarConj.conj (⟨0, one⟩ : CD A)) = ⟨one, 0⟩ →
      mul ⟨0, one⟩ ⟨0, one⟩ = ⟨-one, 0⟩) ∧
    ((∀ (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F], ¬ ∃ x : F, x ^ 2 = -1) ∧
      (∀ x : ℤ, x * x ≠ -1)) ∧
    (∀ a b : Addr3, unitAt a * unitAt b = unitAt (xor3 a b) ∨
      unitAt a * unitAt b = -unitAt (xor3 a b)) ∧
    (∀ a b : Addr3, depthTwoReading (xor3 a b) = xor2 (depthTwoReading a) (depthTwoReading b)) ∧
    (∀ c : Cell, depthTwoReading (false, c.1, c.2) = c) ∧
    (∀ p : Addr3, depthTwoReading p = (false, false) ↔ (p = (false, false, false) ∨ wt p = 3)) ∧
    Function.Bijective (fun k => depthTwoReading (stepAddr k)) ∧
    (∀ F : Addr3 → Cell, (∀ a b : Addr3, F (xor3 a b) = xor2 (F a) (F b)) →
      (∀ c : Cell, F (false, c.1, c.2) = c) → Function.Injective (fun k => F (stepAddr k)) →
      F = depthTwoReading) ∧
    (∀ k : HopfTowerElement, ends (liftView k) = depthTwoReading (stepAddr k)) ∧
    (∀ f : HopfTowerElement → Vertex, (∀ k, ends (f k) = depthTwoReading (stepAddr k)) →
      f = liftView) ∧
    Function.Bijective liftView ∧
    (∀ k : HopfTowerElement,
      liftView k = Vertex.A ↔ RET.Convergence.HopfTowerIsTheDoublingDepth.depth k = 0) ∧
    (∀ f : HopfTowerElement → Vertex, Function.Injective f → f .iota = .A → f .eta = .D →
      f .nu = .S → f .sigma = .B) ∧
    (∀ k : HopfTowerElement,
      (unitAt (stepAddr k) * unitAt (stepAddr k) = -unitAt (stepAddr .iota) ↔
        addrOf (ends (liftView k)) * addrOf (ends (liftView k)) = negOneH) ∧
      (addrOf (ends (liftView k)) * addrOf (ends (liftView k)) = negOneH ↔
        RET.Convergence.HopfTowerIsTheDoublingDepth.depth k ≠ 0)) ∧
    (unitAt (stepAddr .iota) = ⟨addrOf (ends (liftView .iota)), 0⟩ ∧
      unitAt (stepAddr .eta) = ⟨addrOf (ends (liftView .eta)), 0⟩ ∧
      unitAt (stepAddr .nu) = ⟨addrOf (ends (liftView .nu)), 0⟩) ∧
    (unitAt (stepAddr .sigma) ≠ ⟨addrOf (ends (liftView .sigma)), 0⟩ ∧
      addrOf (ends (liftView .sigma)) =
        addrOf (ends (liftView .eta)) * addrOf (ends (liftView .nu)) ∧
      unitAt (stepAddr .sigma) * unitAt (false, true, true) = -unitAt (true, true, true) ∧
      addrNum (stepAddr .sigma) = addrNum (false, true, true) + 1) :=
  ⟨stepAddr_is_the_depth,
   ⟨the_steps_are_the_new_units.2.2.2.2.1, the_steps_are_the_new_units.2.2.2.2.2.1,
    the_steps_are_the_new_units.2.2.2.2.2.2⟩,
   ⟨the_new_units_square_to_minus_one.1, the_new_units_square_to_minus_one.2.1,
    the_new_units_square_to_minus_one.2.2.1⟩,
   fun one mul hadd hlift =>
     RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle.lift_forces_half_turn one mul
       hadd hlift,
   RET.Convergence.TheLiftsRegisterOnTheCoverAndTheBaseOnTheCircle.the_base_hosts_no_quarter_turn,
   the_product_adds_the_addresses, the_reading_respects_the_product, the_reading_fixes_depth_two,
   the_reading_forgets_the_triple, the_steps_read_apart,
   fun F hF hfix hinj => the_reading_is_forced F hF hfix hinj,
   liftView_reads_the_steps, liftView_is_forced, liftView_bijective,
   lands_on_the_ambient_iff_depth_zero, the_third_lift_lands_on_the_bridge,
   the_quarter_turn_is_kept,
   ⟨the_first_two_lifts_are_their_views_positions.1,
    the_first_two_lifts_are_their_views_positions.2.1,
    the_first_two_lifts_are_their_views_positions.2.2.1⟩,
   ⟨the_third_lift_meets_the_bridge_at_the_seam.1,
    the_third_lift_meets_the_bridge_at_the_seam.2.1,
    the_third_lift_meets_the_bridge_at_the_seam.2.2.2.2.2.2.1,
    the_third_lift_meets_the_bridge_at_the_seam.2.2.2.2.2.2.2.2.2.1⟩⟩

/-! ## Axiom footprint -/

#print axioms stepAddr_is_the_depth
#print axioms the_steps_are_the_new_units
#print axioms the_new_units_square_to_minus_one
#print axioms the_product_adds_the_addresses
#print axioms the_window_is_depth_two
#print axioms the_reading_respects_the_product
#print axioms the_reading_fixes_depth_two
#print axioms the_reading_forgets_the_triple
#print axioms the_steps_read_apart
#print axioms the_reading_is_forced
#print axioms liftView_reads_the_steps
#print axioms liftView_is_forced
#print axioms liftView_bijective
#print axioms lands_on_the_ambient_iff_depth_zero
#print axioms the_third_lift_lands_on_the_bridge
#print axioms the_quarter_turn_is_kept
#print axioms the_first_two_lifts_are_their_views_positions
#print axioms the_third_lift_meets_the_bridge_at_the_seam
#print axioms each_lift_is_a_view_of_the_ambient

end RET.Convergence.EachLiftIsAViewOfTheAmbient
