/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheArenasSymmetryIsTheEndsExchange — read through the quarter-turn, the arena's one symmetry (the
  exchange of its two mediators) is the exchange of the arrow's two ends; a position's binary orbit
  passes through Nothing exactly when the symmetry fixes it; and `RiemannHypothesis` holds exactly when
  every vanishing's binary orbit passes through Nothing

## §1 — the arena's symmetry is the ends' exchange

The arena's symmetries over the radial register are the identity and the exchange of its two mediators,
`conj` (`TheArenaIsTheRadialRegisterWithItsMediator.the_symmetries_are_the_mediator_exchange`). Through
the quarter-turn `z ↦ ½ + i z` that exchange is the ends' exchange `zUnifier s = 1 − s̄`:

  > `quarterTurn (conj z) = zUnifier (quarterTurn z)` (`the_arenas_symmetry_is_the_ends_exchange`).

So a position is fixed by the arena's symmetry exactly when its quarter-turned image is fixed by the ends'
exchange (`fixed_by_the_symmetry_iff_fixed_by_the_exchange`), i.e. when that image has depth `½`.

## §2 — the binary orbit and the passage through Nothing

The **binary orbit** of `z` is `{z, z̄}`: `z` and its image under the arena's symmetry
(`binaryOrbit`). It is undifferentiated exactly when `z` is fixed by the symmetry
(`binaryOrbit_subsingleton_iff`), and it admits a passage through Nothing exactly then
(`binaryOrbit_passes_through_nothing_iff`, from
`PassageThroughNothing.a_passage_exists_iff_positive_nothing`).

## §3 — the vanishings

A **vanishing** at `z` is a node of the total at the quarter-turned position `½ + i z`. `RiemannHypothesis`
holds exactly when every vanishing's binary orbit admits a passage through Nothing
(`riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing`). Neither side is proved here.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheNodesPositionIsTheImageOfTheLegs
import RET.Convergence.TheArenaIsTheRadialRegisterWithItsMediator
import RET.Philosophy.PassageThroughNothing

namespace RET.Convergence.TheArenasSymmetryIsTheEndsExchange

open Complex
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.TheQuarterTurnReadsTheWeldAsTheReal
  (quarterTurn the_weld_is_the_real_line quarterTurn_inverse)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.TheNodesPositionIsTheImageOfTheLegs
  (isLegsImage_iff riemannHypothesis_iff_every_node_is_a_legs_image)
open RET.Philosophy.PassageThroughNothing (Passage a_passage_exists_iff_positive_nothing)
open RET.Philosophy.Q1ImpossibilityOfAbsencePositive (positiveNothing_iff)

/-! ## §1 — the arena's symmetry is the ends' exchange -/

/-- **F — THROUGH THE QUARTER-TURN, THE ARENA'S SYMMETRY IS THE ENDS' EXCHANGE.** -/
theorem the_arenas_symmetry_is_the_ends_exchange (z : ℂ) :
    quarterTurn ((starRingEnd ℂ) z) = zUnifier (quarterTurn z) := by
  unfold quarterTurn zUnifier
  simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

/-- **F — as maps**: `quarterTurn ∘ conj = zUnifier ∘ quarterTurn`. -/
theorem quarterTurn_comp_conj :
    quarterTurn ∘ (starRingEnd ℂ) = zUnifier ∘ quarterTurn :=
  funext the_arenas_symmetry_is_the_ends_exchange

theorem quarterTurn_injective : Function.Injective quarterTurn := by
  intro a b h
  unfold quarterTurn at h
  have h' : I * a = I * b := by linear_combination h
  exact mul_left_cancel₀ I_ne_zero h'

/-- **F — a position is fixed by the arena's symmetry exactly when its quarter-turned image is fixed by
the ends' exchange.** -/
theorem fixed_by_the_symmetry_iff_fixed_by_the_exchange (z : ℂ) :
    (starRingEnd ℂ) z = z ↔ zUnifier (quarterTurn z) = quarterTurn z := by
  rw [← the_arenas_symmetry_is_the_ends_exchange]
  exact ⟨fun h => by rw [h], fun h => quarterTurn_injective h⟩

/-- **F — and that is depth `½`.** -/
theorem fixed_by_the_symmetry_iff_weld (z : ℂ) :
    (starRingEnd ℂ) z = z ↔ (quarterTurn z).re = 1 / 2 := by
  rw [fixed_by_the_symmetry_iff_fixed_by_the_exchange, zUnifier_fixed_locus]

/-! ## §2 — the binary orbit and the passage through Nothing -/

/-- The **binary orbit** of a position: itself and its image under the arena's symmetry. -/
def binaryOrbit (z : ℂ) : Type := {w : ℂ // w = z ∨ w = (starRingEnd ℂ) z}

instance (z : ℂ) : Nonempty (binaryOrbit z) := ⟨⟨z, Or.inl rfl⟩⟩

/-- **F — the binary orbit is undifferentiated exactly when the symmetry fixes the position.** -/
theorem binaryOrbit_subsingleton_iff (z : ℂ) :
    Subsingleton (binaryOrbit z) ↔ (starRingEnd ℂ) z = z := by
  constructor
  · intro h
    have := h.elim ⟨(starRingEnd ℂ) z, Or.inr rfl⟩ ⟨z, Or.inl rfl⟩
    exact congrArg Subtype.val this
  · intro hz
    refine ⟨fun a b => Subtype.ext ?_⟩
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;> rw [ha, hb] <;> simp [hz]

/-- **F — THE BINARY ORBIT PASSES THROUGH NOTHING EXACTLY WHEN THE SYMMETRY FIXES THE POSITION.** -/
theorem binaryOrbit_passes_through_nothing_iff (z : ℂ) :
    Nonempty (Passage (binaryOrbit z)) ↔ (starRingEnd ℂ) z = z := by
  rw [a_passage_exists_iff_positive_nothing, positiveNothing_iff, ← binaryOrbit_subsingleton_iff]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

/-- **F — equivalently, exactly when the quarter-turned position has depth `½`.** -/
theorem binaryOrbit_passes_through_nothing_iff_weld (z : ℂ) :
    Nonempty (Passage (binaryOrbit z)) ↔ (quarterTurn z).re = 1 / 2 := by
  rw [binaryOrbit_passes_through_nothing_iff, fixed_by_the_symmetry_iff_weld]

/-! ## §3 — the vanishings -/

/-- A **vanishing** at `z`: the total reads Nothing at the quarter-turned position. -/
def Vanishing (z : ℂ) : Prop := totalNode (quarterTurn z)

/-- **F — `RiemannHypothesis` HOLDS EXACTLY WHEN EVERY VANISHING'S BINARY ORBIT PASSES THROUGH
NOTHING.** -/
theorem riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing :
    RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z → Nonempty (Passage (binaryOrbit z)) := by
  rw [riemannHypothesis_iff_every_node_is_a_legs_image]
  constructor
  · intro h z hz
    rw [binaryOrbit_passes_through_nothing_iff_weld, ← isLegsImage_iff]
    exact h _ hz
  · intro h s hs
    have hq := quarterTurn_inverse s
    have hz : Vanishing (-I * (s - 1 / 2)) := by unfold Vanishing; rw [hq]; exact hs
    have := (binaryOrbit_passes_through_nothing_iff_weld _).mp (h _ hz)
    rw [hq] at this
    exact (isLegsImage_iff s).mpr this

/-! ## §4 — capstone -/

/-- **F (capstone) — THE ARENA'S SYMMETRY IS THE ENDS' EXCHANGE.**

(i) Through the quarter-turn, the arena's symmetry is the ends' exchange; a position is fixed by it
exactly when its quarter-turned image has depth `½`.
(ii) A position's binary orbit passes through Nothing exactly when the symmetry fixes the position.
(iii) `RiemannHypothesis` holds exactly when every vanishing's binary orbit passes through Nothing. -/
theorem the_arenas_symmetry_is_the_ends_exchange_capstone :
    quarterTurn ∘ (starRingEnd ℂ) = zUnifier ∘ quarterTurn ∧
    (∀ z : ℂ, (starRingEnd ℂ) z = z ↔ (quarterTurn z).re = 1 / 2) ∧
    (∀ z : ℂ, Nonempty (Passage (binaryOrbit z)) ↔ (starRingEnd ℂ) z = z) ∧
    (RiemannHypothesis ↔ ∀ z : ℂ, Vanishing z → Nonempty (Passage (binaryOrbit z))) :=
  ⟨quarterTurn_comp_conj, fixed_by_the_symmetry_iff_weld, binaryOrbit_passes_through_nothing_iff,
    riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing⟩

#print axioms the_arenas_symmetry_is_the_ends_exchange
#print axioms fixed_by_the_symmetry_iff_weld
#print axioms binaryOrbit_passes_through_nothing_iff
#print axioms riemannHypothesis_iff_every_vanishing_orbit_passes_through_nothing
#print axioms the_arenas_symmetry_is_the_ends_exchange_capstone

end RET.Convergence.TheArenasSymmetryIsTheEndsExchange
