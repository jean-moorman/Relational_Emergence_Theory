/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.PresentationExchangeAtEveryModulus — the exchange of a span `[0, m]`, its identification,
  its half-turn and its two presentation classes, at an arbitrary modulus `m`; at modulus one the
  exchange is the ends' exchange `σ ↦ 1 − σ`, fixed exactly at `½`, and integer counts identified at
  modulus `m` are exactly those `DrivenUnit.ClearAt m` relates

`WeldSetIsTheFixedLocus` builds the radial exchange `radialSwap D = base − D` at the one modulus
`base`, derives its fixed locus under the identification modulo `base`, and splits that locus into the
**ground** and **antipodal** presentations, exchanged by the half-turn `D ↦ D + base/2`. This module
builds the same objects at an arbitrary modulus `m` and recovers the `base` case definitionally
(`recovers_the_shipped_exchange`, `recovers_the_shipped_identification`,
`recovers_the_shipped_presentations`).

**At every modulus.** `swapAt m D := m − D` is an involution (`swapAt_involutive`) and on the closed axis
the pure reflection (`closed_exchange_is_reflection`); its closed fixed set is the half-modulus lattice,
split into the two presentation classes (`closed_fixed_iff_presentation`, `presentations_split`),
exchanged by `halfTurnAt m` (`halfTurnAt_ground_to_antipodal`, `halfTurnAt_antipodal_to_ground`). On the
open axis neither generator is half-turn shaped, for opposite reasons: `swapAt m` is an involution with
a fixed point at `m/2` (`swapAt_has_a_fixed_point`), `halfTurnAt m` is fixed-point-free and an involution
only modulo the closure (`halfTurnAt_fixed_point_free`, `halfTurnAt_not_involutive`,
`halfTurnAt_involutive_mod`; assembled as `neither_generator_has_the_shape_on_the_open_axis`).

**At modulus one.** Among moduli that count closures, the modulus whose carry pattern on the rungs is derived is one
rung
(`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`). There `swapAt 1` is the ends'
exchange `feScale` (`swapAt_one_is_the_ends_exchange`), and its fixed point on the open axis is `½`
(`swapAt_one_fixed_iff_half`).

**Counts.** On integer counts the identification at modulus `m` is `DrivenUnit.ClearAt m`
(`clearAt_iff_gccIdentifiedAt`).

No domain term occurs in any statement.
-/

import RET.Neuro.WeldSetIsTheFixedLocus
import RET.Neuro.DrivenUnit
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Neuro.TheCycleIsNotCarriedAtThePoles
import RET.Neuro.NoCouplingFaceIsAHalfTurn
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.PresentationExchangeAtEveryModulus

open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three)
open RET.Neuro.TheCycleIsNotCarriedAtThePoles
  (IsHalfTurnShaped not_half_turn_shaped_of_fixed_point)
open RET.Neuro.NoCouplingFaceIsAHalfTurn (not_half_turn_shaped_of_not_involutive)

/-! ## §1 — the identification, the exchange and the half-turn, at an arbitrary modulus -/

/-- The **GCC identification at modulus `m`**: two depths are the same content when they differ by
whole periods. `WeldSetIsTheFixedLocus.GCCIdentified` is the `m = base` case. -/
def GCCIdentifiedAt (m D D' : ℝ) : Prop := ∃ n : ℤ, D - D' = m * (n : ℝ)

/-- The **radial exchange at modulus `m`**: the reflection through the endpoints `0` and `m`. -/
def swapAt (m D : ℝ) : ℝ := m - D

/-- The **half-turn at modulus `m`**: advance by half a period. -/
noncomputable def halfTurnAt (m D : ℝ) : ℝ := D + m / 2

theorem gccIdentifiedAt_refl (m D : ℝ) : GCCIdentifiedAt m D D := ⟨0, by simp⟩

theorem gccIdentifiedAt_symm {m D D' : ℝ} : GCCIdentifiedAt m D D' → GCCIdentifiedAt m D' D :=
  fun ⟨n, h⟩ => ⟨-n, by push_cast; linarith⟩

/-- **F — the exchange swaps the endpoints, at every modulus.** -/
theorem swapAt_swaps_endpoints (m : ℝ) : swapAt m 0 = m ∧ swapAt m m = 0 := by
  constructor <;> · unfold swapAt; ring

/-- **F — and it is an involution, exactly.** -/
theorem swapAt_involutive (m D : ℝ) : swapAt m (swapAt m D) = D := by unfold swapAt; ring

/-- **F — on the closed axis it is the pure reflection `D ↦ −D`.** -/
theorem closed_exchange_is_reflection (m D : ℝ) : GCCIdentifiedAt m (swapAt m D) (-D) :=
  ⟨1, by unfold swapAt; push_cast; ring⟩

/-! ## §2 — the fixed locus, and its two presentation classes -/

/-- **F — the closed fixed set is the half-modulus lattice**, at every modulus. -/
theorem closed_fixed_iff_presentation (m D : ℝ) :
    GCCIdentifiedAt m (swapAt m D) D ↔ ∃ n : ℤ, D = m * (n : ℝ) / 2 := by
  unfold GCCIdentifiedAt swapAt
  constructor
  · rintro ⟨n, h⟩
    refine ⟨1 - n, ?_⟩
    push_cast
    linear_combination -h / 2
  · rintro ⟨n, rfl⟩
    refine ⟨1 - n, ?_⟩
    push_cast
    ring

/-- The **ground presentation** at modulus `m`. -/
def GroundPresentationAt (m D : ℝ) : Prop := ∃ p : ℤ, D = m * (p : ℝ)

/-- The **antipodal presentation** at modulus `m`, half a period away. -/
def AntipodalPresentationAt (m D : ℝ) : Prop := ∃ p : ℤ, D = m * (p : ℝ) + m / 2

/-- **F — the fixed set splits into exactly the two classes**, at every modulus. -/
theorem presentations_split (m D : ℝ) :
    (∃ n : ℤ, D = m * (n : ℝ) / 2) ↔
      GroundPresentationAt m D ∨ AntipodalPresentationAt m D := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact Or.inl ⟨p, by rw [hp]; push_cast; ring⟩
    · exact Or.inr ⟨p, by rw [hp]; push_cast; ring⟩
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨2 * p, by push_cast; ring⟩
    · exact ⟨2 * p + 1, by push_cast; ring⟩

/-- **F — the half-turn carries ground presentations to antipodal ones.** -/
theorem halfTurnAt_ground_to_antipodal {m D : ℝ} (h : GroundPresentationAt m D) :
    AntipodalPresentationAt m (halfTurnAt m D) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, rfl⟩

/-- **F — and antipodal ones back to ground**, so neither class is privileged. -/
theorem halfTurnAt_antipodal_to_ground {m D : ℝ} (h : AntipodalPresentationAt m D) :
    GroundPresentationAt m (halfTurnAt m D) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p + 1, by unfold halfTurnAt; push_cast; ring⟩

/-! ## §3 — on the open axis NEITHER generator is half-turn shaped, for opposite reasons -/

/-- **F — the exchange has a fixed point**, at the midpoint of its own period. -/
theorem swapAt_has_a_fixed_point (m : ℝ) : swapAt m (m / 2) = m / 2 := by unfold swapAt; ring

/-- **F — and that is its only one on the open axis.** -/
theorem open_axis_fixed_iff (m D : ℝ) : swapAt m D = D ↔ D = m / 2 := by
  unfold swapAt
  constructor <;> intro h <;> linarith

/-- **F — SO THE EXCHANGE IS NOT HALF-TURN SHAPED**, though it is an involution exactly. It fails on
fixed-point-freeness. -/
theorem swapAt_is_not_half_turn_shaped (m : ℝ) : ¬ IsHalfTurnShaped (swapAt m) :=
  not_half_turn_shaped_of_fixed_point (swapAt_has_a_fixed_point m)

/-- **F — the half-turn is fixed-point-free**, for every positive modulus. -/
theorem halfTurnAt_fixed_point_free {m : ℝ} (hm : 0 < m) (D : ℝ) : halfTurnAt m D ≠ D := by
  unfold halfTurnAt
  intro h
  linarith

/-- **F — but it is NOT an involution on the open axis**: twice applied it advances a whole
period. -/
theorem halfTurnAt_not_involutive {m : ℝ} (hm : 0 < m) :
    ¬ (∀ D : ℝ, halfTurnAt m (halfTurnAt m D) = D) := by
  intro h
  have h0 := h 0
  unfold halfTurnAt at h0
  linarith

/-- **F — it is an involution modulo the closure**, which is where the group lives. -/
theorem halfTurnAt_involutive_mod (m D : ℝ) :
    GCCIdentifiedAt m (halfTurnAt m (halfTurnAt m D)) D :=
  ⟨1, by unfold halfTurnAt; push_cast; ring⟩

/-- **F — SO THE HALF-TURN IS NOT HALF-TURN SHAPED EITHER**, on the open axis. It fails on
involutivity — the opposite failure to the exchange's. -/
theorem halfTurnAt_is_not_half_turn_shaped {m : ℝ} (hm : 0 < m) :
    ¬ IsHalfTurnShaped (halfTurnAt m) :=
  not_half_turn_shaped_of_not_involutive (halfTurnAt_not_involutive hm)

/-- **F (assembled) — NEITHER GENERATOR HAS THE SHAPE ON THE OPEN AXIS, and each lacks a different
half of it.** The exchange is an involution with a fixed point; the half-turn is fixed-point-free and
not an involution. So neither generator is half-turn shaped on the line, at every positive modulus. -/
theorem neither_generator_has_the_shape_on_the_open_axis {m : ℝ} (hm : 0 < m) :
    (∀ D : ℝ, swapAt m (swapAt m D) = D) ∧
    (swapAt m (m / 2) = m / 2) ∧
    (∀ D : ℝ, halfTurnAt m D ≠ D) ∧
    (¬ ∀ D : ℝ, halfTurnAt m (halfTurnAt m D) = D) ∧
    (¬ IsHalfTurnShaped (swapAt m)) ∧
    (¬ IsHalfTurnShaped (halfTurnAt m)) :=
  ⟨swapAt_involutive m, swapAt_has_a_fixed_point m,
   halfTurnAt_fixed_point_free hm, halfTurnAt_not_involutive hm,
   swapAt_is_not_half_turn_shaped m, halfTurnAt_is_not_half_turn_shaped hm⟩

/-! ## §4 — at modulus one, and on integer counts -/

/-- **F — at modulus one the exchange is the ends' exchange `σ ↦ 1 − σ`.** -/
theorem swapAt_one_is_the_ends_exchange :
    swapAt 1 = RET.Convergence.RHConverterFixedPointAssembly.feScale := by
  funext D
  simp [swapAt, RET.Convergence.RHConverterFixedPointAssembly.feScale]

/-- **F — and on the open axis it fixes exactly `½`.** -/
theorem swapAt_one_fixed_iff_half (D : ℝ) : swapAt 1 D = D ↔ D = 1 / 2 :=
  open_axis_fixed_iff 1 D

/-- **F — on integer counts, identification at modulus `m` is `DrivenUnit.ClearAt m`.** -/
theorem clearAt_iff_gccIdentifiedAt (m a b : ℤ) :
    RET.Neuro.DrivenUnit.ClearAt m a b ↔ GCCIdentifiedAt (m : ℝ) (a : ℝ) (b : ℝ) := by
  rw [RET.Neuro.DrivenUnit.clearAt_iff_multiple]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by exact_mod_cast hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by exact_mod_cast hn⟩

/-! ## §5 — the shipped `base` case, recovered -/

/-- **F — the exchange at `base` IS the shipped one**, definitionally. -/
theorem recovers_the_shipped_exchange (D : ℝ) :
    swapAt ((base : ℕ) : ℝ) D = RET.Neuro.WeldSetIsTheFixedLocus.radialSwap D := rfl

/-- **F — and so is the identification.** -/
theorem recovers_the_shipped_identification (D D' : ℝ) :
    GCCIdentifiedAt ((base : ℕ) : ℝ) D D' ↔
      RET.Neuro.WeldSetIsTheFixedLocus.GCCIdentified D D' := Iff.rfl

/-- **F — and both presentation classes.** So nothing in `WeldSetIsTheFixedLocus` is displaced; the
widening is conservative and its six importers are untouched. -/
theorem recovers_the_shipped_presentations (D : ℝ) :
    (GroundPresentationAt ((base : ℕ) : ℝ) D ↔
      RET.Neuro.WeldSetIsTheFixedLocus.GroundPresentation D) ∧
    (AntipodalPresentationAt ((base : ℕ) : ℝ) D ↔
      RET.Neuro.WeldSetIsTheFixedLocus.AntipodalPresentation D) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the presentation exchange at every modulus.**

(i) The exchange, identification, half-turn and two presentation classes are constructed at an
arbitrary modulus; the exchange is an involution, is the pure reflection on the closed axis, and its
closed fixed set is the half-modulus lattice splitting into exactly two classes exchanged by the
half-turn.
(ii) On the open axis **neither generator is half-turn shaped**, and each lacks a different half of
the shape: the exchange is an involution with a fixed point, the half-turn is fixed-point-free and
not an involution. The shape is a closed-scale property, which is what the group is for.
(iii) At modulus one the exchange is the ends' exchange, fixed on the open axis exactly at `½`.
(iv) On integer counts the identification at modulus `m` is `DrivenUnit.ClearAt m`.
(v) Every shipped `base`-case statement is recovered definitionally. -/
theorem presentation_exchange_at_every_modulus {m : ℝ} (hm : 0 < m) :
    (∀ D : ℝ, swapAt m (swapAt m D) = D) ∧
    (∀ D : ℝ, GCCIdentifiedAt m (swapAt m D) (-D)) ∧
    (∀ D : ℝ, GCCIdentifiedAt m (swapAt m D) D ↔
      GroundPresentationAt m D ∨ AntipodalPresentationAt m D) ∧
    (∀ D : ℝ, GroundPresentationAt m D → AntipodalPresentationAt m (halfTurnAt m D)) ∧
    (¬ IsHalfTurnShaped (swapAt m)) ∧
    (¬ IsHalfTurnShaped (halfTurnAt m)) ∧
    (swapAt 1 = RET.Convergence.RHConverterFixedPointAssembly.feScale) ∧
    (∀ D : ℝ, swapAt 1 D = D ↔ D = 1 / 2) ∧
    (∀ m' a b : ℤ, RET.Neuro.DrivenUnit.ClearAt m' a b ↔ GCCIdentifiedAt (m' : ℝ) (a : ℝ) (b : ℝ)) ∧
    (∀ D : ℝ, swapAt ((base : ℕ) : ℝ) D = RET.Neuro.WeldSetIsTheFixedLocus.radialSwap D) :=
  ⟨swapAt_involutive m, closed_exchange_is_reflection m,
   fun D => (closed_fixed_iff_presentation m D).trans (presentations_split m D),
   fun D h => halfTurnAt_ground_to_antipodal h,
   swapAt_is_not_half_turn_shaped m, halfTurnAt_is_not_half_turn_shaped hm,
   swapAt_one_is_the_ends_exchange, swapAt_one_fixed_iff_half,
   clearAt_iff_gccIdentifiedAt, recovers_the_shipped_exchange⟩

/-! ## Axiom footprint -/

#print axioms swapAt_involutive
#print axioms closed_exchange_is_reflection
#print axioms closed_fixed_iff_presentation
#print axioms presentations_split
#print axioms halfTurnAt_ground_to_antipodal
#print axioms halfTurnAt_antipodal_to_ground
#print axioms swapAt_has_a_fixed_point
#print axioms open_axis_fixed_iff
#print axioms swapAt_is_not_half_turn_shaped
#print axioms halfTurnAt_fixed_point_free
#print axioms halfTurnAt_not_involutive
#print axioms halfTurnAt_involutive_mod
#print axioms halfTurnAt_is_not_half_turn_shaped
#print axioms neither_generator_has_the_shape_on_the_open_axis
#print axioms recovers_the_shipped_exchange
#print axioms recovers_the_shipped_identification
#print axioms recovers_the_shipped_presentations
#print axioms swapAt_one_is_the_ends_exchange
#print axioms swapAt_one_fixed_iff_half
#print axioms clearAt_iff_gccIdentifiedAt
#print axioms presentation_exchange_at_every_modulus

end RET.Neuro.PresentationExchangeAtEveryModulus
