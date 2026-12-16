/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLandingsAreThePassageCount — the forced traversal, read in both registers: each leg is half of
  each register's closure, so one passage scales the radial register by one rung and preserves the
  isometric one; the landings are the passage count, and every distinction among them is the passage
  count's

## §1 — the leg's phase step is forced to be the half-turn

On the isometric register a leg acts by a translation `z` of the phase circle, and the traversal closes
on that register exactly when it closes on the legs. One leg does not close, so `z ≠ 0`; two legs close,
so `z + z = 0`; and the only non-zero point of the circle with `z + z = 0` is the half-turn
(`PhaseCircleDoubleCoverSqrt.two_torsion`). So the leg's phase step is `half`, and conversely `half`
closes exactly at the even counts (`the_legs_phase_step_is_forced`).

## §2 — the isometric register preserves every passage

`phase k`, the sum of the first `k` legs' phase steps, is `0` after every whole number of passages and
`half` after every forward leg (`the_isometric_register_preserves_every_passage`): one passage, two
half-turns, is a full turn, which the circle does not see. It is `0` exactly at an even count
(`phase_eq_zero_iff`).

## §2b — one depth, read on the line and on the circle

Each leg advances `½` on the ruler and `half` on the circle, so after `k` legs the phase is the depth's
image on the circle (`phase_is_the_depth_on_the_circle`). The circle does not see the carried part
(`the_circle_reads_the_residue`), so the phase is the within-rung residue read on the circle
(`phase_is_the_residue_on_the_circle`). The ruler's ends' exchange descends to the circle's reversal
(`the_exchange_descends_to_the_circle`), which fixes exactly `0` and `half`
(`the_circles_reversal_fixes`); the ruler separates them — the exchange fixes the residue `½` and moves
the residue `0` (`the_ruler_separates_the_circles_fixed_points`).

## §3 — the radial register scales by one rung per passage, read two ways

From outside the passage the carried part of the depth after `m` passages is `m`, and one passage adds
`1` (`the_outside_view`). From within, the scale reading after `m` passages is `(φ²)^m`, and one passage
multiplies it by `φ²` (`the_inside_view`). Each view alone determines the passage count
(`each_view_determines_the_passage_count`).

## §4 — the landings are the passage count

The landing after `m` passages reads carried `m`, residue `0` and phase `0` (`landingPoint_eq`). Distinct
passage counts are distinct landings, so `ℕ ≃ Landing` (`landingEquiv`), and every distinguishing structure
on the landings agrees with exactly one on the passage count
(`every_distinction_among_landings_is_the_passage_counts`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.ThePassageCountIsTheReturnCount
import RET.Convergence.PhaseCircleDoubleCoverSqrt
import RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheLandingsAreThePassageCount

open RET.Philosophy.TheTwoLegsAreTheMinimalBinary (Leg)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.PhaseCircleDoubleCoverSqrt (half half_add_half half_ne_zero two_torsion)
open RET.Convergence.TheLegsForceTheDoubling (legSwap traversal_closes_iff_even)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (legAt depth depth_even the_carry_after_the_return_leg)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi scaleAddress scaleAddress_injective)
open RET.Convergence.TheLegsForceTheDoubling (rung_n rung_step)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)

/-! ## §1 — the leg's phase step is forced to be the half-turn -/

/-- **F — `k` half-turns close exactly at an even `k`.** -/
theorem nsmul_half_eq_zero_iff (k : ℕ) : k • half = 0 ↔ Even k := by
  have h0 : ∀ m : ℕ, (2 * m) • half = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, succ_nsmul, succ_nsmul, ih, zero_add,
          half_add_half]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · exact ⟨fun _ => even_two_mul m, fun _ => h0 m⟩
  · rw [succ_nsmul, h0 m, zero_add]
    exact ⟨fun h => absurd h half_ne_zero,
      fun h => absurd h (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))⟩

/-- **F — THE LEG'S PHASE STEP IS FORCED TO BE THE HALF-TURN.** A translation `z` of the phase circle
whose `k`-fold iterate closes exactly when `k` legs of the traversal close is the half-turn, and the
half-turn is one. -/
theorem the_legs_phase_step_is_forced (z : PhaseCircle) :
    (∀ k : ℕ, k • z = 0 ↔ legSwap^[k] Leg.forward = Leg.forward) ↔ z = half := by
  constructor
  · intro h
    have h1 : z ≠ 0 := by
      intro hz
      have := (h 1).mp (by rw [hz, smul_zero])
      exact absurd this (by decide)
    have h2 : z + z = 0 := by
      have := (h 2).mpr rfl
      rwa [two_nsmul] at this
    rcases (two_torsion z).mp h2 with h | h
    · exact absurd h h1
    · exact h
  · rintro rfl k
    rw [nsmul_half_eq_zero_iff, traversal_closes_iff_even]

/-- The **phase step of a leg**: the forced half-turn. -/
noncomputable def legPhaseStep (l : Leg) : PhaseCircle := half

/-- The **phase after `k` legs** of the traversal from the bedrock. -/
noncomputable def phase (k : ℕ) : PhaseCircle := ∑ i ∈ Finset.range k, legPhaseStep (legAt i)

theorem phase_eq (k : ℕ) : phase k = k • half := by
  simp [phase, legPhaseStep]

/-! ## §2 — the isometric register preserves every passage -/

/-- **F — THE ISOMETRIC REGISTER PRESERVES EVERY PASSAGE.** After `2m` legs the phase is `0`; after
`2m + 1` it is the half-turn. -/
theorem the_isometric_register_preserves_every_passage (m : ℕ) :
    phase (2 * m) = 0 ∧ phase (2 * m + 1) = half := by
  have h0 : phase (2 * m) = 0 := by
    rw [phase_eq, nsmul_half_eq_zero_iff]; exact even_two_mul m
  refine ⟨h0, ?_⟩
  rw [phase_eq, succ_nsmul, ← phase_eq, h0, zero_add]

/-- **F — the phase is `0` exactly at an even count of legs.** -/
theorem phase_eq_zero_iff (k : ℕ) : phase k = 0 ↔ Even k := by
  rw [phase_eq, nsmul_half_eq_zero_iff]

/-! ## §2b — one depth, read on the line and on the circle -/

open RET.Convergence.ThePassageCountIsTheReturnCount (depth_eq)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-- **F — THE PHASE IS THE DEPTH, READ ON THE CIRCLE.** Each leg advances `½` on the ruler and `half` on
the circle, so after `k` legs the phase is the image of the depth. -/
theorem phase_is_the_depth_on_the_circle (k : ℕ) : phase k = ((depth k : ℝ) : PhaseCircle) := by
  rw [phase_eq, depth_eq, RET.Convergence.PhaseCircleDoubleCoverSqrt.half, ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]

/-- **F — the circle does not see the carried part.** A depth and its within-rung residue have the same
image on the circle. -/
theorem the_circle_reads_the_residue (d : ℝ) :
    ((residue 1 d : ℝ) : PhaseCircle) = (d : PhaseCircle) := by
  have h : residue 1 d = d - ((carried 1 d : ℤ) : ℝ) := by
    have := RET.Neuro.WeldIsCarryNotErasure.carry_conserves 1 d
    linarith
  rw [h, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
  exact ⟨carried 1 d, by simp⟩

/-- **F — so the phase after `k` legs is the within-rung residue, read on the circle.** -/
theorem phase_is_the_residue_on_the_circle (k : ℕ) :
    phase k = ((residue 1 (depth k) : ℝ) : PhaseCircle) := by
  rw [the_circle_reads_the_residue, phase_is_the_depth_on_the_circle]

/-- **F — the ruler's ends' exchange descends to the circle's reversal.** The rung's two ends, `0` and
`1`, have one image on the circle. -/
theorem the_exchange_descends_to_the_circle (σ : ℝ) :
    ((feScale σ : ℝ) : PhaseCircle) = -((σ : ℝ) : PhaseCircle) := by
  unfold feScale
  rw [AddCircle.coe_sub, show ((1 : ℝ) : PhaseCircle) = 0 from AddCircle.coe_period 1, zero_sub]

/-- **F — the circle's reversal fixes exactly the bedrock's image and the half-turn.** -/
theorem the_circles_reversal_fixes (z : PhaseCircle) : -z = z ↔ z = 0 ∨ z = half := by
  rw [neg_eq_iff_add_eq_zero, two_torsion]

/-- **F — the ruler separates what the circle's reversal fixes alike.** The ends' exchange fixes the
residue `½` and moves the residue `0`; their images on the circle, the half-turn and `0`, are both fixed by
the reversal. -/
theorem the_ruler_separates_the_circles_fixed_points :
    feScale (1 / 2) = 1 / 2 ∧ feScale 0 ≠ 0 ∧
    (((1 / 2 : ℝ) : PhaseCircle) = half ∧ -half = half) ∧
    (((0 : ℝ) : PhaseCircle) = 0 ∧ -(0 : PhaseCircle) = 0) := by
  refine ⟨by unfold feScale; norm_num, by unfold feScale; norm_num, ⟨rfl, ?_⟩, ⟨by simp, neg_zero⟩⟩
  exact neg_eq_of_add_eq_zero_left half_add_half

/-! ## §3 — the radial register scales by one rung per passage, read two ways -/

/-- **F — THE OUTSIDE VIEW.** The carried part of the depth after `m` passages is `m`, and one passage
adds `1`. -/
theorem the_outside_view (m : ℕ) :
    carried 1 (depth (2 * m)) = m ∧
    carried 1 (depth (2 * (m + 1))) = carried 1 (depth (2 * m)) + 1 := by
  refine ⟨(the_carry_after_the_return_leg m).2.1, ?_⟩
  rw [(the_carry_after_the_return_leg (m + 1)).2.1, (the_carry_after_the_return_leg m).2.1]
  push_cast; ring

/-- **F — THE INSIDE VIEW.** The scale reading after `m` passages is `(φ²)^m`, and one passage
multiplies it by `φ²`. -/
theorem the_inside_view (m : ℕ) :
    scaleAddress (depth (2 * m)) = (phi ^ 2) ^ m ∧
    scaleAddress (depth (2 * (m + 1))) = scaleAddress (depth (2 * m)) * phi ^ 2 := by
  refine ⟨by rw [depth_even]; exact rung_n m, ?_⟩
  rw [depth_even, depth_even]
  push_cast
  exact rung_step (m : ℝ)

/-- **F — each view alone determines the passage count.** -/
theorem each_view_determines_the_passage_count (m n : ℕ) :
    (carried 1 (depth (2 * m)) = carried 1 (depth (2 * n)) → m = n) ∧
    (scaleAddress (depth (2 * m)) = scaleAddress (depth (2 * n)) → m = n) := by
  constructor
  · intro h
    rw [(the_outside_view m).1, (the_outside_view n).1] at h
    exact_mod_cast h
  · intro h
    have h' := scaleAddress_injective h
    rw [depth_even, depth_even] at h'
    exact_mod_cast h'

/-! ## §4 — the landings are the passage count -/

/-- A distinguishing structure carried along an equivalence. -/
def transportDS {X Y : Type} (e : X ≃ Y) (ds : DistinguishingStructure X) :
    DistinguishingStructure Y where
  predicate := fun y => ds.predicate (e.symm y)
  yes_witness := by
    obtain ⟨x, hx⟩ := ds.yes_witness
    exact ⟨e x, by simpa using hx⟩
  no_witness := by
    obtain ⟨x, hx⟩ := ds.no_witness
    exact ⟨e x, by simpa using hx⟩

/-- **F — a distinguishing structure is determined by its predicate.** -/
theorem ds_ext {X : Type} {d₁ d₂ : DistinguishingStructure X} (h : d₁.predicate = d₂.predicate) :
    d₁ = d₂ := by
  cases d₁; cases d₂; cases h; rfl

/-- **Distinguishing structures correspond along an equivalence.** -/
def transportEquiv {X Y : Type} (e : X ≃ Y) :
    DistinguishingStructure X ≃ DistinguishingStructure Y where
  toFun := transportDS e
  invFun := transportDS e.symm
  left_inv := fun ds => ds_ext (funext fun x => by simp [transportDS])
  right_inv := fun ds => ds_ext (funext fun y => by simp [transportDS])

/-- The **landing after `m` passages**: carried part, residue, and phase. -/
noncomputable def landingPoint (m : ℕ) : ℤ × ℝ × PhaseCircle :=
  (carried 1 (depth (2 * m)), residue 1 (depth (2 * m)), phase (2 * m))

/-- **F — the landing after `m` passages reads `(m, 0, 0)`.** -/
theorem landingPoint_eq (m : ℕ) : landingPoint m = ((m : ℤ), 0, 0) := by
  unfold landingPoint
  rw [(the_carry_after_the_return_leg m).2.1, (the_carry_after_the_return_leg m).1,
    (the_isometric_register_preserves_every_passage m).1]

/-- **The landings**: the points the traversal reaches after whole passages. -/
def Landing : Type := {p : ℤ × ℝ × PhaseCircle // ∃ m : ℕ, p = landingPoint m}

/-- The landing after `m` passages. -/
noncomputable def ofPassages (m : ℕ) : Landing := ⟨landingPoint m, m, rfl⟩

/-- **F — distinct passage counts are distinct landings.** -/
theorem ofPassages_injective : Function.Injective ofPassages := by
  intro m n h
  have h1 : landingPoint m = landingPoint n := congrArg Subtype.val h
  rw [landingPoint_eq, landingPoint_eq] at h1
  have h2 : (m : ℤ) = n := congrArg (fun p : ℤ × ℝ × PhaseCircle => p.1) h1
  exact_mod_cast h2

/-- **F — every landing is the landing after some number of passages.** -/
theorem ofPassages_surjective : Function.Surjective ofPassages := by
  rintro ⟨p, m, rfl⟩
  exact ⟨m, rfl⟩

/-- **The landings are the passage count.** -/
noncomputable def landingEquiv : ℕ ≃ Landing :=
  Equiv.ofBijective ofPassages ⟨ofPassages_injective, ofPassages_surjective⟩

/-- **F — the landings carry distinctions**: the bedrock and the first landing differ. -/
theorem the_landings_carry_distinctions : Nonempty (DistinguishingStructure Landing) :=
  ⟨transportEquiv landingEquiv
    { predicate := fun m => m = 0
      yes_witness := ⟨0, rfl⟩
      no_witness := ⟨1, by norm_num⟩ }⟩

/-- **F — EVERY DISTINCTION AMONG THE LANDINGS IS THE PASSAGE COUNT'S.** -/
theorem every_distinction_among_landings_is_the_passage_counts
    (ds : DistinguishingStructure Landing) :
    ∃! dc : DistinguishingStructure ℕ, ∀ m : ℕ, ds.predicate (ofPassages m) ↔ dc.predicate m := by
  have hpred : ∀ m : ℕ,
      (transportEquiv landingEquiv.symm ds).predicate m ↔ ds.predicate (ofPassages m) := by
    intro m
    show ds.predicate (landingEquiv.symm.symm m) ↔ ds.predicate (ofPassages m)
    rw [Equiv.symm_symm]
    rfl
  refine ⟨transportEquiv landingEquiv.symm ds, fun m => (hpred m).symm, ?_⟩
  intro dc' h
  exact ds_ext (funext fun m => propext ((h m).symm.trans (hpred m).symm))

/-! ## §5 — capstone -/

/-- **F (capstone) — the landings are the passage count.**

(i) The leg's phase step is forced to be the half-turn.
(ii) The isometric register preserves every passage: the phase is `0` after every whole number of
passages and the half-turn after every forward leg, and it is `0` exactly at an even count.
(ii·b) The phase is the depth read on the circle, which is the within-rung residue read on the circle;
the ruler's ends' exchange descends to the circle's reversal, which fixes exactly `0` and the half-turn.
(iii) The radial register scales by one rung per passage: `+1` carried from outside, the factor `φ²`
from within; each view alone determines the passage count.
(iv) The landing after `m` passages reads `(m, 0, 0)`, the landings are equivalent to `ℕ`, and every
distinguishing structure on them agrees with exactly one on the passage count. -/
theorem the_landings_are_the_passage_count :
    (∀ z : PhaseCircle,
      (∀ k : ℕ, k • z = 0 ↔ legSwap^[k] Leg.forward = Leg.forward) ↔ z = half) ∧
    (∀ m : ℕ, phase (2 * m) = 0 ∧ phase (2 * m + 1) = half) ∧
    (∀ k : ℕ, phase k = 0 ↔ Even k) ∧
    (∀ k : ℕ, phase k = ((depth k : ℝ) : PhaseCircle) ∧
      phase k = ((residue 1 (depth k) : ℝ) : PhaseCircle)) ∧
    (∀ σ : ℝ, ((feScale σ : ℝ) : PhaseCircle) = -((σ : ℝ) : PhaseCircle)) ∧
    (∀ z : PhaseCircle, -z = z ↔ z = 0 ∨ z = half) ∧
    (∀ m : ℕ, carried 1 (depth (2 * m)) = m ∧
      carried 1 (depth (2 * (m + 1))) = carried 1 (depth (2 * m)) + 1) ∧
    (∀ m : ℕ, scaleAddress (depth (2 * m)) = (phi ^ 2) ^ m ∧
      scaleAddress (depth (2 * (m + 1))) = scaleAddress (depth (2 * m)) * phi ^ 2) ∧
    (∀ m n : ℕ, (carried 1 (depth (2 * m)) = carried 1 (depth (2 * n)) → m = n) ∧
      (scaleAddress (depth (2 * m)) = scaleAddress (depth (2 * n)) → m = n)) ∧
    (∀ m : ℕ, landingPoint m = ((m : ℤ), 0, 0)) ∧
    Function.Bijective ofPassages ∧
    Nonempty (DistinguishingStructure Landing) ∧
    (∀ ds : DistinguishingStructure Landing,
      ∃! dc : DistinguishingStructure ℕ, ∀ m : ℕ, ds.predicate (ofPassages m) ↔ dc.predicate m) :=
  ⟨the_legs_phase_step_is_forced, the_isometric_register_preserves_every_passage, phase_eq_zero_iff,
   fun k => ⟨phase_is_the_depth_on_the_circle k, phase_is_the_residue_on_the_circle k⟩,
   the_exchange_descends_to_the_circle, the_circles_reversal_fixes,
   the_outside_view, the_inside_view, each_view_determines_the_passage_count, landingPoint_eq,
   ⟨ofPassages_injective, ofPassages_surjective⟩, the_landings_carry_distinctions,
   every_distinction_among_landings_is_the_passage_counts⟩

/-! ## Axiom footprint -/

#print axioms nsmul_half_eq_zero_iff
#print axioms the_legs_phase_step_is_forced
#print axioms phase_eq
#print axioms the_isometric_register_preserves_every_passage
#print axioms phase_eq_zero_iff
#print axioms phase_is_the_depth_on_the_circle
#print axioms the_circle_reads_the_residue
#print axioms phase_is_the_residue_on_the_circle
#print axioms the_exchange_descends_to_the_circle
#print axioms the_circles_reversal_fixes
#print axioms the_ruler_separates_the_circles_fixed_points
#print axioms the_outside_view
#print axioms the_inside_view
#print axioms each_view_determines_the_passage_count
#print axioms ds_ext
#print axioms transportEquiv
#print axioms landingPoint_eq
#print axioms ofPassages_injective
#print axioms ofPassages_surjective
#print axioms the_landings_carry_distinctions
#print axioms every_distinction_among_landings_is_the_passage_counts
#print axioms the_landings_are_the_passage_count

end RET.Convergence.TheLandingsAreThePassageCount
