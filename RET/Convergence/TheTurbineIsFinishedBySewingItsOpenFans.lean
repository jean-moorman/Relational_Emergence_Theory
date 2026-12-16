/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheTurbineIsFinishedBySewingItsOpenFans — a turbine is a carrier of flags with a crossing `σ` and a
  propeller rotation `τ`; its corners are `σ τ⁻¹`, whose inverse after the crossing is `τ` again. Its
  open ends are the flags the crossing leaves unglued, and its boundary walk `β` is the first return of
  `τ` to them. Sewing the open ends by a fixed-point-free involution `ι` composes both the crossing and
  the propeller rotation with `ι` on the open ends, keeps the corners, glues every flag, and makes the
  first return of the new propeller rotation to the open ends `β ι`; the count — corners less glued
  pairs plus propellers — changes by `cyc (β ι) − cyc β − cyc ι`. So when the turbine before sewing
  counts twice its boundary closures, the finished turbine counts `cyc β + cyc (β ι) − cyc ι`; and with
  corners of three, it counts two exactly when its corners and its propellers' shortfalls from four
  make eight

## §1 — the presentation

`corners σ τ = σ τ⁻¹`, and `(corners)⁻¹ σ = τ` (`propellers_from_corners`).

## §2 — the sewing

`σ' = σ ι̂`, `τ' = τ ι̂` (`sewnCrossing`, `sewnPropellers`): `σ'` is an involution gluing every flag
(`sewn_glues_everything`), and the corners are kept (`sewing_keeps_the_corners`).

## §3 — the count

`ret τ' U = β ι` (`ret_sewn`); the propellers avoiding the open ends are kept
(`avoid_sewn`); `count' = count − cyc ι − cyc β + cyc (β ι)` (`the_sewing_count`).

## §4 — the finished turbine

`the_finished_turbine_counts`.

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.OneCollapsePlacesItsFoldsOnTheDoubledRuler
import RET.Convergence.TheFrontAndTheStarCountByOneLaw
import Mathlib

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace RET.Convergence.TheTurbineIsFinishedBySewingItsOpenFans

open Equiv Equiv.Perm
open RET.Convergence.TheExchangesThatConnectMustReturn (cyc part sameCycle_equivalence)
open RET.Convergence.TheCollisionReroutesTheCrossingByFirstReturn
  (ret avoid cyc_ret_add_avoid ret_mul_local inside_parts_eq avoid_eq_inside inside)
open RET.Convergence.ATwoSidedCollisionCountsItsFolds
  (fixCount involution_count fpf_involution_count)
open RET.Convergence.TheFrontAndTheStarCountByOneLaw (charge star_charge)

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ## §1 — the presentation -/

/-- The **corners** of a turbine: the crossing after the inverse propeller rotation. -/
def corners (σ τ : Perm X) : Perm X := σ * τ⁻¹

/-- **F — THE PROPELLERS ARE READ BACK FROM THE CORNERS.** With the crossing an involution, the inverse
corners after the crossing are the propeller rotation. -/
theorem propellers_from_corners (σ τ : Perm X) (hσ2 : ∀ x, σ (σ x) = x) :
    (corners σ τ)⁻¹ * σ = τ := by
  unfold corners
  rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

/-! ## §2 — the sewing -/

section sewing

variable (σ τ : Perm X) (hσ2 : ∀ x, σ (σ x) = x)

/-- The **open ends**: the flags the crossing leaves unglued. -/
def Open (x : X) : Prop := σ x = x

instance : DecidablePred (Open σ) := fun x => by unfold Open; infer_instance

variable (ι : Perm {x // Open σ x})

/-- The pairing of the open ends, extended by the identity on the glued flags. -/
def iotaHat : Perm X := ofSubtype ι

theorem iotaHat_on (x : X) (hx : Open σ x) : iotaHat σ ι x = (ι ⟨x, hx⟩).1 := by
  unfold iotaHat; rw [ofSubtype_apply_of_mem _ hx]

theorem iotaHat_off (x : X) (hx : ¬ Open σ x) : iotaHat σ ι x = x := by
  unfold iotaHat; rw [ofSubtype_apply_of_not_mem _ hx]

theorem iotaHat_keeps (x : X) : Open σ (iotaHat σ ι x) ↔ Open σ x := by
  by_cases hx : Open σ x
  · rw [iotaHat_on σ ι x hx]; exact ⟨fun _ => hx, fun _ => (ι ⟨x, hx⟩).2⟩
  · rw [iotaHat_off σ ι x hx]

/-- **The sewn crossing.** -/
def sewnCrossing : Perm X := σ * iotaHat σ ι

/-- **The sewn propeller rotation.** -/
def sewnPropellers : Perm X := τ * iotaHat σ ι

theorem iotaHat_involutive (hι2 : ∀ x, ι (ι x) = x) (x : X) :
    iotaHat σ ι (iotaHat σ ι x) = x := by
  by_cases hx : Open σ x
  · rw [iotaHat_on σ ι x hx, iotaHat_on σ ι _ (ι ⟨x, hx⟩).2]
    simp [hι2]
  · rw [iotaHat_off σ ι x hx, iotaHat_off σ ι x hx]

/-- **F — THE SEWN CROSSING IS AN INVOLUTION GLUING EVERY FLAG.** -/
theorem sewn_glues_everything (hσ2 : ∀ x, σ (σ x) = x) (hι2 : ∀ x, ι (ι x) = x)
    (hι1 : ∀ x, ι x ≠ x) :
    (∀ x, sewnCrossing σ ι (sewnCrossing σ ι x) = x) ∧ ∀ x, sewnCrossing σ ι x ≠ x := by
  constructor
  · intro x
    simp only [sewnCrossing, Perm.mul_apply]
    by_cases hx : Open σ x
    · have h1 : σ (iotaHat σ ι x) = iotaHat σ ι x := (iotaHat_keeps σ ι x).mpr hx
      rw [h1, iotaHat_involutive σ ι hι2]; exact hx
    · have h1 : ¬ Open σ (σ x) := fun h => hx (by
        unfold Open at h ⊢; rw [hσ2] at h; exact h.symm)
      rw [iotaHat_off σ ι x hx, iotaHat_off σ ι _ h1, hσ2]
  · intro x hx
    simp only [sewnCrossing, Perm.mul_apply] at hx
    by_cases ho : Open σ x
    · have h1 : σ (iotaHat σ ι x) = iotaHat σ ι x := (iotaHat_keeps σ ι x).mpr ho
      rw [h1, iotaHat_on σ ι x ho] at hx
      exact hι1 ⟨x, ho⟩ (Subtype.ext hx)
    · rw [iotaHat_off σ ι x ho] at hx
      exact ho hx

/-- **F — SEWING KEEPS THE CORNERS.** -/
theorem sewing_keeps_the_corners (hι2 : ∀ x, ι (ι x) = x) :
    corners (sewnCrossing σ ι) (sewnPropellers σ τ ι) = corners σ τ := by
  unfold corners sewnCrossing sewnPropellers
  rw [mul_inv_rev, mul_assoc σ, ← mul_assoc (iotaHat σ ι), mul_inv_cancel, one_mul]

end sewing

/-! ## §3 — the count -/

section count

variable (σ τ : Perm X) (ι : Perm {x // Open σ x})

/-- The **boundary walk**: the first return of the propeller rotation to the open ends. -/
noncomputable def beta : Perm {x // Open σ x} := ret τ (Open σ)

/-- **F — THE SEWN PROPELLERS RETURN TO THE OPEN ENDS BY THE BOUNDARY WALK AFTER THE PAIRING.** -/
theorem ret_sewn : ret (sewnPropellers σ τ ι) (Open σ) = beta σ τ * ι := by
  refine Equiv.ext fun x => ?_
  unfold sewnPropellers
  rw [ret_mul_local (Open σ) τ (iotaHat σ ι) (iotaHat_keeps σ ι)
    (fun y hy => iotaHat_off σ ι y hy) x, Perm.mul_apply]
  unfold beta
  congr 1
  apply Subtype.ext
  show iotaHat σ ι x.1 = (ι x).1
  exact iotaHat_on σ ι x.1 x.2

/-- **F — THE PROPELLERS AVOIDING THE OPEN ENDS ARE KEPT.** -/
theorem avoid_sewn : avoid (sewnPropellers σ τ ι) (Open σ) = avoid τ (Open σ) := by
  rw [avoid_eq_inside, avoid_eq_inside]
  unfold inside
  rw [inside_parts_eq (sewnPropellers σ τ ι) τ (fun x => ¬ Open σ x)
    (fun x hx => by unfold sewnPropellers; rw [Perm.mul_apply, iotaHat_off σ ι x hx])]

/-- The **count** of a turbine: corners less glued pairs plus propellers. -/
def turbineCount (σ τ : Perm X) : ℤ :=
  (cyc (corners σ τ) : ℤ) - ((cyc σ : ℤ) - fixCount σ) + cyc τ

/-- **F (capstone) — THE SEWING COUNT.** Sewing the open ends by a fixed-point-free involution `ι`
changes the count by the orbits of `β ι` less those of `β` and of `ι`. -/
theorem the_sewing_count (hσ2 : ∀ x, σ (σ x) = x) (hι2 : ∀ x, ι (ι x) = x)
    (hι1 : ∀ x, ι x ≠ x) :
    turbineCount (sewnCrossing σ ι) (sewnPropellers σ τ ι) =
      turbineCount σ τ - cyc ι - cyc (beta σ τ) + cyc (beta σ τ * ι) := by
  obtain ⟨hs2, hs1⟩ := sewn_glues_everything σ ι hσ2 hι2 hι1
  have hc := sewing_keeps_the_corners σ τ ι hι2
  have hτ : cyc (beta σ τ) + avoid τ (Open σ) = cyc τ := cyc_ret_add_avoid τ (Open σ)
  have hτ' := cyc_ret_add_avoid (sewnPropellers σ τ ι) (Open σ)
  rw [ret_sewn, avoid_sewn] at hτ'
  have hσ := involution_count σ hσ2
  have hσ' := fpf_involution_count (sewnCrossing σ ι) hs2 hs1
  have hfix' : fixCount (sewnCrossing σ ι) = 0 := by
    unfold fixCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h; exact hs1 x h
  have hι := fpf_involution_count ι hι2 hι1
  have hU : Fintype.card {x // Open σ x} = fixCount σ := by
    unfold fixCount; rw [Fintype.card_subtype]; rfl
  unfold turbineCount
  rw [hc, hfix']
  omega

end count

/-! ## §4 — the finished turbine -/

/-- **F (capstone) — THE FINISHED TURBINE.** If the turbine before sewing counts twice its boundary
closures, the finished turbine counts `cyc β + cyc (β ι) − cyc ι`; and with corners of three it counts
two exactly when its corners and its propellers' shortfalls from four make eight. -/
theorem the_finished_turbine_counts (σ τ : Perm X) (ι : Perm {x // Open σ x})
    (hσ2 : ∀ x, σ (σ x) = x) (hι2 : ∀ x, ι (ι x) = x) (hι1 : ∀ x, ι x ≠ x)
    (hhalf : turbineCount σ τ = 2 * cyc (beta σ τ))
    (hρ3 : Fintype.card X = 3 * cyc (corners σ τ)) :
    turbineCount (sewnCrossing σ ι) (sewnPropellers σ τ ι) =
        cyc (beta σ τ) + cyc (beta σ τ * ι) - cyc ι ∧
    (turbineCount (sewnCrossing σ ι) (sewnPropellers σ τ ι) = 2 ↔
      (cyc (corners σ τ) : ℤ) + charge (sewnPropellers σ τ ι) = 8) := by
  have hs := the_sewing_count σ τ ι hσ2 hι2 hι1
  refine ⟨by rw [hs, hhalf]; ring, ?_⟩
  obtain ⟨hs2, hs1⟩ := sewn_glues_everything σ ι hσ2 hι2 hι1
  have hc := sewing_keeps_the_corners σ τ ι hι2
  have hσ' := fpf_involution_count (sewnCrossing σ ι) hs2 hs1
  have hfix' : fixCount (sewnCrossing σ ι) = 0 := by
    unfold fixCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ h; exact hs1 x h
  have hinv := propellers_from_corners (sewnCrossing σ ι) (sewnPropellers σ τ ι) hs2
  have hst := (star_charge (corners (sewnCrossing σ ι) (sewnPropellers σ τ ι)) (sewnCrossing σ ι)
    (sewnPropellers σ τ ι) (by rw [hc]; exact hρ3) hσ').2
  rw [hc] at hst
  unfold turbineCount
  rw [hc, hfix', Nat.cast_zero, sub_zero]
  constructor <;> intro h <;> linarith

/-! ## Axiom footprint -/

#print axioms propellers_from_corners
#print axioms sewn_glues_everything
#print axioms sewing_keeps_the_corners
#print axioms ret_sewn
#print axioms avoid_sewn
#print axioms the_sewing_count
#print axioms the_finished_turbine_counts

end RET.Convergence.TheTurbineIsFinishedBySewingItsOpenFans
