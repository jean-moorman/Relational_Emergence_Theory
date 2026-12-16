/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheEvenPartIsAQuaternionAlgebra — the real unit and the three quarter-turns span a part of the doubling
  closed under its product; read in their coordinates the product is a quaternion product, so the part
  associates and its norm, the product with the doubling's own conjugate, is multiplicative; and the lift
  of a unit has norm two plus its trace: four at the collapsed pair, two at a quarter-turn

## §1 — the even part, in coordinates

The **even basis** is the real unit and the three quarter-turns (`ev`). An **even element** is an integer
combination of it (`evalE`). The sixteen products of basis elements are each a basis element or its
negative (`ev_mul_ev`), so the product of two even elements is the even element of the coordinate product
`mulC` (`evalE_mul`). The product is decided only on the basis; everything below follows from `evalE_mul`.

## §2 — it associates

The coordinate product associates, by `ring` (`mulC_assoc`), so the even part associates in the doubling
(`even_assoc`).

## §3 — the norm

The coordinate conjugate negates the three quarter-turn coordinates (`conjC`), and it is the doubling's own
conjugate (`conj_evalE`). An even element times its conjugate is its norm times the real unit
(`mul_conj_eq_norm`), with the norm the sum of squared coordinates (`normC`). The norm is multiplicative
(`normC_mulC`, Euler's four-square identity, by `ring`), and the norm of a product is the product of the
norms in the doubling (`norm_of_product`).

## §4 — the lift's norm

A **unit** of the even part has norm one. The lift `one + x` of a unit has norm two plus its trace
(`norm_one_add`): four for `x = one`, the collapsed pair, whose sum is the trace boundary
`traceOf 1 = 1 + 1` (`the_collapsed_lift`); two for `x = ± quarter k`, whose trace is zero
(`the_quarter_turns_lift`).

No domain term occurs in any statement. 0-sorry, no `native_decide`.
-/

import RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld
import RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheEvenPartIsAQuaternionAlgebra

open RET.Convergence.TheAmbientIsForcedByItsEquilibriumAndItsWeld (one quarter quarter_sq)
open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator (StarConj)

abbrev OO := RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.OO

/-! ## §1 — the even part, in coordinates -/

/-- The **even basis**: the real unit and the three quarter-turns. -/
def ev : Fin 4 → OO := ![one, quarter 0, quarter 1, quarter 2]

/-- The **even element** with integer coordinates `a`. -/
def evalE (a : Fin 4 → ℤ) : OO := ∑ i, a i • ev i

theorem evalE_expand (a : Fin 4 → ℤ) :
    evalE a = a 0 • one + a 1 • quarter 0 + a 2 • quarter 1 + a 3 • quarter 2 := by
  simp [evalE, Fin.sum_univ_four, ev]

/-! The sixteen basis products. Each is a basis element or its negative: the real unit is the unit, each
quarter-turn squares to the real unit's negative, and two quarter-turns compose to the third's negative in
their cyclic order and to the third in the other. -/

theorem ev_mul_00 : one * one = one := by decide
theorem ev_mul_01 : one * quarter 0 = quarter 0 := by decide
theorem ev_mul_02 : one * quarter 1 = quarter 1 := by decide
theorem ev_mul_03 : one * quarter 2 = quarter 2 := by decide
theorem ev_mul_10 : quarter 0 * one = quarter 0 := by decide
theorem ev_mul_11 : quarter 0 * quarter 0 = -one := by decide
theorem ev_mul_12 : quarter 0 * quarter 1 = -quarter 2 := by decide
theorem ev_mul_13 : quarter 0 * quarter 2 = quarter 1 := by decide
theorem ev_mul_20 : quarter 1 * one = quarter 1 := by decide
theorem ev_mul_21 : quarter 1 * quarter 0 = quarter 2 := by decide
theorem ev_mul_22 : quarter 1 * quarter 1 = -one := by decide
theorem ev_mul_23 : quarter 1 * quarter 2 = -quarter 0 := by decide
theorem ev_mul_30 : quarter 2 * one = quarter 2 := by decide
theorem ev_mul_31 : quarter 2 * quarter 0 = -quarter 1 := by decide
theorem ev_mul_32 : quarter 2 * quarter 1 = quarter 0 := by decide
theorem ev_mul_33 : quarter 2 * quarter 2 = -one := by decide

/-- The **coordinate product**. -/
def mulC (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 - a 2 * b 3 + a 3 * b 2,
    a 0 * b 2 + a 2 * b 0 - a 3 * b 1 + a 1 * b 3,
    a 0 * b 3 + a 3 * b 0 - a 1 * b 2 + a 2 * b 1]

/-- **F — THE PRODUCT OF EVEN ELEMENTS IS THE EVEN ELEMENT OF THE COORDINATE PRODUCT.** By distributing
and the sixteen basis products. -/
theorem evalE_mul (a b : Fin 4 → ℤ) : evalE a * evalE b = evalE (mulC a b) := by
  rw [evalE_expand, evalE_expand, evalE_expand]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ev_mul_00, ev_mul_01, ev_mul_02, ev_mul_03, ev_mul_10, ev_mul_11, ev_mul_12, ev_mul_13, ev_mul_20, ev_mul_21, ev_mul_22, ev_mul_23, ev_mul_30, ev_mul_31, ev_mul_32, ev_mul_33]
  simp [mulC]
  module

/-! ## §2 — it associates -/

/-- **F — the coordinate product associates.** -/
theorem mulC_assoc (a b c : Fin 4 → ℤ) : mulC (mulC a b) c = mulC a (mulC b c) := by
  funext i
  fin_cases i <;> simp [mulC] <;> ring

/-- **F — THE EVEN PART ASSOCIATES IN THE DOUBLING.** -/
theorem even_assoc (a b c : Fin 4 → ℤ) :
    (evalE a * evalE b) * evalE c = evalE a * (evalE b * evalE c) := by
  rw [evalE_mul, evalE_mul, evalE_mul, evalE_mul, mulC_assoc]

/-! ## §3 — the norm -/

/-- The **coordinate conjugate**: the quarter-turn coordinates negated. -/
def conjC (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![a 0, -a 1, -a 2, -a 3]

/-- The **norm**: the sum of the squared coordinates. -/
def normC (a : Fin 4 → ℤ) : ℤ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2

/-- The conjugation, as an additive map. -/
def conjHom : OO →+ OO where
  toFun := StarConj.conj
  map_zero' := StarConj.conj_zero
  map_add' := StarConj.conj_add

theorem conj_one : StarConj.conj one = one := by decide
theorem conj_quarter (k : Fin 3) : StarConj.conj (quarter k) = -quarter k := by revert k; decide

/-- **F — the coordinate conjugate is the doubling's own conjugate.** -/
theorem conj_evalE (a : Fin 4 → ℤ) : StarConj.conj (evalE a) = evalE (conjC a) := by
  show conjHom (evalE a) = _
  rw [evalE_expand, evalE_expand]
  simp only [map_add, map_zsmul]
  show a 0 • StarConj.conj one + a 1 • StarConj.conj (quarter 0) + a 2 • StarConj.conj (quarter 1) +
    a 3 • StarConj.conj (quarter 2) = _
  simp only [conj_one, conj_quarter]
  simp [conjC]

/-- The even element `n · one`. -/
def scal (n : ℤ) : Fin 4 → ℤ := ![n, 0, 0, 0]

theorem evalE_scal (n : ℤ) : evalE (scal n) = n • one := by
  rw [evalE_expand]; simp [scal]

/-- **F — AN EVEN ELEMENT TIMES ITS CONJUGATE IS ITS NORM TIMES THE REAL UNIT.** -/
theorem mul_conj_eq_norm (a : Fin 4 → ℤ) :
    evalE a * StarConj.conj (evalE a) = normC a • one := by
  rw [conj_evalE, evalE_mul, ← evalE_scal]
  congr 1
  funext i
  fin_cases i <;> simp [mulC, conjC, normC, scal] <;> ring

/-- **F — THE NORM IS MULTIPLICATIVE**: Euler's four-square identity. -/
theorem normC_mulC (a b : Fin 4 → ℤ) : normC (mulC a b) = normC a * normC b := by
  simp [normC, mulC]; ring

/-- **F — so the norm of a product of even elements is the product of their norms**, in the doubling. -/
theorem norm_of_product (a b : Fin 4 → ℤ) :
    (evalE a * evalE b) * StarConj.conj (evalE a * evalE b) = (normC a * normC b) • one := by
  rw [evalE_mul, mul_conj_eq_norm, normC_mulC]

/-! ## §4 — the lift's norm -/

/-- The coordinates of `one + x`. -/
def liftC (a : Fin 4 → ℤ) : Fin 4 → ℤ := ![1 + a 0, a 1, a 2, a 3]

theorem evalE_liftC (a : Fin 4 → ℤ) : evalE (liftC a) = one + evalE a := by
  rw [evalE_expand, evalE_expand]; simp [liftC]; module

/-- **F — THE LIFT OF A UNIT HAS NORM TWO PLUS ITS TRACE.** For an even element of norm one, `one + x`
has norm `2 + 2 a₀`, and `2 a₀` is the trace `x + x̄`. -/
theorem norm_one_add (a : Fin 4 → ℤ) (h : normC a = 1) :
    normC (liftC a) = 2 + 2 * a 0 ∧ evalE a + StarConj.conj (evalE a) = (2 * a 0) • one := by
  constructor
  · simp [normC, liftC] at h ⊢
    nlinarith [h]
  · rw [conj_evalE, evalE_expand, evalE_expand]
    simp [conjC]
    module

/-- The real unit's coordinates, and a signed quarter-turn's. -/
def oneC : Fin 4 → ℤ := scal 1
def quarterC (k : Fin 3) (s : ℤ) : Fin 4 → ℤ := fun i => if i = k.succ then s else 0

theorem evalE_oneC : evalE oneC = one := by rw [oneC, evalE_scal, one_smul]

theorem evalE_quarterC (k : Fin 3) (s : ℤ) : evalE (quarterC k s) = s • quarter k := by
  rw [evalE_expand]; fin_cases k <;> simp [quarterC, Fin.succ]

/-- **F — THE COLLAPSED LIFT.** The lift of the real unit, `one + one`, has norm four: two plus the trace
of the collapsed pair, which is the trace boundary `traceOf 1 = 1 + 1`. -/
theorem the_collapsed_lift :
    normC (liftC oneC) = 4 ∧
    ((normC (liftC oneC) : ℤ) : ℝ) = 2 + RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.traceOf 1 ∧
    RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.traceOf 1 = 1 + 1 := by
  have h4 : normC (liftC oneC) = 4 := by decide
  refine ⟨h4, ?_, RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.boundary_is_the_collapsed_pair_summed.1⟩
  rw [h4, RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary.the_boundary_is_two]; norm_num

/-- **F — THE QUARTER-TURNS' LIFTS.** The lift of `± quarter k` has norm two: its trace is zero. -/
theorem the_quarter_turns_lift (k : Fin 3) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    normC (liftC (quarterC k s)) = 2 := by
  rcases hs with rfl | rfl <;> fin_cases k <;> decide

/-! ## Capstone -/

/-- **F (capstone) — the even part is a quaternion algebra.**

(i) The product of even elements is the even element of the coordinate product.
(ii) It associates.
(iii) An even element times the doubling's conjugate of it is its norm times the real unit, and the norm
is multiplicative.
(iv) The lift of a unit has norm two plus its trace: four at the collapsed pair, two at a quarter-turn. -/
theorem the_even_part_is_a_quaternion_algebra :
    (∀ a b : Fin 4 → ℤ, evalE a * evalE b = evalE (mulC a b)) ∧
    (∀ a b c : Fin 4 → ℤ, (evalE a * evalE b) * evalE c = evalE a * (evalE b * evalE c)) ∧
    (∀ a : Fin 4 → ℤ, evalE a * StarConj.conj (evalE a) = normC a • one) ∧
    (∀ a b : Fin 4 → ℤ, normC (mulC a b) = normC a * normC b) ∧
    (∀ a : Fin 4 → ℤ, normC a = 1 → normC (liftC a) = 2 + 2 * a 0) ∧
    normC (liftC oneC) = 4 ∧
    (∀ (k : Fin 3) (s : ℤ), s = 1 ∨ s = -1 → normC (liftC (quarterC k s)) = 2) :=
  ⟨evalE_mul, even_assoc, mul_conj_eq_norm, normC_mulC, fun a h => (norm_one_add a h).1,
   the_collapsed_lift.1, the_quarter_turns_lift⟩

/-! ## Axiom footprint -/

#print axioms evalE_mul
#print axioms mulC_assoc
#print axioms even_assoc
#print axioms conj_evalE
#print axioms mul_conj_eq_norm
#print axioms normC_mulC
#print axioms norm_of_product
#print axioms norm_one_add
#print axioms the_collapsed_lift
#print axioms the_quarter_turns_lift
#print axioms the_even_part_is_a_quaternion_algebra

end RET.Convergence.TheEvenPartIsAQuaternionAlgebra
