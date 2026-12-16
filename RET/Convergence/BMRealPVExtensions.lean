/-
  RET/Convergence/BMRealPVExtensions.lean

  A4 — the degree 1–4 extension resolution for `KO_*(B_Mℝ)` (WS17 §413 b1).

  The §413 real-PV SES `0 → coker(1−M_*|KO_d) → KO_d(B_Mℝ) → ker(1−M_*|KO_{d-1}) → 0`
  leaves, at degrees 1–4, an extension ambiguity ONLY where both ends carry ℤ/2-torsion
  (the transposition-`M̄` stratum, Block 7 of `GL2ZMobiusOrbits`): the group is `(ℤ/2)²`
  or `ℤ/4`. This module RESOLVES the ambiguity at finite-arithmetic image grade:

   · DETERMINED (extension-invariant): the ORDER is `4` in the ambiguous case (and the
     free rank splits off — `ℤ` is free/projective, so free-quotient SESs split, fully
     determining the degrees whose `ker` is free). So everything except the torsion
     GROUP STRUCTURE at degrees 2–3 is pinned.

   · the RESIDUAL FORK is GENUINE: `ℤ/4 ≇ (ℤ/2)²` — same order `4`, but `ℤ/4` has an
     element of order `4` while `(ℤ/2)²` has exponent `2`. WHICH occurs is the
     boundary-map (Bockstein) datum of the real Boersema–Stacey PV — RED (LMIL-006/007),
     NOT determined by the abelian-group algebra alone.

  So A4 resolves the §413 b1 ambiguity precisely: order pinned, the structure a genuine
  binary fork whose selector is the (RED) operator-algebra boundary. No false precision.

  WS17 §413 (b1); standard math. Finite-arithmetic image grade.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace RET.Convergence.BMRealPVExtensions

/-- `(ℤ/2)²` has exponent 2: every element is 2-torsion. -/
theorem exponent_two_zmod2sq : ∀ y : ZMod 2 × ZMod 2, y + y = 0 := by decide

/-- `ℤ/4` has an element NOT 2-torsion (the order-4 element `1`). -/
theorem zmod4_has_order_four : ∃ x : ZMod 4, x + x ≠ 0 := ⟨1, by decide⟩

/-- The two candidates have the SAME order `4` — the order is the extension-invariant
(determined) datum. -/
theorem card_zmod4 : Fintype.card (ZMod 4) = 4 := by decide
theorem card_zmod2sq : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide

/-- **The residual fork is GENUINE:** `ℤ/4 ≇ (ℤ/2)²` as additive groups (same order 4,
but distinguished by exponent — `ℤ/4` has an order-4 element, `(ℤ/2)²` does not). So the
degree-2/3 ambiguity is real, and its selector is the (RED) Boersema–Stacey boundary,
not the algebra. -/
theorem zmod4_not_addEquiv_zmod2sq : IsEmpty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
  refine ⟨fun e => ?_⟩
  have h0 : e 2 = e 0 := by
    have h2 : (2 : ZMod 4) = 1 + 1 := by decide
    rw [h2, map_add, map_zero]
    exact exponent_two_zmod2sq (e 1)
  have h20 : (2 : ZMod 4) = 0 := e.injective h0
  exact absurd h20 (by decide)

end RET.Convergence.BMRealPVExtensions
