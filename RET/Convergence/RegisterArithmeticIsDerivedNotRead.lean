/-
Copyright (c) 2026 RET program. GPL-3.0.

# RegisterArithmeticIsDerivedNotRead — the radial obstruction holds in EVERY ordered field, so naming
  that register `ℝ` carries no weight; the isometric register is the derived `ℤ`, so "no ratio of
  counts mediates" needs no `ℚ` reading; and "hosted only in the extension ⟹ the extension is forced"
  is the shipped return-face law

## The block this closes

`MutualForcingNoSelfMediation` proves both non-existence results — no real mediator for the radial
pair, no rational one for the isometric pair — and then records:

  > IDENTIFIED (the reading, not proven here): that `ℝ` is the measured/radial register and the
  > `ℚ`-points of the lift the counted/isometric register …; and the forcing reading "hosted only in
  > the extension ⟹ the extension is forced".

Two readings, and everything built on that module inherits them. Both are removable, and by different
means: the first is **not load-bearing**, the second is **already a theorem elsewhere**.

## §1–§2 — the radial reading carries no weight

`no_real_radial_mediator` is stated at `ℝ`, but nothing in it is about `ℝ`. The radial pair's product
is `−1` (`phi_mul_psi'`), and in **any** ordered field a square is non-negative, so no element squares
to `−1` (`no_mediator_in_any_ordered_field`). The obstruction is therefore a consequence of the
register being *ordered* — which is what measuring a magnitude is — and not of its being `ℝ`.

So the identification is closed the way `MinimalBinaryIsTheOrientationCharacter` §7b closes its own
(*"the reading carries no weight at all, which is the better closure than defending it"*): the
theorem does not use it. Any ordered field would do, and "the radial register is ordered" is not a
reading but the content of *measuring*.

## §3 — the isometric register is the derived `ℤ`, so no `ℚ` reading is needed

The counted register is not read off anything: `GPNStrongIntegerBase` derives `ℤ` as the return
loop's own degree and `TheDeckIsTheDegreeSpectrum` ties the deck to it generator-for-generator. A
mediator in a *counted* register is therefore a **ratio of counts**, and that is statable without
naming `ℚ` at all:

  > **`no_ratio_of_counts_mediates`** — for integers `a` and `b ≠ 0`, `a² ≠ φ · b²`.

That is the isometric obstruction in the counted register's own vocabulary. The `ℚ` of the original
statement is the field of fractions of the derived `ℤ` — forced by what a ratio of counts is, not
selected as a model of the register.

## §4 — "hosted only in the extension ⟹ the extension is forced" is the return-face law

The second reading is the forcing step, and it is already shipped, in
`ReturnFaceIsTheSymmetrization`:

* a pair's exchange is an involution, and its mediator is exactly the exchange's fixed point
  (`pairExchange_fixed_iff`);
* **an involution with no fixed point admits NO return face** on an inhabited carrier
  (`no_returnFace_of_fixedPointFree`) — the pair cannot be reconciled where it lives;
* and a return face exists only where the weld is inhabited (`weld_nonempty_of_returnFace`).

Applied to the radial pair's own exchange, restricted to the nonzero reals where it is genuinely an
exchange: it is fixed-point-free (`radialExchange_fixedPointFree`), so the radial register admits no
return face for it (`the_radial_register_admits_no_return_face`). The reconciliation is therefore
hosted elsewhere — necessarily, by the law, not by a reading. This is the same statement
`ReturnFaceIsTheSymmetrization` makes about the closure cycle, whose weld likewise "lies outside".

## What is proved

F (0-sorry, no `native_decide`): that no element of any ordered field squares to `−1`, with the
shipped real instance as one case, and the radial pair's product being `−1`; that no ratio of two
counts mediates the isometric pair; that the radial pair's exchange restricted to the nonzero reals
is fixed-point-free and therefore admits no return face there; and the re-exported law that a return
face exists only where the weld is inhabited.

**Not claimed:** that the radial register is *not* `ℝ`. It may well be; the point is that the
obstruction never used it, so the identification is not load-bearing and does not need defending.
The `ℝ`-as-ambient-continuum question is a different one, and lives in `UniversalCoverCarrier`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.RegisterArithmeticIsDerivedNotRead

open RET.Convergence.MutualForcingNoSelfMediation
  (pairExchange pairExchange_fixed_iff phi_mul_psi' no_real_radial_mediator
   no_rational_isometric_mediator isometric_product)
open RET.Convergence.ReturnFaceIsTheSymmetrization
  (IsReturnFace Weld no_returnFace_of_fixedPointFree weld_nonempty_of_returnFace)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter (phi)
open RET.Convergence.GL2ZMobiusOrbits (psi)

/-! ## §1 — the radial obstruction holds in EVERY ordered field -/

/-- **F — NO ELEMENT OF AN ORDERED FIELD SQUARES TO `−1`.** Squares are non-negative and `−1` is not;
that is the whole of it. Nothing about `ℝ` enters. -/
theorem no_mediator_in_any_ordered_field (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] : ¬ ∃ x : F, x ^ 2 = -1 := by
  rintro ⟨x, hx⟩
  nlinarith [sq_nonneg x]

/-- **F (re-exported) — and the radial pair's product IS `−1`.** So the obstruction applies to it,
in whatever ordered field the register turns out to be. -/
theorem the_radial_pairs_product_is_minus_one : phi * psi = -1 := phi_mul_psi'

/-- **F (re-exported) — the shipped instance at `ℝ`**, now visibly one case of the general fact
rather than a fact about `ℝ`. -/
theorem the_shipped_real_instance : ¬ ∃ x : ℝ, x ^ 2 = phi * psi := no_real_radial_mediator

/-- **F (assembled) — THE READING CARRIES NO WEIGHT.** The obstruction holds in every ordered field,
the radial pair's product is `−1`, and the shipped statement at `ℝ` is one instance. So identifying
the radial register with `ℝ` is not what makes the mediator absent — *being ordered* is, and that is
what measuring a magnitude means. -/
theorem the_radial_reading_is_not_load_bearing :
    (∀ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F),
      ¬ ∃ x : F, x ^ 2 = -1) ∧
    (phi * psi = -1) ∧
    (¬ ∃ x : ℝ, x ^ 2 = phi * psi) :=
  ⟨fun F i1 i2 i3 => @no_mediator_in_any_ordered_field F i1 i2 i3,
   the_radial_pairs_product_is_minus_one,
   the_shipped_real_instance⟩

/-! ## §2 — the isometric obstruction, in the counted register's own vocabulary -/

/-- **F — no rational squares to `φ`**, from the shipped statement and the pair's product. -/
theorem no_rational_mediates_phi : ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = phi := by
  rintro ⟨q, hq⟩
  exact no_rational_isometric_mediator ⟨q, hq.trans isometric_product.symm⟩

/-- **F — NO RATIO OF COUNTS MEDIATES THE ISOMETRIC PAIR.** For integers `a` and `b ≠ 0`,
`a² ≠ φ · b²`. The counted register is the derived `ℤ`, so a mediator there is a ratio of counts, and
this says there is none — with no `ℚ` named as a model of the register. -/
theorem no_ratio_of_counts_mediates (a b : ℤ) (hb : b ≠ 0) :
    (a : ℝ) ^ 2 ≠ phi * (b : ℝ) ^ 2 := by
  intro h
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  refine no_rational_mediates_phi ⟨(a : ℚ) / (b : ℚ), ?_⟩
  have hcast : (((a : ℚ) / (b : ℚ) : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := by push_cast; ring
  rw [hcast, div_pow, h, mul_div_assoc, div_self (pow_ne_zero 2 hbR), mul_one]

/-! ## §3 — the counted register is the derived `ℤ` -/

/-- **F (re-exported) — every integer is realized as the return loop's degree.** The counted register
is not a model chosen for the isometric side; it is `ℤ`, constructed from Nothing as the net winding
of the return loop. -/
theorem the_counted_register_is_all_of_Z :
    Function.Surjective (RET.Convergence.GPNStrongIntegerBase.degree (α := Empty)) :=
  RET.Convergence.GPNStrongIntegerBase.degree_surjective

/-! ## §4 — the forcing reading IS the return-face law -/

/-- The nonzero reals — where the pair's exchange is genuinely an exchange. (At `0` Lean's division
convention makes `P / 0 = 0`, which is not the pair's structure.) -/
abbrev NonzeroReal : Type := {x : ℝ // x ≠ 0}

instance : Nonempty NonzeroReal := ⟨⟨1, one_ne_zero⟩⟩

theorem radialExchange_ne_zero (x : NonzeroReal) : pairExchange (phi * psi) x.1 ≠ 0 := by
  unfold pairExchange
  refine div_ne_zero ?_ x.2
  rw [phi_mul_psi']
  norm_num

/-- The radial pair's **own exchange**, on the carrier where it acts. -/
noncomputable def radialExchange (x : NonzeroReal) : NonzeroReal :=
  ⟨pairExchange (phi * psi) x.1, radialExchange_ne_zero x⟩

/-- **F — the radial pair's exchange is FIXED-POINT-FREE.** A fixed point would be a mediator, and by
§1 there is none. -/
theorem radialExchange_fixedPointFree (x : NonzeroReal) : radialExchange x ≠ x := by
  intro h
  have h1 : pairExchange (phi * psi) x.1 = x.1 := congrArg Subtype.val h
  have h2 : x.1 ^ 2 = phi * psi := (pairExchange_fixed_iff x.2).mp h1
  rw [phi_mul_psi'] at h2
  nlinarith [sq_nonneg x.1]

/-- **F — SO THE RADIAL REGISTER ADMITS NO RETURN FACE FOR ITS OWN PAIR.** By
`no_returnFace_of_fixedPointFree`: an involution fixing nothing cannot be reconciled where it acts.
The pair's reconciliation is therefore hosted elsewhere — by the law, not by a reading. This is
"hosted only in the extension ⟹ the extension is forced", as a theorem. -/
theorem the_radial_register_admits_no_return_face (C : NonzeroReal → NonzeroReal) :
    ¬ IsReturnFace radialExchange C :=
  no_returnFace_of_fixedPointFree radialExchange_fixedPointFree C

/-- **F (re-exported) — and the converse half of the same law**: wherever a return face does exist,
its weld is inhabited. So hosting the reconciliation and hosting the mediator are one condition. -/
theorem a_return_face_needs_an_inhabited_weld {X : Type} [Nonempty X] {σ C : X → X}
    (h : IsReturnFace σ C) : ∃ x, x ∈ Weld σ :=
  weld_nonempty_of_returnFace h

/-! ## §5 — capstone -/

/-- **F (capstone) — both readings removed, by different means.**

(i) The radial obstruction holds in **every** ordered field: squares are non-negative and the pair's
product is `−1`. The shipped statement at `ℝ` is one instance, so identifying the radial register
with `ℝ` is not load-bearing — *ordered* is, and that is what measuring a magnitude is.
(ii) The isometric obstruction is statable in the counted register's own vocabulary: no ratio of two
counts squares to `φ`. The counted register is the derived `ℤ` — every integer realized as the return
loop's degree — so `ℚ` is the field of fractions of something derived, not a model selected for the
register.
(iii) The forcing reading is the shipped return-face law: the pair's exchange fixes nothing, so the
register admits no return face for it, so the reconciliation is hosted elsewhere. And a return face
exists only where the weld is inhabited — the two halves of one law.

Nothing here defends either reading; both are shown not to be doing the work they appeared to do. -/
theorem register_arithmetic_is_derived_not_read :
    (∀ (F : Type) (_ : Field F) (_ : LinearOrder F) (_ : IsStrictOrderedRing F),
      ¬ ∃ x : F, x ^ 2 = -1) ∧
    (phi * psi = -1) ∧
    (∀ a b : ℤ, b ≠ 0 → (a : ℝ) ^ 2 ≠ phi * (b : ℝ) ^ 2) ∧
    Function.Surjective (RET.Convergence.GPNStrongIntegerBase.degree (α := Empty)) ∧
    (∀ x : NonzeroReal, radialExchange x ≠ x) ∧
    (∀ C : NonzeroReal → NonzeroReal, ¬ IsReturnFace radialExchange C) :=
  ⟨fun F i1 i2 i3 => @no_mediator_in_any_ordered_field F i1 i2 i3,
   the_radial_pairs_product_is_minus_one,
   no_ratio_of_counts_mediates,
   the_counted_register_is_all_of_Z,
   radialExchange_fixedPointFree,
   the_radial_register_admits_no_return_face⟩

/-! ## Axiom footprint -/

#print axioms no_mediator_in_any_ordered_field
#print axioms the_radial_pairs_product_is_minus_one
#print axioms the_shipped_real_instance
#print axioms the_radial_reading_is_not_load_bearing
#print axioms no_rational_mediates_phi
#print axioms no_ratio_of_counts_mediates
#print axioms the_counted_register_is_all_of_Z
#print axioms radialExchange_ne_zero
#print axioms radialExchange_fixedPointFree
#print axioms the_radial_register_admits_no_return_face
#print axioms a_return_face_needs_an_inhabited_weld
#print axioms register_arithmetic_is_derived_not_read

end RET.Convergence.RegisterArithmeticIsDerivedNotRead
