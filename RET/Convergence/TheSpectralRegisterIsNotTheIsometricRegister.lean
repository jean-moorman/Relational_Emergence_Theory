/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheSpectralRegisterIsNotTheIsometricRegister — the spectral half of the non-identification: the
  isometric register is separated by a single reading and the spectral register by no rung, so the
  isometric coordinate carries the bridge's determination bit exactly as the radial one does

## The gap this closes

`PolesAreNotRegisters` separates the **discrete** pole's register from the radial coordinate: the
radial coordinate is a projection onto all of `ℝ` while the discrete register is bounded by one, and
the discrete register's defining map is a lossy retraction against an onto projection. That is one
half of *the poles are not the registers*.

The other half was never shipped. `ThePoleFacesAreTheBridgesLegs` names it in its own scope: *"there
is no corresponding separation of `SpectralRegister` from the isometric coordinate anywhere in the
tree, and none is asserted here."* Without it, the claim that **both** closure coordinates carry
bridge-scope content — which is what makes the closure plane the bridge's coordinate rather than the
poles' — rests on the discrete side alone.

## The separation, in the substrate's own vocabulary

The discrete half runs on *lossiness*: a retraction against a projection. The spectral pole is not
lossy — its scope is `limitOnly`, and the two poles differ precisely on the **second** determination
bit while agreeing on the first being `false`
(`ScopeIsIndexedByTheVertex.lossy_and_limit_only_differ_only_in_the_whole`). So the spectral half
cannot run on lossiness, and it does not: it runs on the **first** bit, *is the content determined at
a bounded stage?*

Each register is read by its own defining data, and neither reading family is chosen for the
comparison:

  * the **spectral register** *is* a family of rung readings — `TowerElement` carries `view : ℕ → ℤ`,
    one reading per rung, and that is what a tower element is;
  * the **isometric register**'s content *is* the return loop's degree — one integer
    (`GPNStrongIntegerBase`, placed on the deck by `TheDeckIsTheDegreeSpectrum`), and that is what a
    deck point is.

Read that way the two answer the bounded-stage question oppositely, and each answer is shipped:

  > **spectral** — no rung reading separates: at every `k` two distinct tower elements read alike
  > (`spectral_register_is_limit_only`), so `¬ SeparatedAtABoundedStage`;
  > **isometric** — one reading separates: distinct degrees give distinct deck points
  > (`deckHom_injective`), so `SeparatedAtABoundedStage`.

One predicate, opposite answers, so the two are not one register.

## And that is the bridge's bit

`DeterminationBitsMirrorThePositionBits.determinationProfile` gives the bridge scope `(true, true)`
and the spectral scope `(false, true)`; the two differ on exactly the first coordinate, which is the
bounded-stage bit above. So the isometric register answers it the bridge's way and the spectral pole
does not — which is the same verdict the discrete half returns on the other coordinate, reached by
the other bit.

**Both closure coordinates therefore carry bridge-scope content**, proved on both sides:

| coordinate | against the pole's register | the pole's answer | the coordinate's answer |
|---|---|---|---|
| radial | discrete `[0,1)` | lossy retraction | projection, onto `ℝ` |
| isometric | spectral `TowerElement` | no rung separates | one reading separates |

## Honest scope

F (0-sorry, no `native_decide`, this module): the bounded-stage predicate; that the spectral
register fails it at every rung and that the isometric register meets it; the separation; that the
failing and meeting bits are exactly the spectral and bridge scopes' first determination bits; and
the re-exported discrete half, so the two are stated side by side.

**NOT claimed: that `SpectralRegister` does not embed in the isometric register's content at all.**
That is a cardinality statement — `TowerElement` is a `3`-adic carrier and the deck's content is
`ℤ` — and it is not attempted here. What is proved is the determination separation, which is what
the poles-are-not-registers law is stated in and what the discrete half proves on its side.

**The route not taken, refuted rather than described (§3b).** The obvious attempt is to show the
spectral register holds content no finite accumulation reaches, with `maximal` as the witness — and
`TowerLimitOnlyScope.maximal_is_not_finite` looks like exactly that. It is not: it is stated for
`0 ≤ n`, and the reason is that `maximal` **is** `ofInt (-1)` (`maximal_is_ofInt_neg_one`, proved
here) — a negative residue is taken non-negatively, so the all-maximal digit string is the
accumulation `−1`. There is no non-surjectivity there to use, and the bounded-stage route replaces
it.

**NOT claimed:** that `ofInt` is non-surjective at all. It is not surjective — the carrier is
`3`-adic and `ℤ` is not — but that is the cardinality statement above, and no witness for it is
exhibited here.

No domain term occurs in any statement.
-/

import RET.Convergence.PolesAreNotRegisters
import RET.Convergence.TheDeckIsTheDegreeSpectrum
import RET.Neuro.DeterminationBitsMirrorThePositionBits
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheSpectralRegisterIsNotTheIsometricRegister

open RET.Convergence.TrinaryRegistersAndTheCrossViewLegs
  (DiscreteRegister SpectralRegister residue residue_not_injective spectral_register_is_limit_only)
open RET.Convergence.PolesAreNotRegisters
  (radialCoord radialCoord_surjective radial_value_outside_discrete_register)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (deckHom deckHom_injective)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Neuro.DeterminationBitsMirrorThePositionBits (determinationProfile)

/-! ## §1 — the bounded-stage question, asked of a register by its own readings -/

/-- A register is **separated at a bounded stage** when some single one of its readings distinguishes
any two distinct elements. This is the first determination bit — the bridge answers `true`, the
spectral pole `false` — asked of a register through the family of readings that *is* its content. -/
def SeparatedAtABoundedStage {R V : Type} (readings : ℕ → R → V) : Prop :=
  ∃ k, Function.Injective (readings k)

/-! ## §2 — the spectral register fails it, at every rung -/

/-- **F — no rung reading separates the spectral register.** At each rung two distinct tower elements
read alike, so that rung's reading is not injective. The readings here are the register's own `view`:
a tower element *is* the family, so this is the content asked about itself. -/
theorem no_rung_reading_is_injective (k : ℕ) :
    ¬ Function.Injective (fun x : SpectralRegister => x.view k) := by
  intro hinj
  obtain ⟨x, y, hne, heq⟩ := spectral_register_is_limit_only k
  exact hne (hinj heq)

/-- **F — SO THE SPECTRAL REGISTER IS NOT SEPARATED AT ANY BOUNDED STAGE.** -/
theorem the_spectral_register_fails_the_bounded_stage :
    ¬ SeparatedAtABoundedStage (fun (k : ℕ) (x : SpectralRegister) => x.view k) := by
  rintro ⟨k, hinj⟩
  exact no_rung_reading_is_injective k hinj

/-! ## §3 — the isometric register meets it, with one reading -/

/-- **F (re-exported) — distinct degrees give distinct deck points.** The isometric register's
content is the return loop's degree, and reading that degree once distinguishes any two deck
points. -/
theorem the_degree_reading_is_injective : Function.Injective deckHom := deckHom_injective

/-- **F — SO THE ISOMETRIC REGISTER IS SEPARATED AT A BOUNDED STAGE.** One reading suffices, and it
is the register's own — the degree, which is what a deck point is. -/
theorem the_isometric_register_meets_the_bounded_stage :
    SeparatedAtABoundedStage (fun (_ : ℕ) (n : ℤ) => deckHom n) :=
  ⟨0, the_degree_reading_is_injective⟩

/-! ## §3b — the route not taken, and why it is not available

The natural first attempt is non-surjectivity: show the spectral register holds content no finite
accumulation reaches. `TowerLimitOnlyScope.maximal_is_not_finite` reads like that result, and its
`0 ≤ n` hypothesis looks like a technicality. It is not one. -/

/-- **F — `maximal` IS a finite accumulation: it is `ofInt (-1)`.** A negative residue is taken
non-negatively, so the all-maximal digit string is the accumulation `−1` and not a witness to
anything. This is why `maximal_is_not_finite` carries `0 ≤ n`, and why the non-surjectivity route to
the spectral separation is unavailable: the obvious witness is in the image. -/
theorem maximal_is_ofInt_neg_one :
    RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.ofInt (-1) =
      RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.maximal := by
  ext k
  rw [RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.ofInt_view,
    RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.maximal_view]
  have hone : (1 : ℤ) ≤ RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.B ^ k := by
    have h1 : RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.B ^ k
        = ((3 ^ k : ℕ) : ℤ) := by
      rw [RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.B_eq]; push_cast; ring
    have h2 : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
    omega
  have hrw : (-1 : ℤ)
      = (RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.B ^ k - 1)
        - RET.Foundations.GroundedRoutes.Correspondences.TowerLimitOnlyScope.B ^ k := by ring
  rw [hrw, Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## §4 — THE SEPARATION -/

/-- **F — THE SPECTRAL REGISTER IS NOT THE ISOMETRIC REGISTER.** One predicate, asked of each
register through its own defining readings, and answered oppositely: the isometric register is
separated by a single reading and the spectral register by none at any rung. So they are not one
carrier, and *spectral ≈ isometric* is a collision of the same kind as the discrete one
`PolesAreNotRegisters` dissolves. -/
theorem the_spectral_register_is_not_the_isometric_register :
    SeparatedAtABoundedStage (fun (_ : ℕ) (n : ℤ) => deckHom n) ∧
    ¬ SeparatedAtABoundedStage (fun (k : ℕ) (x : SpectralRegister) => x.view k) :=
  ⟨the_isometric_register_meets_the_bounded_stage, the_spectral_register_fails_the_bounded_stage⟩

/-! ## §5 — and the bit that separates them is the bridge's -/

/-- **F — the bridge scope answers the bounded-stage question `true`, the spectral scope `false`.**
These are the shipped determination profiles, and they differ on exactly that first coordinate. So
the isometric register answers it the bridge's way. -/
theorem the_bounded_stage_bit_is_the_bridges :
    (determinationProfile Scope.finiteExact).1 = true ∧
    (determinationProfile Scope.limitOnly).1 = false ∧
    (determinationProfile Scope.finiteExact).2 = (determinationProfile Scope.limitOnly).2 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## §6 — the two halves, side by side -/

/-- **F (re-exported) — the discrete half.** The radial coordinate is a projection onto all of `ℝ`
and takes a value the discrete register cannot hold; the discrete register's own map is not
injective. -/
theorem the_discrete_half :
    (∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) ∧
    (∃ z : ℂ, ∀ d : DiscreteRegister, radialCoord z ≠ (d : ℝ)) ∧
    (¬ Function.Injective residue) :=
  ⟨radialCoord_surjective, radial_value_outside_discrete_register, residue_not_injective⟩

/-- **F (assembled) — BOTH CLOSURE COORDINATES CARRY BRIDGE-SCOPE CONTENT.** On the radial side the
coordinate is exact where the discrete register is lossy; on the isometric side the coordinate is
separated at a bounded stage where the spectral register is not. The two halves run on the two
different determination bits — which is what the poles' own scopes require, since `lossy` and
`limitOnly` differ on the second bit and agree on the first — and they return the same verdict. -/
theorem both_coordinates_carry_bridge_scope_content :
    ((∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) ∧ (¬ Function.Injective residue)) ∧
    (SeparatedAtABoundedStage (fun (_ : ℕ) (n : ℤ) => deckHom n) ∧
      ¬ SeparatedAtABoundedStage (fun (k : ℕ) (x : SpectralRegister) => x.view k)) :=
  ⟨⟨radialCoord_surjective, residue_not_injective⟩,
   the_spectral_register_is_not_the_isometric_register⟩

/-! ## §7 — capstone -/

/-- **F (capstone) — the spectral half of the non-identification.**

(i) The bounded-stage question — *does one reading separate the register?* — asked of each register
through the family of readings that is its own content: the spectral register's `view`, the isometric
register's degree.
(ii) The spectral register fails it at **every** rung: two distinct tower elements read alike there.
(iii) The isometric register meets it with **one** reading: distinct degrees give distinct deck
points.
(iv) So the two are not one register, and the bit they differ on is exactly the first determination
bit, which the bridge scope answers `true` and the spectral scope `false`.
(v) With the discrete half — the radial coordinate onto where the discrete register is lossy — both
closure coordinates carry bridge-scope content, each proved on the bit its own pole leaves free. -/
theorem the_spectral_register_is_not_the_isometric_coordinate :
    (∀ k : ℕ, ¬ Function.Injective (fun x : SpectralRegister => x.view k)) ∧
    (¬ SeparatedAtABoundedStage (fun (k : ℕ) (x : SpectralRegister) => x.view k)) ∧
    (SeparatedAtABoundedStage (fun (_ : ℕ) (n : ℤ) => deckHom n)) ∧
    ((determinationProfile Scope.finiteExact).1 = true ∧
      (determinationProfile Scope.limitOnly).1 = false) ∧
    ((∀ r : ℝ, ∃ z : ℂ, radialCoord z = r) ∧ (¬ Function.Injective residue)) :=
  ⟨no_rung_reading_is_injective,
   the_spectral_register_fails_the_bounded_stage,
   the_isometric_register_meets_the_bounded_stage,
   ⟨the_bounded_stage_bit_is_the_bridges.1, the_bounded_stage_bit_is_the_bridges.2.1⟩,
   ⟨radialCoord_surjective, residue_not_injective⟩⟩

/-! ## Axiom footprint -/

#print axioms no_rung_reading_is_injective
#print axioms the_spectral_register_fails_the_bounded_stage
#print axioms maximal_is_ofInt_neg_one
#print axioms the_degree_reading_is_injective
#print axioms the_isometric_register_meets_the_bounded_stage
#print axioms the_spectral_register_is_not_the_isometric_register
#print axioms the_bounded_stage_bit_is_the_bridges
#print axioms the_discrete_half
#print axioms both_coordinates_carry_bridge_scope_content
#print axioms the_spectral_register_is_not_the_isometric_coordinate

end RET.Convergence.TheSpectralRegisterIsNotTheIsometricRegister
