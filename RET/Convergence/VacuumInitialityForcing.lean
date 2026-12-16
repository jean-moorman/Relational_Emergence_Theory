/-
Copyright (c) 2026 RET program. GPL-3.0.

# VacuumInitialityForcing

The ∅-initiality route: forcing the one-sidedness (the dynamics-switch of
`CanonicalBridgeObstruction`) from the framework's first principles.

## The chain

`CanonicalBridgeObstruction.dynamics_sourced_by_vacuum_boundary` proved the entire
non-trivial SUSY dynamics is sourced by ONE structural feature: the vacuum being a
bottom with no predecessor (the cover's one-sidedness), and that the *only*
difference between the trivial (normal) cyclic shift and the non-trivial
(non-normal) truncated shift is the **wrap-around** entry — the identification of
the tower's top with its bottom. Categorically the wrap is `∅ = *` (initial =
terminal). This module forces the absence of that wrap.

## What is FORCED (REAL, 0-sorry, genuine category theory)

In the framework's ∞-topos (which has strict initial objects):
  · `ambient_prior_is_strict_floor` — the ambient prior `∅` (initial object) is a
    strict floor: ANY morphism into `∅` is an iso (`IsInitial.isIso_to`). Nothing
    sits properly below `∅`. This is the categorical content of "the vacuum is a
    bottom with no predecessor."
  · `initial_iso_terminal_degenerate` — if `∅ ≅ *` (the wrap), the whole framework
    COLLAPSES: every object is iso to `∅`. The GCC's prior/posterior would
    coincide and there would be no content at all.
  · `nondegenerate_forces_initial_ne_terminal` — therefore a framework with ANY
    object not iso to `∅` (i.e. with any content — Z/2, a point, anything)
    **forces `∅ ≇ *`**: the wrap is forbidden. (The GCC contracts the *route*
    `Map(∅,*)` while keeping `∅ ≇ *` — substrate `WS5_findings.md`.)

So `∅ ≇ *` — the no-wrap, the floored tower — is not assumed; it is FORCED by the
framework having any content, via the strictness of the initial object.

## The conditional that closes it (REAL, 0-sorry)

`dynamics_forced_by_initiality`: GIVEN (i) non-degeneracy [⇒ `∅ ≇ *`, forced
above] and (ii) a realization that maps the `∅ ≇ *` asymmetry to the floored
(no-wrap) bridge operator, the SUSY Hamiltonian is non-trivial — dynamics ON. The
conclusion follows from `shiftBridge_nonnormal` (the floored shift is non-normal)
via `susy_nondegenerate_iff_nonnormal`.

## The one remaining gap (honest)

The hypothesis (ii) — the realization functor sending the categorical `∅ ≇ *` to
the operator no-wrap — is the operator-realization bridge between the ∞-topos and
the Hilbert tower. It is carried as an EXPLICIT named hypothesis (`bridge`), NOT a
`Unit`, and the conclusion genuinely follows from it. The one-sidedness is thereby
reduced from an operator-level assumption ("the shift is one-sided") to a single
realization correspondence ("the realization respects `∅`-initiality"), with
`∅ ≇ *` itself now forced. The contraction RATE `λ₀ = 2 log φ` is a separate,
still-open residual (anchored, not derived).
-/

import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import RET.Convergence.BridgeSuperchargeQSquaredH
import RET.Convergence.BridgeOperatorRealization
import RET.Convergence.CanonicalBridgeObstruction

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.VacuumInitialityForcing

open CategoryTheory CategoryTheory.Limits
open RET.Convergence.BridgeSuperchargeQSquaredH
open RET.Convergence.BridgeOperatorRealization
open RET.Convergence.CanonicalBridgeObstruction

/-! ## §1 — The ambient prior `∅` is a strict floor, and `∅ ≇ *` is FORCED -/

variable {C : Type*} [Category C] [HasStrictInitialObjects C]

/-- **REAL.** The ambient prior `∅` (initial object) is a STRICT FLOOR: any
morphism into `∅` is an isomorphism. Nothing sits properly below `∅` — the
categorical content of "the vacuum is a bottom with no predecessor." -/
theorem ambient_prior_is_strict_floor {I : C} (hI : IsInitial I) {A : C}
    (f : A ⟶ I) : IsIso f :=
  hI.isIso_to f

/-- **REAL.** If the prior `∅` were identified with the posterior `*` (the
wrap, `∅ ≅ *`), the framework COLLAPSES: every object is iso to `∅`. (Terminal map
`A ⟶ * = ∅`, then a strict iso into `∅`.) There would be no content. -/
theorem initial_iso_terminal_degenerate {I : C} (hI : IsInitial I)
    (hT : IsTerminal I) (A : C) : Nonempty (A ≅ I) := by
  have f : A ⟶ I := hT.from A
  have : IsIso f := hI.isIso_to f
  exact ⟨asIso f⟩

/-- **REAL — the forcing.** A framework with ANY object not isomorphic to `∅`
(i.e. with any content) FORCES `∅ ≇ *`: there is no terminal-witness for the
initial object. The wrap is forbidden; the tower is floored (one-sided). This is
the categorical source of the dynamics-switch, forced by non-degeneracy alone. -/
theorem nondegenerate_forces_initial_ne_terminal {I A : C} (hI : IsInitial I)
    (hne : ¬ Nonempty (A ≅ I)) : IsEmpty (IsTerminal I) := by
  refine ⟨fun hT => ?_⟩
  exact hne (initial_iso_terminal_degenerate hI hT A)

/-! ## §2 — The conditional: `∅`-initiality ⇒ the dynamics is ON -/

/-- **REAL (the synthesis).** GIVEN:
  (i) the framework is non-degenerate (`hne`: some object `A` not iso to `∅`) —
      which FORCES `∅ ≇ *` (`nondegenerate_forces_initial_ne_terminal`); and
  (ii) `bridge`: the realization maps the `∅ ≇ *` asymmetry to the floored
       (no-wrap) bridge operator `shiftBridge w`, `w ≠ 0` —
THEN the SUSY Hamiltonian is NON-trivial: its boson/fermion energies split. The
dynamics is forced by `∅`-initiality, modulo the single realization
correspondence `bridge`. (Conclusion via `shiftBridge_nonnormal` +
`susy_nondegenerate_iff_nonnormal`.) -/
theorem dynamics_forced_by_initiality {I A : C} (hI : IsInitial I)
    (hne : ¬ Nonempty (A ≅ I))
    (B : Matrix (Fin 2) (Fin 2) ℂ)
    (bridge : IsEmpty (IsTerminal I) → ∃ w : ℂ, w ≠ 0 ∧ B = shiftBridge w) :
    (Hsusy B) 0 0 ≠ (Hsusy B) 1 1 := by
  obtain ⟨w, hw, hB⟩ := bridge (nondegenerate_forces_initial_ne_terminal hI hne)
  subst hB
  exact (susy_nondegenerate_iff_nonnormal _).mpr (shiftBridge_nonnormal w hw)

/-! ## R-α verification

1. **§1 REAL (0-sorry), genuine category theory.** `ambient_prior_is_strict_floor`
   (= `IsInitial.isIso_to`: nothing maps nontrivially into `∅`),
   `initial_iso_terminal_degenerate` (`∅ ≅ *` ⇒ every object `≅ ∅`), and
   `nondegenerate_forces_initial_ne_terminal` (any content ⇒ `∅ ≇ *`). The
   `[HasStrictInitialObjects C]` hypothesis is a TRUE property of the framework's
   ∞-topos (toposes have strict initial objects) — carried as the framework
   typeclass, cited not re-proven. Substrate: the GCC keeps `∅ ≇ *` while
   contracting `Map(∅,*)` (`WS5_findings.md` GCC = `Map(∅,*)`, `∅ ≇ *`).

2. **§2 REAL (0-sorry).** `dynamics_forced_by_initiality`: non-degeneracy +
   the realization-respects-initiality `bridge` ⇒ non-trivial `H`. The `bridge`
   hypothesis is an EXPLICIT named proposition (the realization functor), not a
   `Unit`, and the dynamics conclusion follows genuinely (not smuggled).

3. **What this achieves vs. the prior obstruction.** The one-sidedness
   (`CanonicalBridgeObstruction`'s open item (i)) is reduced from an operator
   assumption to a single realization correspondence; `∅ ≇ *` — the structural
   precondition — is now FORCED by non-degeneracy. The residual is exactly the
   realization functor (`bridge`) and, separately, the rate `λ₀ = 2 log φ`
   (open item (ii), unaddressed here).

4. **Scope.** 0-sorry; Forces a structural precondition + records the reduced
   residual.
-/

#print axioms nondegenerate_forces_initial_ne_terminal
#print axioms dynamics_forced_by_initiality

end RET.Convergence.VacuumInitialityForcing
