/-
Copyright (c) 2026 RET program. GPL-3.0.

# Move4LocalizationToEverything — Move 4 (priority to localization) reaches Everything:
  a generated arena admits no UNDERIVED informative localization

Move 4 (`Philosophy/Move4Localization`) currently states the *local* fact: Nothing — the empty ambient
`α` — admits no informative localization into any non-trivial modality (`Move4_no_informative_localization`).
This module propagates it the same way `GPNStrongPropagation` propagates GPN-strong: from Nothing to every
generated arena (Everything).

## Not the `source` anti-pattern — and why this is the right generalization

Move 4's `InformativeLocalization.toDistinguishingStructure` is **not** the discharged `source` lift: it is
a *sound pullback* (an `InformativeLocalization` already carries its `yes_inhabitant`/`no_inhabitant` as
genuine domain-witnesses; the pullback merely repackages them). So it is reused here, unchanged, as the
bridge from a localization to a distinguishing structure.

The generalization is faithful to the content of Move 4. On *Nothing* (empty), **every** localization is
forbidden — there are no distinguishing structures at all. On a generated arena (*Something*, nonempty),
only **underived** localizations are forbidden — a *derived* localization (the binary `ℤ/2` split, the
genuine structure of Something) is allowed. "Nothing cannot be localized" becomes "Everything cannot be
localized by an underived distinction."

## The lever

An informative localization of a generated arena `X` pulls back (Move 4) to a distinguishing structure on
`X`. By the propagated GPN-strong (`GPNStrongPropagation.brute_free`: every distinguishing structure on an
arena generated from the empty ambient is *derived*), that pullback is derived — so no *underived*
localization can exist.

## GRADE — REAL (0-sorry, standard trio)

`localization_is_derived` (any localization of a generated arena pulls back to a *derived* distinguishing
structure), `no_underived_informative_localization` (hence no underived localization of Everything), and
`move4_recovered_on_ambient` (the empty-ambient base case recovers the original Move 4: ALL localizations
forbidden). Reuses the shipped sound pullback `Move4Localization.toDistinguishingStructure` + the new
`GPNStrongPropagation.brute_free`. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Philosophy.Move4Localization
import RET.Convergence.GPNStrongPropagation

set_option linter.unusedVariables false

namespace RET.Convergence.Move4LocalizationToEverything

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure Privation Predication Q1)
open RET.Philosophy.Move4Localization (InformativeLocalization)
open RET.Convergence.GPNStrongPropagation (GeneratedFrom brute_free)

universe u

/-! ## §1 — any localization of a generated arena pulls back to a DERIVED distinguishing structure -/

/-- **REAL — Move 4 reaches the generated arena.** On an arena `X` generated from the *empty* ambient `α`,
the distinguishing structure pulled back (Move 4's sound `toDistinguishingStructure`) from ANY informative
localization of `X` into a modality `M` is **derived**: a brute (underived) one would, via `brute_free`,
trace to a distinguishing structure on the empty ambient, which is impossible. -/
theorem localization_is_derived {α X M : Type u}
    (gen : GeneratedFrom α X) (hα : α → False)
    {loc : DistinguishingStructure M} (iloc : InformativeLocalization X M loc) :
    gen.Derived (iloc.toDistinguishingStructure).predicate :=
  brute_free gen hα iloc.toDistinguishingStructure

/-! ## §2 — hence no UNDERIVED informative localization of Everything -/

/-- **REAL — no underived localization of a generated arena.** A generated arena admits no informative
localization whose pulled-back distinguishing structure is underived: every localization of Everything is
*derived*. "Everything cannot be localized by an underived distinction" — Move 4, propagated. -/
theorem no_underived_informative_localization {α X M : Type u}
    (gen : GeneratedFrom α X) (hα : α → False)
    {loc : DistinguishingStructure M} :
    ¬ ∃ iloc : InformativeLocalization X M loc,
        ¬ gen.Derived (iloc.toDistinguishingStructure).predicate := by
  rintro ⟨iloc, hund⟩
  exact hund (localization_is_derived gen hα iloc)

/-- **REAL — from the primitive.** Under Privation + Predication on the ambient, a generated arena admits
no underived informative localization. -/
theorem no_underived_localization_of_primitive {α X M : Type u}
    (gen : GeneratedFrom α X) (priv : Privation α) (pred : Predication α)
    {loc : DistinguishingStructure M} :
    ¬ ∃ iloc : InformativeLocalization X M loc,
        ¬ gen.Derived (iloc.toDistinguishingStructure).predicate :=
  no_underived_informative_localization gen (Q1 α priv pred)

/-! ## §3 — the base case: on Nothing, EVERY localization is forbidden (original Move 4 recovered) -/

/-- **REAL — base case recovers Move 4.** Taking the arena to be the empty ambient `α` itself, with the
trivial derivation-marker `Derived := fun _ => False` (nothing on Nothing is derived), the propagated
statement specializes to the original Move 4: NO informative localization of Nothing exists. The "no
underived" qualifier collapses to "no" because on Nothing nothing is derived. -/
theorem move4_recovered_on_ambient {α M : Type u} (hα : α → False)
    {loc : DistinguishingStructure M} :
    ¬ Nonempty (InformativeLocalization α M loc) := by
  rintro ⟨iloc⟩
  exact (hα iloc.toDistinguishingStructure.yes_witness.choose).elim

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `localization_is_derived` (any localization of a generated arena pulls back to
   a *derived* distinguishing structure, via `brute_free`); `no_underived_informative_localization` /
   `no_underived_localization_of_primitive` (hence no underived localization of Everything);
   `move4_recovered_on_ambient` (empty-ambient base case = original Move 4).

2. **What this extends.** Move 4's reach: from "Nothing cannot be localized" to "Everything cannot be
   localized by an underived distinction." The same `GPNStrongPropagation.brute_free` lever, reusing Move
   4's *sound* pullback `toDistinguishingStructure` (NOT the discharged `source` lift — that recurs nowhere;
   verified by sweep).

3. **HONEST — not an anti-pattern fix.** The original `Move4_no_informative_localization` was already sound
   (the `InformativeLocalization` it refutes genuinely carries domain-witnesses). This module is a faithful
   *generalization* (Nothing → Everything), not a correction. The derived/underived split is the same
   honest residual as elsewhere (`gen.Derived`), a pure RET-native notion.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms localization_is_derived
#print axioms no_underived_informative_localization
#print axioms move4_recovered_on_ambient

end RET.Convergence.Move4LocalizationToEverything
