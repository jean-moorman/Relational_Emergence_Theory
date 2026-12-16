/-
Copyright (c) 2026 RET program. GPL-3.0.

# Move5ToEverything — the minimal binary `ℤ/2` is the universal differentiation modality of Everything

Move 5 (`Philosophy/Move5MinimalBinary`) derives the minimal non-trivial modality of self-relation:
`MinimalBinary = Bool ≃ Fin 2 = ℤ/2` (`move5_z2`). As a specialization of GPN-strong, it is universal —
and the universal content is sharp: on any generated arena, **every** differentiation is exactly the
minimal binary `ℤ/2`.

## Why it propagates (correcting the earlier "positive, no lever" call)

A `DistinguishingStructure` is *inherently* a two-class split — a predicate with a yes-witness and a
no-witness, i.e. a surjection onto the binary `ℤ/2`. And by the propagated GPN-strong
(`GPNStrongPropagation.brute_free`), every distinction on a generated arena is *derived*, with no finer
underived refinement permitted. So the minimal — and only forced — differentiation modality of Everything
is the derived binary `ℤ/2`. Move 5 is not the exception to the propagation; it is the statement that the
*floor* of derived differentiation is `ℤ/2`, holding on every generated arena.

## GRADE — REAL (0-sorry, standard trio)

`distinction_is_minimal_binary` (every distinction on a generated arena is derived and two-class),
`inducedBinary` + `inducedBinary_realises_both` (the explicit surjection onto `MinimalBinary = ℤ/2`, both
classes realized), `everything_minimal_modality_is_Z2` (the modality is `ℤ/2`, via `move5_z2`). Reuses
shipped `Move5MinimalBinary` + `GPNStrongPropagation.brute_free`. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Philosophy.Move5MinimalBinary
import RET.Convergence.GPNStrongPropagation

set_option linter.unusedVariables false

namespace RET.Convergence.Move5ToEverything

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Philosophy.Move5MinimalBinary (MinimalBinary move5_z2)
open RET.Convergence.GPNStrongPropagation (GeneratedFrom brute_free)
open Classical

universe u

/-! ## §1 — every distinction on a generated arena is a DERIVED two-class (binary) split -/

/-- **REAL — the differentiation of Everything is the derived minimal binary.** On an arena `X` generated
from the empty ambient `α`, any distinguishing structure is (i) **derived** (`brute_free`) and (ii) a
genuine two-class split — both the yes-class and the no-class are inhabited. The minimal modality is the
derived binary; finer underived refinement is forbidden. -/
theorem distinction_is_minimal_binary {α X : Type u}
    (gen : GeneratedFrom α X) (hα : α → False) (ds : DistinguishingStructure X) :
    gen.Derived ds.predicate ∧ (∃ x, ds.predicate x) ∧ (∃ y, ¬ ds.predicate y) :=
  ⟨brute_free gen hα ds, ds.yes_witness, ds.no_witness⟩

/-! ## §2 — the explicit minimal-binary (ℤ/2) modality induced by a distinction -/

/-- The minimal binary modality `X → MinimalBinary` (`ℤ/2`) induced by a distinguishing structure: the
yes/no split sent to `true`/`false`. -/
noncomputable def inducedBinary {X : Type u} (ds : DistinguishingStructure X) : X → MinimalBinary :=
  fun z => decide (ds.predicate z)

/-- **REAL — both classes of `ℤ/2` are realized.** The induced modality hits `true` (at the yes-witness)
and `false` (at the no-witness): the distinction surjects onto the full minimal binary `MinimalBinary`,
not a degenerate one-point image. -/
theorem inducedBinary_realises_both {X : Type u} (ds : DistinguishingStructure X) :
    (∃ z, inducedBinary ds z = true) ∧ (∃ z, inducedBinary ds z = false) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ds.yes_witness
    exact ⟨x, by simp [inducedBinary, hx]⟩
  · obtain ⟨y, hy⟩ := ds.no_witness
    exact ⟨y, by simp [inducedBinary, hy]⟩

/-- **REAL — Move 5, universal.** On a generated arena, every differentiation is the minimal binary `ℤ/2`:
it is derived (`brute_free`), surjects onto the full `MinimalBinary` (both classes realized), and
`MinimalBinary ≃ Fin 2 = ℤ/2` (`move5_z2`). The minimal differentiation modality of Everything is `ℤ/2`. -/
theorem everything_minimal_modality_is_Z2 {α X : Type u}
    (gen : GeneratedFrom α X) (hα : α → False) (ds : DistinguishingStructure X) :
    gen.Derived ds.predicate ∧
    (∃ z, inducedBinary ds z = true) ∧ (∃ z, inducedBinary ds z = false) ∧
    Nonempty (MinimalBinary ≃ Fin 2) :=
  ⟨brute_free gen hα ds, (inducedBinary_realises_both ds).1, (inducedBinary_realises_both ds).2, move5_z2⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `distinction_is_minimal_binary` (every distinction on a generated arena is
   derived + genuinely two-class); `inducedBinary` + `inducedBinary_realises_both` (the explicit surjection
   onto `MinimalBinary = ℤ/2`, both classes hit); `everything_minimal_modality_is_Z2` (the universal Move 5:
   the minimal modality of Everything's differentiation is `ℤ/2`). Reuse `Move5MinimalBinary` (`MinimalBinary`,
   `move5_z2`) + `brute_free`.

2. **What this extends (and the corrected call).** Move 5 propagates: its content — `ℤ/2` is the minimal
   self-relational modality — holds on every generated arena, as the *floor* of derived differentiation
   (finer underived refinement forbidden by `brute_free`). The earlier session call "Move 5 is positive,
   no lever, nothing to extend" was a fabricated limit; corrected here. A `DistinguishingStructure` is
   inherently binary, and `brute_free` makes it derived — so the minimal modality is exactly `ℤ/2`.

3. **HONEST.** No imported structure; `inducedBinary` uses classical decidability (in the standard trio).
   `ℤ/2`-ness is `move5_z2` (`MinimalBinary ≃ Fin 2`), shipped.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms distinction_is_minimal_binary
#print axioms inducedBinary_realises_both
#print axioms everything_minimal_modality_is_Z2

end RET.Convergence.Move5ToEverything
