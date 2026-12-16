/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.DiagonalKindsAreMirrorFaces — the order-3 and order-6 kinds on a diagonal axis are
  one generator pair on the two faces of the minimal binary, so the within-diagonal split's
  ground reference is 1 : 1, forced by the mirror bijection

The within-diagonal genesis split (o3 : o6) had been recorded as "dynamics-dependent with no
offline measure".  That was a wall: the reference is derivable, and the split is not a new
quantity at all.

**The structure.**  On a diagonal axis the four elements are an order-6 inverse pair and an
order-3 inverse pair, and composing with the centre exchanges them while preserving the axis
(`mirror_swaps_the_diagonal_kinds`): for order-6 `q`, `q³` is the centre, so `−q = q⁴` has
order 3, and conversely.  The two kinds are one pair of channel generators presented on the two
faces — order 6 the preserving face (`0 < re`, nearer the identity pole), order 3 the reversing
face (`re < 0`, nearer the mirror pole), which is the sector structure
(`MirrorSectorsOfModulation`) restated per axis (`diagonal_kind_is_the_face`).

**The reference.**  The mirror is a bijection between the kinds
(`diagonal_kinds_are_equinumerous`, 8 = 8; the σ-level table carries 56 = 56), so the ground
reference of the born-kind split is exactly 1 : 1 — any other reference would privilege a pole
of the minimal binary, which No-Privileged-Selection bars and the mirror symmetry refutes.

**The reading (identified, not proved here).**  The split is the orientation character held in
birth-fixed types: the SLOW face register.  The per-closure character stream is the same ℤ/2
at the event timescale; a genesis deviation from 1 : 1 is standing face content written into
the population's composition — the developmental register of the same object the deck's mod-2
coordinate reads per closure.  Mirror-balance in any single independent contributor slot forces
the null exactly, since `−(xy) = (−x)·y`.
-/

import RET.Neuro.TwoTAxisCount
import RET.Neuro.TwoTGateWidths
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.DiagonalKindsAreMirrorFaces

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Neuro.TwoTAxisCount (imZero canonAxis)

/-! ## §1 — the mirror exchanges the kinds and preserves the axis -/

/-- **Composing with the centre swaps order 6 and order 3 on every diagonal axis, preserving
the axis.**  The o3 pair is the mirror image of the o6 pair: one generator pair, two faces. -/
theorem mirror_swaps_the_diagonal_kinds :
    ∀ q ∈ units, imZero q = false →
      canonAxis (mul negOne q) = canonAxis q ∧
      (order q = 6 → order (mul negOne q) = 3) ∧
      (order q = 3 → order (mul negOne q) = 6) := by decide

/-- **The mirror is an involution on the units**, so the swap is a bijection between the
kinds, not merely a map. -/
theorem mirror_is_an_involution : ∀ q ∈ units, mul negOne (mul negOne q) = q := by decide

/-! ## §2 — hence the kinds are equinumerous: the reference is 1 : 1 -/

/-- **Eight of each.**  Forced by the bijection; the ground reference of the within-diagonal
split is exactly 1 : 1, and any other reference would privilege a pole of the minimal
binary. -/
theorem diagonal_kinds_are_equinumerous :
    (units.filter (fun q => decide (order q = 3))).length = 8 ∧
    (units.filter (fun q => decide (order q = 6))).length = 8 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §3 — the kind IS the face -/

/-- **On the diagonal axes, kind and face are one label**: order 6 exactly on the preserving
face, order 3 exactly on the reversing face.  The within-diagonal split is a face census — the
orientation character held in birth-fixed types. -/
theorem diagonal_kind_is_the_face :
    ∀ q ∈ units, imZero q = false →
      ((0 < q.a ↔ order q = 6) ∧ (q.a < 0 ↔ order q = 3)) := by decide

/-! ## §4 — capstone -/

/-- **The within-diagonal split's reference is forced.**
(i) The mirror exchanges the two diagonal kinds and preserves every axis, involutively.
(ii) Hence the kinds are equinumerous — the ground reference is 1 : 1.
(iii) The kind is the face, so the split is the orientation character at the developmental
timescale: deviation from 1 : 1 is standing face content, never noise and never a free
parameter. -/
theorem diagonal_kinds_are_mirror_faces :
    (∀ q ∈ units, imZero q = false →
      canonAxis (mul negOne q) = canonAxis q ∧
      (order q = 6 → order (mul negOne q) = 3) ∧
      (order q = 3 → order (mul negOne q) = 6)) ∧
    (∀ q ∈ units, mul negOne (mul negOne q) = q) ∧
    ((units.filter (fun q => decide (order q = 3))).length = 8 ∧
      (units.filter (fun q => decide (order q = 6))).length = 8) ∧
    (∀ q ∈ units, imZero q = false →
      ((0 < q.a ↔ order q = 6) ∧ (q.a < 0 ↔ order q = 3))) :=
  ⟨mirror_swaps_the_diagonal_kinds, mirror_is_an_involution,
   diagonal_kinds_are_equinumerous, diagonal_kind_is_the_face⟩

/-! ## Axiom footprint -/

#print axioms mirror_swaps_the_diagonal_kinds
#print axioms mirror_is_an_involution
#print axioms diagonal_kinds_are_equinumerous
#print axioms diagonal_kind_is_the_face
#print axioms diagonal_kinds_are_mirror_faces

end RET.Neuro.DiagonalKindsAreMirrorFaces
