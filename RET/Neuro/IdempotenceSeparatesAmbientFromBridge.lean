/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.IdempotenceSeparatesAmbientFromBridge — the bedrock's four endomorphisms carry two
  discriminating columns, a fixed locus and idempotence; the ambient and the bridge share a locus
  and are separated by idempotence ALONE; the radial pole and the bridge share non-idempotence and
  are separated by the locus ALONE; so neither column is redundant and the four are separated

## What this closes

`IRCVertexSelfRelations` gives the four loci their endomorphisms and proves three of the four
idempotence facts — `isoSelfRel_idempotent`, `radSelfRel_not_idempotent`, `ambientFace_idempotent`.
The fourth, for `bridgeSelfRel`, is not stated anywhere. Reading the four as a discriminating table
therefore leaves one cell blank, and a table with a blank cell cannot be checked for independence:
one cannot ask whether a column is doing work without knowing its values.

The blank is not cosmetic. `ambientFace` and `bridgeSelfRel` have **the same fixed locus**
(`ambient_and_bridge_share_a_locus`, proved below), so before the cell is filled the two are
separated by nothing at all in this bundle. Filling it is what makes them two.

## What the cell is

`bridgeSelfRel = radSelfRel ∘ isoSelfRel` inherits the radial factor's displacement multiplier, so
its real part is `½ + φ²(z.re − ½)` and iterating multiplies by `φ²` again. An idempotent face's
multiplier is `0` or `1` and `φ²` is neither, so the bridge accumulates exactly as the radial pole
does: **not idempotent** (`bridgeSelfRel_not_idempotent`).

That leaves the two columns reading

  > `isoSelfRel`    — fixed on the lattice        — idempotent
  > `radSelfRel`    — fixed on the line           — not idempotent
  > `bridgeSelfRel` — fixed on lattice ∧ line     — not idempotent
  > `ambientFace`   — fixed on lattice ∧ line     — idempotent

and the two separations that make both columns necessary are the two pairs that agree in one column:
ambient/bridge agree in locus and differ in idempotence; radial/bridge agree in non-idempotence and
differ in locus (`both_columns_are_necessary`). Neither column can be dropped.

## The graph column, and the hypothesis that was not needed

`ScopeIsIndexedByTheVertex.mediates_iff_bridge` is stated as `∀ m, m ≠ Vertex.A → (Mediates m ↔ m =
Vertex.B)`, so the ambient's value in that column is excluded by hypothesis rather than computed.
It is computable: no forward generator step enters the ambient, so `¬ Mediates Vertex.A`
(`ambient_does_not_mediate`), and therefore the hypothesis is removable outright —
`mediates_holds_at_every_vertex` states the same iff over **all four** vertices.

## Honest scope

F (0-sorry, no `native_decide`, this module): the bridge's real and imaginary parts; its
non-idempotence; the ambient's fixed locus and that it is exactly the bridge's; the two
single-column separations and the assembled necessity of both columns; the four-way separation on
the endomorphisms; that the ambient does not mediate; and the hypothesis-free form of
`mediates_iff_bridge`.

**Stated on the endomorphisms and on the graph, never across them.** The two columns proved here
live on `ℂ → ℂ` maps; the mediation column lives on `Vertex`. This module does not weld them, and in
particular does not use — or repair — the attachment of a register to a pole that
`IRCVertexSelfRelations`' honest scope flags as a reading. A four-row table indexed by loci would
need that weld; nothing below is such a table.

NOT claimed: any ionic content. No domain term occurs in any statement, and nothing here attaches an
occupant to a locus. Whether a bundle admits exactly one occupant is a separate question and is not
touched.
-/

import RET.Neuro.IRCVertexSelfRelations
import RET.Neuro.ScopeIsIndexedByTheVertex
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.IdempotenceSeparatesAmbientFromBridge

open Complex
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)
open RET.Convergence.TheIdentificationIsTheCollapse (phiSq_is_not_idempotent)
open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)
open RET.Neuro.ScopeIsIndexedByTheVertex (Mediates ReceivesFromWithin SendsWithin)
open RET.Neuro.IRCVertexSelfRelations

/-! ## §1 — the bridge's coordinates -/

/-- **F — the bridge's real part is the radial pole's.** The composite inherits the radial factor's
displacement multiplier, since the isometric factor leaves the real coordinate alone. -/
theorem bridgeSelfRel_re (z : ℂ) :
    (bridgeSelfRel z).re = 1 / 2 + phi ^ 2 * (z.re - 1 / 2) := by
  show (radSelfRel (isoSelfRel z)).re = _
  rw [radSelfRel_re, isoSelfRel_re]

/-- **F — and its imaginary part is the isometric pole's**, since the radial factor leaves the
imaginary coordinate alone. -/
theorem bridgeSelfRel_im (z : ℂ) :
    (bridgeSelfRel z).im = pitch * (round (z.im / pitch) : ℝ) := by
  show (radSelfRel (isoSelfRel z)).im = _
  rw [radSelfRel_im, isoSelfRel_im]

/-! ## §2 — THE MISSING CELL: the bridge is not idempotent -/

/-- **F — the bridge accumulates.** Were it idempotent, `bridgeSelfRel 0` would be one of its own
fixed points, hence on the line; but its real part is `½ + φ²(0 − ½)`, which is `½` only if
`φ² = 0`. So the bridge inherits the radial pole's non-idempotence — repeating it is more data.

This is the cell `IRCVertexSelfRelations` leaves blank, and §3 shows it is the only thing separating
the bridge from the ambient. -/
theorem bridgeSelfRel_not_idempotent :
    ¬ (∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z) := by
  intro h
  obtain ⟨hre, -⟩ := (bridgeSelfRel_fixed_iff (bridgeSelfRel 0)).mp (h 0)
  rw [bridgeSelfRel_re] at hre
  have hz : ((0 : ℂ)).re = 0 := rfl
  rw [hz] at hre
  have hphi : phi ^ 2 = 0 := by nlinarith [hre]
  exact phiSq_is_not_idempotent.1 hphi

/-! ## §3 — the ambient's fixed locus IS the bridge's -/

/-- **F — the ambient's face is fixed exactly on the bridge's locus.** Its real part is `½`
identically and its imaginary part is the isometric rounding, so it fixes a point precisely when
that point is on the line and on the lattice — which is `bridgeSelfRel_fixed_iff`'s condition. -/
theorem ambientFace_fixed_iff (z : ℂ) :
    ambientFace z = z ↔ (z.re = 1 / 2 ∧ ∃ n : ℤ, z.im = (n : ℝ) * pitch) := by
  constructor
  · intro h
    have hre : (ambientFace z).re = z.re := by rw [h]
    have him : (ambientFace z).im = z.im := by rw [h]
    rw [ambientFace_re] at hre
    rw [ambientFace_im] at him
    refine ⟨hre.symm, ⟨round (z.im / pitch), ?_⟩⟩
    linarith [him]
  · rintro ⟨hre, hlat⟩
    exact ambient_fixes_the_bridge_locus z ((bridgeSelfRel_fixed_iff z).mpr ⟨hre, hlat⟩)

/-- **F — SO THE AMBIENT AND THE BRIDGE SHARE A FIXED LOCUS**, exactly. In the locus column they are
indistinguishable. -/
theorem ambient_and_bridge_share_a_locus (z : ℂ) :
    ambientFace z = z ↔ bridgeSelfRel z = z := by
  rw [ambientFace_fixed_iff, bridgeSelfRel_fixed_iff]

/-! ## §4 — both columns are necessary -/

/-- **F — the ambient and the bridge are separated by idempotence ALONE.** They agree in the locus
column and differ in the other, so dropping the idempotence column would collapse two loci into
one. -/
theorem ambient_bridge_separated_by_idempotence :
    (∀ z : ℂ, ambientFace z = z ↔ bridgeSelfRel z = z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) ∧
    ¬ (∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z) :=
  ⟨ambient_and_bridge_share_a_locus, ambientFace_idempotent, bridgeSelfRel_not_idempotent⟩

/-- **F — the radial pole and the bridge are separated by the LOCUS alone.** Both are
non-idempotent, and the radial pole fixes a point the bridge does not — on the line, off the
lattice. So dropping the locus column would collapse a different pair. -/
theorem radial_bridge_separated_by_locus :
    ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) ∧
    ¬ (∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z) ∧
    (∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z) :=
  ⟨radSelfRel_not_idempotent, bridgeSelfRel_not_idempotent,
   bridge_strictly_finer_than_radial⟩

/-- **F (assembled) — neither column is redundant.** Each column is the sole separator of some pair:
idempotence separates the ambient from the bridge, and the fixed locus separates the radial pole
from the bridge. A bundle missing either column fails to distinguish two of the four. -/
theorem both_columns_are_necessary :
    ((∀ z : ℂ, ambientFace z = z ↔ bridgeSelfRel z = z) ∧
      (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) ∧
      ¬ (∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z)) ∧
    (¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) ∧
      (∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z)) :=
  ⟨ambient_bridge_separated_by_idempotence,
   ⟨radSelfRel_not_idempotent, bridge_strictly_finer_than_radial⟩⟩

/-! ## §5 — the idempotence column, complete -/

/-- **F — all four values, now stated together.** The isometric pole and the ambient repeat without
gain; the radial pole and the bridge cannot fail to build on themselves. -/
theorem the_idempotence_column :
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    ¬ (∀ z : ℂ, radSelfRel (radSelfRel z) = radSelfRel z) ∧
    ¬ (∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) :=
  ⟨isoSelfRel_idempotent, radSelfRel_not_idempotent, bridgeSelfRel_not_idempotent,
   ambientFace_idempotent⟩

/-- **F — and the locus column, complete.** Lattice, line, their intersection, and — the ambient —
that same intersection. -/
theorem the_locus_column :
    (∀ z : ℂ, isoSelfRel z = z ↔ ∃ n : ℤ, z.im = (n : ℝ) * pitch) ∧
    (∀ z : ℂ, radSelfRel z = z ↔ z.re = 1 / 2) ∧
    (∀ z : ℂ, bridgeSelfRel z = z ↔ (radSelfRel z = z ∧ isoSelfRel z = z)) ∧
    (∀ z : ℂ, ambientFace z = z ↔ bridgeSelfRel z = z) :=
  ⟨isoSelfRel_fixed_iff, radSelfRel_fixed_iff, bridge_is_both_poles,
   ambient_and_bridge_share_a_locus⟩

/-! ## §6 — the graph column's excluded cell, and the hypothesis that was not needed -/

/-- **F — the ambient does not mediate.** No forward generator step enters it, so the first conjunct
of `Mediates` fails there. Decided over the shipped skeleton. -/
theorem ambient_does_not_mediate : ¬ Mediates Vertex.A := by decide

/-- **F — so `mediates_iff_bridge`'s hypothesis is removable.** The shipped statement excludes the
ambient by hypothesis; the iff in fact holds at **every** vertex, the ambient included, because both
sides are false there. The graph column's blank cell was a scoping artifact, not an open. -/
theorem mediates_holds_at_every_vertex : ∀ m : Vertex, (Mediates m ↔ m = Vertex.B) := by decide

/-! ## §7 — the four are separated -/

/-- **F (capstone) — the bedrock's four endomorphisms are pairwise distinguished by two columns,
and neither column can be dropped.**

(i) The bridge's coordinates are the radial pole's real part and the isometric pole's imaginary
part, so it inherits the radial multiplier and is **not idempotent** — the cell
`IRCVertexSelfRelations` leaves blank.
(ii) The ambient's face is fixed exactly on the bridge's locus, so in the locus column the two are
indistinguishable and (i) is the only thing separating them.
(iii) Dually the radial pole and the bridge are both non-idempotent and are separated by the locus
alone.
(iv) Hence both columns are necessary, and with both the four maps carry four distinct profiles:
lattice/idempotent, line/not, intersection/not, intersection/idempotent.
(v) On the graph side the ambient does not mediate, and `mediates_iff_bridge` holds without its
`m ≠ Vertex.A` hypothesis. -/
theorem idempotence_separates_ambient_from_bridge :
    (∀ z : ℂ, (bridgeSelfRel z).re = 1 / 2 + phi ^ 2 * (z.re - 1 / 2)) ∧
    (¬ ∀ z : ℂ, bridgeSelfRel (bridgeSelfRel z) = bridgeSelfRel z) ∧
    (∀ z : ℂ, ambientFace z = z ↔ bridgeSelfRel z = z) ∧
    (∀ z : ℂ, ambientFace (ambientFace z) = ambientFace z) ∧
    (∃ z : ℂ, radSelfRel z = z ∧ bridgeSelfRel z ≠ z) ∧
    (∀ z : ℂ, isoSelfRel (isoSelfRel z) = isoSelfRel z) ∧
    (¬ Mediates Vertex.A) ∧
    (∀ m : Vertex, (Mediates m ↔ m = Vertex.B)) :=
  ⟨bridgeSelfRel_re, bridgeSelfRel_not_idempotent, ambient_and_bridge_share_a_locus,
   ambientFace_idempotent, bridge_strictly_finer_than_radial, isoSelfRel_idempotent,
   ambient_does_not_mediate, mediates_holds_at_every_vertex⟩

/-! ## Axiom footprint -/

#print axioms bridgeSelfRel_re
#print axioms bridgeSelfRel_im
#print axioms bridgeSelfRel_not_idempotent
#print axioms ambientFace_fixed_iff
#print axioms ambient_and_bridge_share_a_locus
#print axioms ambient_bridge_separated_by_idempotence
#print axioms radial_bridge_separated_by_locus
#print axioms both_columns_are_necessary
#print axioms the_idempotence_column
#print axioms the_locus_column
#print axioms ambient_does_not_mediate
#print axioms mediates_holds_at_every_vertex
#print axioms idempotence_separates_ambient_from_bridge

end RET.Neuro.IdempotenceSeparatesAmbientFromBridge
