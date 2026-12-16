/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheArenaIsTheReturnDoubling — two legs are one closure, and that closure is the arena's two lattice
  generators: one rung, measured from the source, and one winding, which the sink identifies

## The tie

Two legs are one closure, `legStep + legStep = 1 + pitch·i`
(`TheArrowsEndsForceTheReflection.two_legs_are_one_closure`), and that is `rungGen + windGen`, the two
generators of the arena's lattice (`two_legs_are_the_arena_generators`). The closure is a lattice point
(`two_legs_are_a_lattice_point`), and the two generators are `ℝ`-independent
(`ArenaIsTheTwoRegisterLattice.generators_are_independent`).

## The radial generator: the bridge's relation to the source

The forward leg out of the source loses nothing: it is injective at every carrier
(`TheSinkReadingIsTheSourceReading.the_flow_loses_nothing`). The closure's depth part is the sink's
degree less the source's, `1 − 0 = 1` (`the_closures_depth_is_the_ends_difference`), which is
`rungGen`; it reads as one rung, `φ²` (`the_rung_reads_phi_sq`).

## The isometric generator: the bridge's relation into the sink

The points that read as the sink are exactly `1 + n·windGen`
(`the_sink_identifies_the_windings`, from `TheArrowsEndsForceTheReflection.reads_as_the_sink_iff`), and
the closure reads as the sink (`two_legs_read_as_the_sink`). `windGen` reads as `1`
(`the_winding_reads_one`).
-/

import RET.Convergence.TheArrowsEndsForceTheReflection
import RET.Convergence.ArenaIsTheTwoRegisterLattice
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheArenaIsTheReturnDoubling

universe u

open RET.Philosophy.PriorityFromInitiality (Source Sink initialMap)
open RET.Philosophy.MinimalityIsTheArrowsTwoEnds (source_degree sink_degree)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch spiralRead)
open RET.Convergence.ArenaIsTheTwoRegisterLattice
  (rungGen windGen IsLatticePoint generators_are_independent windGen_is_the_deck)
open RET.Convergence.TheArrowsEndsForceTheReflection
  (legStep two_legs_are_one_closure spiralRead_two_legs reads_as_the_sink_iff the_sink_reads_phi_sq)

/-! ## §1 — the tie -/

/-- **F — two legs are the arena's two generators.** -/
theorem two_legs_are_the_arena_generators : legStep + legStep = rungGen + windGen := by
  rw [two_legs_are_one_closure]
  simp [rungGen, windGen]

/-- **F — so the closure is a lattice point of the arena.** -/
theorem two_legs_are_a_lattice_point : IsLatticePoint (legStep + legStep) :=
  ⟨1, 1, by rw [two_legs_are_the_arena_generators]; push_cast; ring⟩

/-- **F (re-exported) — the two generators are `ℝ`-independent.** -/
theorem the_generators_are_independent (a b : ℝ) (h : a • rungGen + b • windGen = 0) :
    a = 0 ∧ b = 0 :=
  generators_are_independent a b h

/-! ## §2 — the radial generator: the bridge's relation to the source -/

/-- **F (re-exported) — the forward leg out of the source loses nothing.** -/
theorem the_flow_loses_nothing (β : Type u) : Function.Injective (initialMap β) :=
  RET.Convergence.TheSinkReadingIsTheSourceReading.the_flow_loses_nothing β

/-- **F — the closure's depth part is the sink's degree less the source's**, which is `rungGen`. -/
theorem the_closures_depth_is_the_ends_difference :
    (legStep + legStep).re = (Fintype.card Sink.{0} : ℝ) - (Fintype.card Source.{0} : ℝ) ∧
    (legStep + legStep).re = rungGen.re := by
  rw [two_legs_are_one_closure, sink_degree, source_degree]
  refine ⟨by simp, by simp [rungGen]⟩

/-- **F — the radial generator reads as one rung, `φ²`.** -/
theorem the_rung_reads_phi_sq :
    spiralRead rungGen =
      ((RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter.phi ^ 2 : ℝ)
        : ℂ) := by
  unfold rungGen; exact the_sink_reads_phi_sq

/-! ## §3 — the isometric generator: the bridge's relation into the sink -/

/-- **F — the points that read as the sink are exactly `1 + n·windGen`.** -/
theorem the_sink_identifies_the_windings (w : ℂ) :
    spiralRead w = spiralRead 1 ↔ ∃ n : ℤ, w = 1 + (n : ℂ) * windGen :=
  reads_as_the_sink_iff w

/-- **F — the closure reads as the sink.** -/
theorem two_legs_read_as_the_sink : spiralRead (legStep + legStep) = spiralRead 1 :=
  (the_sink_identifies_the_windings _).mpr ⟨1, by rw [two_legs_are_one_closure]; simp [windGen]⟩

/-- **F — the isometric generator reads as `1`.** -/
theorem the_winding_reads_one : spiralRead windGen = 1 :=
  (windGen_is_the_deck windGen).mpr ⟨1, by simp⟩

/-! ## §4 — capstone -/

/-- **F (capstone) — the arena is the return doubling.**

(i) Two legs are `rungGen + windGen`, a lattice point of the arena, and the two generators are
`ℝ`-independent.
(ii) The forward leg out of the source is injective at every carrier; the closure's depth part is the
sink's degree less the source's, `rungGen`, and reads as one rung, `φ²`.
(iii) The points that read as the sink are exactly `1 + n·windGen`; the closure reads as the sink;
`windGen` reads as `1`. -/
theorem the_arena_is_the_return_doubling :
    legStep + legStep = rungGen + windGen ∧
    IsLatticePoint (legStep + legStep) ∧
    (∀ a b : ℝ, a • rungGen + b • windGen = 0 → a = 0 ∧ b = 0) ∧
    (∀ β : Type u, Function.Injective (initialMap β)) ∧
    (legStep + legStep).re = (Fintype.card Sink.{0} : ℝ) - (Fintype.card Source.{0} : ℝ) ∧
    (∀ w : ℂ, spiralRead w = spiralRead 1 ↔ ∃ n : ℤ, w = 1 + (n : ℂ) * windGen) ∧
    spiralRead (legStep + legStep) = spiralRead 1 ∧
    spiralRead windGen = 1 :=
  ⟨two_legs_are_the_arena_generators, two_legs_are_a_lattice_point, the_generators_are_independent,
   the_flow_loses_nothing, the_closures_depth_is_the_ends_difference.1,
   the_sink_identifies_the_windings, two_legs_read_as_the_sink, the_winding_reads_one⟩

/-! ## Axiom footprint -/

#print axioms two_legs_are_the_arena_generators
#print axioms two_legs_are_a_lattice_point
#print axioms the_closures_depth_is_the_ends_difference
#print axioms the_rung_reads_phi_sq
#print axioms the_sink_identifies_the_windings
#print axioms two_legs_read_as_the_sink
#print axioms the_winding_reads_one
#print axioms the_arena_is_the_return_doubling

end RET.Convergence.TheArenaIsTheReturnDoubling
