/-
Copyright (c) 2026 RET program. GPL-3.0.

# GeometricClosureCapstone — the whole geometric closure cycle as ONE theorem

The cycle was shipped across eight modules, each with its own capstone. Nothing stated it in one
place, so "is the cycle verified?" had no single answer — it had eight, and a reader had to assemble
them. This module is that single answer: `geometric_closure`, whose statement **is** the cycle.

  > cuboctahedron —flex→ icosahedron —dual→ dodecahedron —flex⁻¹→ rhombic dodecahedron —dual→ cuboctahedron

Nothing new is proved here. Every conjunct is a shipped theorem, re-exported under a section name, so
the capstone is an index that the kernel checks rather than a document that a reader checks. If a
downstream edit breaks any link in the chain, this module fails to compile.

## The seven sections

| § | claim | source module |
|---|---|---|
| 1 | the carrier: twelve concyclic points, one parameter | `JitterbugHalfSystolePassage` |
| 2 | the two forced parameters, and φ as an OUTPUT | `JitterbugHalfSystolePassage` |
| 3 | the two half-turns, typed by register (moved vs preserved) | `ClosureCycleIsRegisterTyped` |
| 4 | the cycle closes, as a Klein four-group | `JitterbugHalfSystolePassage` |
| 5 | the weld lies outside it — and the cycle hosts no return face | `ReturnFaceIsTheSymmetrization` |
| 6 | the configurations ARE the named solids; the golden leg cannot tile | `ConfigurationsAreTheNamedSolids`, `VertexFigureForcesTheRotation` |
| 7 | the bridge is the self-dual body, and it closes only at 3+1 | `BridgeIsTheSelfDualBody`, `BridgeBodyIsAPolytope`, `CompleteFigureIsTheBridgePrinciple` |

## Honest scope

F (0-sorry): every conjunct, by re-export. This module introduces no definition and no new content.

The identifications the cycle still carries are recorded in the artifact
(`drafts/2026-08-14_closure-artifacts/GEOMETRIC_CLOSURE.md`) and are NOT laundered by appearing here:
that the rhombic dodecahedron *does* tile (a space-filling claim, not attempted); and
vertex-transitivity of the twelve points. Nothing below asserts either.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.CompleteFigureIsTheBridgePrinciple
import RET.Convergence.VertexFigureForcesTheRotation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.GeometricClosureCapstone

open RET.Convergence.JitterbugHalfSystolePassage
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress)

/-! ## §1 — the carrier: one parameter, twelve concyclic points -/

theorem the_carrier :
    (∀ {t a b : ℝ}, a ^ 2 = 1 → b ^ 2 = t ^ 2 →
      n2 0 a b = 1 + t ^ 2 ∧ n2 b 0 a = 1 + t ^ 2 ∧ n2 a b 0 = 1 + t ^ 2) ∧
    (∀ t : ℝ, d2 0 1 t t 0 1 = 2 * t ^ 2 - 2 * t + 2) ∧
    (∀ t : ℝ, d2 0 1 t 0 (-1) t = 4) :=
  ⟨fun ha hb => verts_concyclic ha hb, cross_sq, shortSide_sq⟩

/-! ## §2 — the two forced parameters; φ is an OUTPUT of regularity -/

theorem the_two_parameters :
    (∀ t : ℝ, Equilibrium t ↔ t = 1) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ t ^ 2 = t + 1) ∧
    (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = phi)) ∧
    (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
    (Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2) ∧
    (¬ Equilibrium (Real.sqrt phi) ∧ ¬ AllEdgesEqual (Real.sqrt phi)) :=
  ⟨equilibrium_iff, allEdgesEqual_iff_golden, fun t ht => allEdgesEqual_iff_phi ht,
   passage_endpoints.1, passage_is_half_systole, midpoint_is_neither⟩

/-! ## §3 — the two half-turns, typed by register -/

open RET.Convergence.ClosureCycleIsRegisterTyped (addr param)

theorem the_two_half_turns :
    (∀ c : Corner, addr (dualOp c) = addr c) ∧
    (∀ c : Corner, addr (flexOp c) ≠ addr c) ∧
    (∀ c : Corner, addr (flexOp c) = 1 / 2 - addr c) ∧
    (∀ c : Corner, addr c ≠ 1 / 4) ∧
    (∀ c : Corner, flexOp c ≠ c) ∧
    (∀ c : Corner, (dualOp c).count = dual c.count) :=
  ⟨RET.Convergence.ClosureCycleIsRegisterTyped.dualOp_preserves_addr,
   RET.Convergence.ClosureCycleIsRegisterTyped.flexOp_moves_addr,
   RET.Convergence.ClosureCycleIsRegisterTyped.flexOp_is_reflection_about_the_quarter,
   RET.Convergence.ClosureCycleIsRegisterTyped.no_corner_at_the_quarter,
   RET.Convergence.ClosureCycleIsRegisterTyped.flexOp_fixedPointFree_derived,
   count_dualOp⟩

/-! ## §4 — the cycle closes, as a Klein four-group -/

theorem the_cycle_closes :
    (∀ c : Corner, dualOp (flexOp (dualOp (flexOp c))) = c) ∧
    (flexOp Corner.equilibriumPrimal = Corner.goldenPrimal ∧
      dualOp Corner.goldenPrimal = Corner.goldenDual ∧
      flexOp Corner.goldenDual = Corner.equilibriumDual ∧
      dualOp Corner.equilibriumDual = Corner.equilibriumPrimal) ∧
    (∀ c : Corner, dualOp (flexOp c) = flexOp (dualOp c)) ∧
    (∀ c : Corner, flexOp (flexOp c) = c ∧ dualOp (dualOp c) = c ∧ twistOp (twistOp c) = c) ∧
    (∀ c : Corner, flexOp c ≠ c ∧ dualOp c ≠ c ∧ twistOp c ≠ c) ∧
    (dual cubocta = rhombicDodeca ∧ dual icosa = dodeca) :=
  ⟨full_cycle_closes, cycle_visits_all_four, commuting_square,
   fun c => ⟨(ops_involutive c).1, (ops_involutive c).2, twist_involutive c⟩,
   ops_fixed_point_free, ⟨dual_cubocta, dual_icosa⟩⟩

/-! ## §5 — the weld lies OUTSIDE the cycle -/

theorem the_weld_is_outside :
    (∀ c : Corner, ¬ SelfDual c.count) ∧
    (SelfDual Platonic.tetra.count) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) ∧
    (∀ C : Corner → Corner,
      ¬ RET.Convergence.ReturnFaceIsTheSymmetrization.IsReturnFace dualOp C) ∧
    (RET.Convergence.ReturnFaceIsTheSymmetrization.Weld dualOp = (∅ : Set Corner)) ∧
    (¬ ∀ c : Corner, dualOp (dualOp c) = dualOp c) :=
  ⟨RET.Convergence.ReturnFaceIsTheSymmetrization.no_corner_selfDual_derived,
   tetra_selfDual, unique_selfDual,
   RET.Convergence.ReturnFaceIsTheSymmetrization.corner_cycle_has_no_returnFace,
   RET.Convergence.ReturnFaceIsTheSymmetrization.cycle_welds_are_empty.2.1,
   RET.Convergence.ClosureCycleIsRegisterTyped.no_half_turn_is_idempotent.2.1⟩

/-! ## §6 — the configurations are the named solids; the golden leg cannot tile -/

open RET.Neuro.BinaryTetrahedralUnits (units)
open RET.Neuro.TwoTGateWidths (order)

theorem the_named_solids_and_the_tiling_obstruction :
    (12 * 4 / 2 = cubocta.E ∧ 12 * 5 / 2 = icosa.E) ∧
    (cubocta.V = 12 ∧ icosa.V = 12) ∧
    (2 * phi ^ 2 - 2 * phi + 2 = 4) ∧
    (∀ t : ℝ, AllEdgesEqual t ↔ 2 * t ^ 2 - 2 * t + 2 = 4) ∧
    (∀ t : ℝ, 1 ≤ t → t ≤ phi → 2 * t ^ 2 - 2 * t + 2 ≤ 4) ∧
    (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
    (∀ q ∈ units, order q ≠ 5) ∧
    ((4 : ℕ) ∈ [1, 2, 3, 4, 6] ∧ (5 : ℕ) ∉ [1, 2, 3, 4, 6]) :=
  ⟨⟨RET.Convergence.ConfigurationsAreTheNamedSolids.edge_count_at_equilibrium,
    RET.Convergence.ConfigurationsAreTheNamedSolids.edge_count_at_golden⟩,
   RET.Convergence.ConfigurationsAreTheNamedSolids.vertex_counts,
   RET.Convergence.ConfigurationsAreTheNamedSolids.cross_eq_short_at_phi,
   RET.Convergence.ConfigurationsAreTheNamedSolids.degree_jump_is_the_regularity_condition,
   fun t h1 h2 => (RET.Convergence.ConfigurationsAreTheNamedSolids.cross_is_minimal h1 h2).1,
   RET.Convergence.ConfigurationsAreTheNamedSolids.realized_orders,
   RET.Convergence.ConfigurationsAreTheNamedSolids.five_is_not_realized,
   ⟨RET.Convergence.ConfigurationsAreTheNamedSolids.equilibrium_degree_is_realized,
    RET.Convergence.ConfigurationsAreTheNamedSolids.golden_degree_is_not_realized⟩⟩

/-- The degree→rotation step, with no crystallographic import. -/
theorem the_vertex_figure_forces_the_rotation :
    (∀ R m a b c p q r : ℝ, n2 a b c = R → n2 p q r = R → d2 a b c p q r = m →
      RET.Convergence.VertexFigureForcesTheRotation.ip a b c p q r = R - m / 2) ∧
    (∀ (r z : ℂ), z ≠ 0 → ∀ k : ℕ, r ^ k * z = z → r ^ k = 1) ∧
    (∀ k : ℕ, k ≠ 0 →
      IsPrimitiveRoot (RET.Convergence.VertexFigureForcesTheRotation.zeta k) k) :=
  ⟨fun _ _ _ _ _ _ _ _ hx hv hd =>
      RET.Convergence.VertexFigureForcesTheRotation.neighbours_are_coplanar hx hv hd,
   fun _ _ hz _ h =>
      RET.Convergence.VertexFigureForcesTheRotation.closure_gives_root_of_unity hz h,
   RET.Convergence.VertexFigureForcesTheRotation.zeta_is_primitive_root⟩

/-! ## §7 — the bridge: one binary per register, self-dual, closing only at 3+1 -/

open RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph (Vertex)

theorem the_bridge_body :
    (∀ f : Corner → ZMod 2,
      (∀ c, f (dualOp c) = f c + 1) → (∀ c, f (flexOp c) = f c) →
      ∀ c, f c = f Corner.equilibriumPrimal +
        RET.Convergence.BridgeIsTheSelfDualBody.legOf c) ∧
    (Function.Bijective (fun c : Corner =>
      (RET.Convergence.BridgeIsTheSelfDualBody.scaleBit c,
       RET.Convergence.BridgeIsTheSelfDualBody.legOf c))) ∧
    (Fintype.card Vertex = 4) ∧
    (∀ u v : Vertex, u ≠ v → RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v) ∧
    (∀ R : RET.Convergence.CompleteFigureIsTheBridgePrinciple.Figure,
      RET.Convergence.CompleteFigureIsTheBridgePrinciple.Unprivileged R →
      (∀ u v : Vertex, u ≠ v → R u v) ∨ (∀ u v : Vertex, u ≠ v → ¬ R u v)) ∧
    (∀ n : ℕ, euler (RET.Convergence.BridgeBodyIsAPolytope.simplexCount n) = 2 ↔ n = 4) ∧
    (SelfDual (RET.Convergence.BridgeBodyIsAPolytope.simplexCount 4)) ∧
    (RET.Convergence.BridgeBodyIsAPolytope.simplexCount 4 = Platonic.tetra.count) :=
  ⟨fun f hd hf c => RET.Convergence.BridgeIsTheSelfDualBody.register_face_determined f hd hf c,
   RET.Convergence.BridgeIsTheSelfDualBody.faces_coordinatise,
   RET.Convergence.BridgeBodyIsAPolytope.vertex_card_is_four,
   RET.Convergence.CompleteFigureIsTheBridgePrinciple.skeleton_complete_derived,
   RET.Convergence.CompleteFigureIsTheBridgePrinciple.unprivileged_is_empty_or_complete,
   RET.Convergence.BridgeBodyIsAPolytope.closes_only_at_four,
   RET.Convergence.BridgeBodyIsAPolytope.simplex_four_selfDual,
   RET.Convergence.BridgeBodyIsAPolytope.simplex_four_is_tetra⟩

/-! ## §8 — what one turn does to each register -/

theorem the_registers (z : ℂ) :
    (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).re - 1 / 2
      = RET.Convergence.GPNStrongSpectralReturnRealization.φsq * (z.re - 1 / 2) ∧
    (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).im = z.im :=
  RET.Convergence.ClosureCycleIsRegisterTyped.scaled_versus_preserved z

/-! ## §9 — THE CAPSTONE -/

/-- **F (capstone) — THE GEOMETRIC CLOSURE, entire.**

One theorem whose statement is the cycle
`cuboctahedron —flex→ icosahedron —dual→ dodecahedron —flex⁻¹→ rhombic dodecahedron —dual→ cuboctahedron`:

(1) the carrier — twelve concyclic points on one parameter, with the cross and short distances
computed from the coordinates;
(2) the two forced parameters — the equilibrium forces `t = 1`, regularity forces the golden equation
hence `t = φ`, they are the two weld presentations, and the flex between them is exactly one
half-systole with its own weld hosted by neither;
(3) the two half-turns typed by register — the dual PRESERVES the scale address, the flex MOVES it
(reflecting it about the quarter, which no corner occupies, so the flex fixes nothing);
(4) the cycle closes, visits all four corners, and its two half-turns generate the Klein four-group,
all three involutions fixed-point-free;
(5) the weld lies OUTSIDE — no corner is self-dual, the cycle hosts no return face at all, and the
self-dual body is uniquely the tetrahedron;
(6) the configurations ARE the named solids by their computed edge counts, the degree jump is the
regularity condition, and the golden leg's 5-fold vertex figure is the one order the modulation group
does not realise — with the degree→rotation step derived, not imported;
(7) the bridge — one binary per register, so duality IS the discrete↔spectral exchange; the
arena's figure is the complete one (a figure invariant under every relabelling is empty or complete); and the
complete figure closes at `3+1` and nowhere else, self-dually;
(8) and one turn scales the radial coordinate while preserving the spectral one. -/
theorem geometric_closure :
    ((∀ {t a b : ℝ}, a ^ 2 = 1 → b ^ 2 = t ^ 2 →
        n2 0 a b = 1 + t ^ 2 ∧ n2 b 0 a = 1 + t ^ 2 ∧ n2 a b 0 = 1 + t ^ 2) ∧
      (∀ t : ℝ, d2 0 1 t t 0 1 = 2 * t ^ 2 - 2 * t + 2) ∧
      (∀ t : ℝ, d2 0 1 t 0 (-1) t = 4)) ∧
    ((∀ t : ℝ, Equilibrium t ↔ t = 1) ∧
      (∀ t : ℝ, AllEdgesEqual t ↔ t ^ 2 = t + 1) ∧
      (∀ t : ℝ, 0 < t → (AllEdgesEqual t ↔ t = phi)) ∧
      (∀ t : ℝ, Equilibrium t ↔ t = scaleAddress 0) ∧
      (Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2) ∧
      (¬ Equilibrium (Real.sqrt phi) ∧ ¬ AllEdgesEqual (Real.sqrt phi))) ∧
    ((∀ c : Corner, addr (dualOp c) = addr c) ∧
      (∀ c : Corner, addr (flexOp c) ≠ addr c) ∧
      (∀ c : Corner, addr (flexOp c) = 1 / 2 - addr c) ∧
      (∀ c : Corner, addr c ≠ 1 / 4) ∧
      (∀ c : Corner, flexOp c ≠ c) ∧
      (∀ c : Corner, (dualOp c).count = dual c.count)) ∧
    ((∀ c : Corner, dualOp (flexOp (dualOp (flexOp c))) = c) ∧
      (flexOp Corner.equilibriumPrimal = Corner.goldenPrimal ∧
        dualOp Corner.goldenPrimal = Corner.goldenDual ∧
        flexOp Corner.goldenDual = Corner.equilibriumDual ∧
        dualOp Corner.equilibriumDual = Corner.equilibriumPrimal) ∧
      (∀ c : Corner, dualOp (flexOp c) = flexOp (dualOp c)) ∧
      (∀ c : Corner, flexOp (flexOp c) = c ∧ dualOp (dualOp c) = c ∧ twistOp (twistOp c) = c) ∧
      (∀ c : Corner, flexOp c ≠ c ∧ dualOp c ≠ c ∧ twistOp c ≠ c) ∧
      (dual cubocta = rhombicDodeca ∧ dual icosa = dodeca)) ∧
    ((∀ c : Corner, ¬ SelfDual c.count) ∧
      (SelfDual Platonic.tetra.count) ∧
      (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) ∧
      (∀ C : Corner → Corner,
        ¬ RET.Convergence.ReturnFaceIsTheSymmetrization.IsReturnFace dualOp C) ∧
      (RET.Convergence.ReturnFaceIsTheSymmetrization.Weld dualOp = (∅ : Set Corner)) ∧
      (¬ ∀ c : Corner, dualOp (dualOp c) = dualOp c)) ∧
    ((12 * 4 / 2 = cubocta.E ∧ 12 * 5 / 2 = icosa.E) ∧
      (cubocta.V = 12 ∧ icosa.V = 12) ∧
      (2 * phi ^ 2 - 2 * phi + 2 = 4) ∧
      (∀ t : ℝ, AllEdgesEqual t ↔ 2 * t ^ 2 - 2 * t + 2 = 4) ∧
      (∀ t : ℝ, 1 ≤ t → t ≤ phi → 2 * t ^ 2 - 2 * t + 2 ≤ 4) ∧
      (∀ q ∈ units, order q ∈ [1, 2, 3, 4, 6]) ∧
      (∀ q ∈ units, order q ≠ 5) ∧
      ((4 : ℕ) ∈ [1, 2, 3, 4, 6] ∧ (5 : ℕ) ∉ [1, 2, 3, 4, 6])) ∧
    ((∀ f : Corner → ZMod 2,
        (∀ c, f (dualOp c) = f c + 1) → (∀ c, f (flexOp c) = f c) →
        ∀ c, f c = f Corner.equilibriumPrimal +
          RET.Convergence.BridgeIsTheSelfDualBody.legOf c) ∧
      (Function.Bijective (fun c : Corner =>
        (RET.Convergence.BridgeIsTheSelfDualBody.scaleBit c,
         RET.Convergence.BridgeIsTheSelfDualBody.legOf c))) ∧
      (Fintype.card Vertex = 4) ∧
      (∀ u v : Vertex, u ≠ v → RET.Convergence.CA0SkeletonIsTetrahedron.Adj u v) ∧
      (∀ R : RET.Convergence.CompleteFigureIsTheBridgePrinciple.Figure,
        RET.Convergence.CompleteFigureIsTheBridgePrinciple.Unprivileged R →
        (∀ u v : Vertex, u ≠ v → R u v) ∨ (∀ u v : Vertex, u ≠ v → ¬ R u v)) ∧
      (∀ n : ℕ, euler (RET.Convergence.BridgeBodyIsAPolytope.simplexCount n) = 2 ↔ n = 4) ∧
      (SelfDual (RET.Convergence.BridgeBodyIsAPolytope.simplexCount 4)) ∧
      (RET.Convergence.BridgeBodyIsAPolytope.simplexCount 4 = Platonic.tetra.count)) ∧
    (∀ z : ℂ,
      (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).re - 1 / 2
        = RET.Convergence.GPNStrongSpectralReturnRealization.φsq * (z.re - 1 / 2) ∧
      (RET.Convergence.GPNStrongSpectralReturnRealization.outC z).im = z.im) :=
  ⟨the_carrier, the_two_parameters, the_two_half_turns, the_cycle_closes, the_weld_is_outside,
   the_named_solids_and_the_tiling_obstruction, the_bridge_body, the_registers⟩

/-! ## Axiom footprint — the single check -/

#print axioms the_carrier
#print axioms the_two_parameters
#print axioms the_two_half_turns
#print axioms the_cycle_closes
#print axioms the_weld_is_outside
#print axioms the_named_solids_and_the_tiling_obstruction
#print axioms the_vertex_figure_forces_the_rotation
#print axioms the_bridge_body
#print axioms the_registers
#print axioms geometric_closure

end RET.Convergence.GeometricClosureCapstone
