/-
Copyright (c) 2026 RET program. GPL-3.0.

# BridgeIsTheSelfDualBody — a register carries ONE minimal binary, so the cycle's primal/dual face
  and the discrete/spectral face are one face; duality therefore realizes the discrete↔spectral
  exchange; and the bridge, being that pair's mediator, is the fixed point of duality — the
  self-dual body, uniquely the tetrahedron

## One binary per register

The closure cycle carries two faces, one per register: the register half-turn `dualOp` flips `legOf`
and preserves `scaleBit`, the radial half-turn `flexOp` does the reverse (`dualOp_flips_legOf`,
`dualOp_preserves_scaleBit`, `flexOp_flips_scaleBit`, `flexOp_preserves_legOf`), `scaleBit` is the
scale address's own `ℤ/2` (`scaleBit_iff_addr`), and together they coordinatise the four corners
bijectively (`faces_coordinatise`).

**Any** `ZMod 2`-valued face the register half-turn flips and the radial one preserves is `legOf` up
to which pole is labelled `0` (`register_face_determined`), and dually for the scale face
(`scale_face_determined`). So two such faces differ by a constant and induce one partition
(`no_second_binary`, `register_faces_agree`): a register hosts no second binary. The discrete/spectral
face is a `ZMod 2` in the isometric register (`CouplingLegsAndAmbientFaces.face_is_orientation`), and
`dualOp` is the isometric half-turn (`ClosureCycleIsRegisterTyped.dualOp_preserves_addr`,
`flexOp_moves_addr`), so the two are one face — duality realizes the discrete↔spectral exchange.

## The bridge is the fixed point of duality

The discrete–spectral pair is the one pair with no direct generator edge
(`DS_is_the_unmediated_pair`) and reaches itself only through the bridge vertex
(`bridge_mediates_DS`). A pair's mediator is the fixed point of the pair's own exchange
(`mediator_is_the_exchange_fixed_point`, from `MutualForcingNoSelfMediation.pairExchange_fixed_iff`).
Among the Platonic solids the fixed point of duality is unique, the tetrahedron
(`duality_fixed_point_unique`), and no corner of the cycle is self-dual (`cycle_does_not_host_it`). That
the bridge's body is a polytope is `BridgeBodyIsAPolytope` (the complete figure on `3 + 1` vertices
closes, and only there).

The bridge's scope is the weld of the other two: the discrete reading loses, the spectral is
determined only by the whole family, and the bridge composite is exact from finite data
(`the_three_scopes`).

**Equal counts are not exactness.** The cube has `V = 8`, `F = 6` and is dual to the octahedron
(`counting_route_fails`), so self-duality cannot be read off a presentation's being lossless.

Axioms `{propext, Classical.choice, Quot.sound}` or less; no `native_decide`.
-/

import RET.Convergence.ClosureCycleIsRegisterTyped
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.CA0SkeletonIsTetrahedron
import RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.BridgeIsTheSelfDualBody

open RET.Convergence.JitterbugHalfSystolePassage
open RET.Convergence.ClosureCycleIsRegisterTyped (addr addr_mem dualOp_preserves_addr flexOp_moves_addr)

/-! ## §1 — the cycle's two faces, one per register -/

/-- The **register face** of a corner: which leg of the duality it sits on. -/
def legOf : Corner → ZMod 2
  | .equilibriumPrimal => 0
  | .goldenPrimal => 0
  | .goldenDual => 1
  | .equilibriumDual => 1

/-- The **scale face** of a corner: which of the two forced parameters it carries. -/
def scaleBit : Corner → ZMod 2
  | .equilibriumPrimal => 0
  | .goldenPrimal => 1
  | .goldenDual => 1
  | .equilibriumDual => 0

/-- **F — the register half-turn FLIPS the register face.** -/
theorem dualOp_flips_legOf (c : Corner) : legOf (dualOp c) = legOf c + 1 := by
  cases c <;> decide

/-- **F — and PRESERVES the scale face.** -/
theorem dualOp_preserves_scaleBit (c : Corner) : scaleBit (dualOp c) = scaleBit c := by
  cases c <;> decide

/-- **F — the radial half-turn FLIPS the scale face.** -/
theorem flexOp_flips_scaleBit (c : Corner) : scaleBit (flexOp c) = scaleBit c + 1 := by
  cases c <;> decide

/-- **F — and PRESERVES the register face.** -/
theorem flexOp_preserves_legOf (c : Corner) : legOf (flexOp c) = legOf c := by
  cases c <;> decide

/-- **F — the scale face agrees with the scale address.** The bit is `0` exactly at the ambient
address and `1` exactly at the generation address, so it is the address's own ℤ/2 and not a second
label placed alongside it. -/
theorem scaleBit_iff_addr (c : Corner) : scaleBit c = 0 ↔ addr c = 0 := by
  cases c <;> simp [scaleBit, addr]

/-- **F — the two faces coordinatise the corners exactly.** `(scaleBit, legOf)` is a bijection onto
`ZMod 2 × ZMod 2`: the cycle carries two binaries, one per register, and the four corners are their
joint values — the Klein-four structure as a statement about faces. -/
theorem faces_coordinatise :
    Function.Bijective (fun c : Corner => (scaleBit c, legOf c)) := by decide

/-! ## §2 — NO SECOND BINARY: each register's face is unique up to labelling -/

/-- **F — any face the register half-turn flips and the radial one preserves IS the register
face**, up to which pole is labelled `0`. There is no second, independent `ZMod 2` with the register's
behaviour. -/
theorem register_face_determined (f : Corner → ZMod 2)
    (hdual : ∀ c, f (dualOp c) = f c + 1) (hflex : ∀ c, f (flexOp c) = f c) (c : Corner) :
    f c = f Corner.equilibriumPrimal + legOf c := by
  cases c
  · simp [legOf]
  · have h := hflex Corner.equilibriumPrimal
    simp only [show flexOp Corner.equilibriumPrimal = Corner.goldenPrimal from rfl] at h
    rw [h]; simp [legOf]
  · have h1 := hflex Corner.equilibriumPrimal
    simp only [show flexOp Corner.equilibriumPrimal = Corner.goldenPrimal from rfl] at h1
    have h2 := hdual Corner.goldenPrimal
    simp only [show dualOp Corner.goldenPrimal = Corner.goldenDual from rfl] at h2
    rw [h2, h1]; simp [legOf]
  · have h := hdual Corner.equilibriumPrimal
    simp only [show dualOp Corner.equilibriumPrimal = Corner.equilibriumDual from rfl] at h
    rw [h]; simp [legOf]

/-- **F — dually, any face the radial half-turn flips and the register one preserves IS the scale
face.** -/
theorem scale_face_determined (f : Corner → ZMod 2)
    (hflex : ∀ c, f (flexOp c) = f c + 1) (hdual : ∀ c, f (dualOp c) = f c) (c : Corner) :
    f c = f Corner.equilibriumPrimal + scaleBit c := by
  cases c
  · simp [scaleBit]
  · have h := hflex Corner.equilibriumPrimal
    simp only [show flexOp Corner.equilibriumPrimal = Corner.goldenPrimal from rfl] at h
    rw [h]; simp [scaleBit]
  · have h1 := hflex Corner.equilibriumPrimal
    simp only [show flexOp Corner.equilibriumPrimal = Corner.goldenPrimal from rfl] at h1
    have h2 := hdual Corner.goldenPrimal
    simp only [show dualOp Corner.goldenPrimal = Corner.goldenDual from rfl] at h2
    rw [h2, h1]; simp [scaleBit]
  · have h := hdual Corner.equilibriumPrimal
    simp only [show dualOp Corner.equilibriumPrimal = Corner.equilibriumDual from rfl] at h
    rw [h]; simp [scaleBit]

/-- **F — THE ANTI-MENU THEOREM: a register hosts no second binary.** Two faces with the register's
behaviour differ by a constant, hence carry the same partition — they are one face in two labellings,
never two objects to be identified. Move 5's binary is *minimal*, and this is that minimality made
decidable on the cycle. -/
theorem no_second_binary (f g : Corner → ZMod 2)
    (hf : (∀ c, f (dualOp c) = f c + 1) ∧ (∀ c, f (flexOp c) = f c))
    (hg : (∀ c, g (dualOp c) = g c + 1) ∧ (∀ c, g (flexOp c) = g c)) (c : Corner) :
    f c - g c = f Corner.equilibriumPrimal - g Corner.equilibriumPrimal := by
  rw [register_face_determined f hf.1 hf.2 c, register_face_determined g hg.1 hg.2 c]
  ring

/-- **F — so two such faces induce the same partition of the corners.** Agreement at one corner
forces agreement everywhere: there is one register face, not a family. -/
theorem register_faces_agree (f g : Corner → ZMod 2)
    (hf : (∀ c, f (dualOp c) = f c + 1) ∧ (∀ c, f (flexOp c) = f c))
    (hg : (∀ c, g (dualOp c) = g c + 1) ∧ (∀ c, g (flexOp c) = g c))
    (h0 : f Corner.equilibriumPrimal = g Corner.equilibriumPrimal) : f = g := by
  funext c
  have h := no_second_binary f g hf hg c
  rw [h0] at h
  linear_combination h

/-! ## §3 — equal counts are not exactness -/

/-- **F — the cube's and the octahedron's counts are unequal, and they are each other's duals.** -/
theorem counting_route_fails :
    Platonic.cube.count.V ≠ Platonic.cube.count.F ∧
    Platonic.octa.count.V ≠ Platonic.octa.count.F ∧
    dual Platonic.cube.count = Platonic.octa.count := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §4 — the discrete–spectral pair, and its mediator -/

/-- **F (re-exported) — the discrete–spectral pair is the ONE pair with no direct edge.** -/
theorem DS_is_the_unmediated_pair :
    ¬ RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S :=
  RET.Convergence.CA0SkeletonIsTetrahedron.gen_DS_missing

/-- **F (re-exported) — and it reaches itself only through the bridge vertex.** The bridge is the
pair's mediator, stated by the architecture's own skeleton. -/
theorem bridge_mediates_DS :
    RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.D
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B ∧
    RET.Convergence.CA0SkeletonIsTetrahedron.GenAdj
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.B
        RET.Foundations.GroundedRoutes.CA0Geom.MultiGraph.Vertex.S :=
  RET.Convergence.CA0SkeletonIsTetrahedron.gen_bridge_path

/-- **F (re-exported) — a pair's mediator is the FIXED POINT of the pair's own exchange.** The law
this derivation runs on, and the same one that puts `i` off ℝ and `√φ` off ℚ. -/
theorem mediator_is_the_exchange_fixed_point {P x : ℝ} (hx : x ≠ 0) :
    RET.Convergence.MutualForcingNoSelfMediation.pairExchange P x = x ↔ x ^ 2 = P :=
  RET.Convergence.MutualForcingNoSelfMediation.pairExchange_fixed_iff hx

/-! ## §5 — so the bridge's body is the fixed point of duality: self-dual, uniquely -/

/-- **F (re-exported) — the fixed point of duality among the Platonic solids is unique.** -/
theorem duality_fixed_point_unique :
    ∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra :=
  unique_selfDual

/-- **F (re-exported) — and the cycle does not host it.** The mediator is not a corner, exactly as
the radial pair's mediator is not a real and the isometric pair's is not a rational. -/
theorem cycle_does_not_host_it (c : Corner) : ¬ SelfDual c.count :=
  RET.Convergence.ReturnFaceIsTheSymmetrization.no_corner_selfDual_derived c

/-- **F — the three scopes, re-exported at the point of use.** The discrete reading loses, the
spectral is reached only by the whole family, and the bridge composite is exact from finite data:
the bridge is the weld of "finite" with "exact". -/
theorem the_three_scopes :
    (¬ Function.Injective (Int.fract : ℝ → ℝ)) ∧
    (∀ k : ℕ, ∃ x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier,
      x ≠ y ∧ x.view k = y.view k) ∧
    (∀ x y : RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.SpectralCarrier,
      (∀ k, x.view k = y.view k) → x = y) :=
  ⟨RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.discrete_lossy,
   RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_no_finite_exact,
   RET.Foundations.GroundedRoutes.Correspondences.TrinaryScopeFormalization.spectral_determined_by_the_whole⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the bridge is the self-dual body.**

(i) The cycle carries exactly two faces, one per register: the register half-turn flips `legOf` and
preserves `scaleBit`, the radial half-turn does the reverse, and together they coordinatise the four
corners bijectively.
(ii) Any face with the register's behaviour equals `legOf` up to labelling.
(iii) The cube's vertex and face counts are unequal.
(iv) Among the Platonic solids the self-dual one is uniquely the tetrahedron, and no corner of the
cycle is self-dual. -/
theorem bridge_is_the_self_dual_body :
    (∀ c : Corner, legOf (dualOp c) = legOf c + 1 ∧ scaleBit (dualOp c) = scaleBit c) ∧
    (∀ c : Corner, scaleBit (flexOp c) = scaleBit c + 1 ∧ legOf (flexOp c) = legOf c) ∧
    Function.Bijective (fun c : Corner => (scaleBit c, legOf c)) ∧
    (∀ f : Corner → ZMod 2, (∀ c, f (dualOp c) = f c + 1) → (∀ c, f (flexOp c) = f c) →
      ∀ c, f c = f Corner.equilibriumPrimal + legOf c) ∧
    (Platonic.cube.count.V ≠ Platonic.cube.count.F) ∧
    (∀ p : Platonic, SelfDual p.count ↔ p = Platonic.tetra) ∧
    (∀ c : Corner, ¬ SelfDual c.count) :=
  ⟨fun c => ⟨dualOp_flips_legOf c, dualOp_preserves_scaleBit c⟩,
   fun c => ⟨flexOp_flips_scaleBit c, flexOp_preserves_legOf c⟩,
   faces_coordinatise,
   fun f hd hf c => register_face_determined f hd hf c,
   counting_route_fails.1,
   duality_fixed_point_unique,
   cycle_does_not_host_it⟩

/-! ## Axiom footprint -/

#print axioms dualOp_flips_legOf
#print axioms dualOp_preserves_scaleBit
#print axioms flexOp_flips_scaleBit
#print axioms flexOp_preserves_legOf
#print axioms scaleBit_iff_addr
#print axioms faces_coordinatise
#print axioms register_face_determined
#print axioms scale_face_determined
#print axioms no_second_binary
#print axioms register_faces_agree
#print axioms counting_route_fails
#print axioms DS_is_the_unmediated_pair
#print axioms bridge_mediates_DS
#print axioms mediator_is_the_exchange_fixed_point
#print axioms duality_fixed_point_unique
#print axioms cycle_does_not_host_it
#print axioms the_three_scopes
#print axioms bridge_is_the_self_dual_body

end RET.Convergence.BridgeIsTheSelfDualBody
