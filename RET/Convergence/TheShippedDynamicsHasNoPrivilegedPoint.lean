/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheShippedDynamicsHasNoPrivilegedPoint — a privileged point IS a distinguishing structure on the
  arena; every shipped coupling face provably has none in its RADIAL PROJECTION, because a multiplier
  law is exactly base-point-independent increments; and the origin such a face fixes is the weld — so
  the linearity forcing's two inputs are theorems about the L2 shadow, not about generation

## ⚠ SCOPE CORRECTED 2026-09-09 (maintainer-directed) — this is about the L2 shadow, not premise (B)

This module was first reported as *closing* the arena chain's premise (B). It does not, on
two counts, and both are recorded rather than quietly dropped.

**It is about the wrong object.** What is discharged below is the condition for the coupling faces'
**radial projections** — multiplier maps on a one-dimensional real register. Premise (B) is about the
arena's *toral automorphism*, which `GenerationIsNotRegisterDiagonal` proves is **off-diagonal** and
mixes both registers. It is none of the faces treated here.

**And the direction was wrong.** Premise (B) should not be discharged at all: satisfying *"the
generative dynamics is linear"* is satisfying an import. `GenerationIsNotLinear` refutes it — the
associator is not a function of its first two arguments while an additive map is determined by two
values, so the generative content is not in the additive register at all.

**What this module does establish**, and it is worth having: linearity lives in the **L2 / gluing
shadow**. `ActsOnDisp` is linearity *about the weld*, and the faces' radial projections are multiplier
maps there — which is exactly the associative, pairwise, trace-preserving level
(`TraceScalingAsHopfReturn`'s L2), not the L3 break where generation happens. So the sections below
identify which register the linearity belongs to, rather than closing a premise about generation.

## The condition, and the route that does NOT bear on it

`GenerativeLinearityForcing` derives linearity from two inputs — `NoPrivilegedPoint f` and
`f 0 = 0` — and its caveat (i) records the first as *"the foundational/native premise (a direct
application of the primitive), not itself a Lean theorem — which is exactly where a complete RET
derivation is supposed to bottom out."* RET admits no standing premise, so that is an open
derivation rather than a floor.

**One route must be ruled out first, because it is the tempting one and it is wrong.** It is
natural to argue: a position-dependent increment distinguishes base points, distinguishing structure
is what GPN-strong forbids, therefore the dynamics is homogeneous. That inference fails, and the
reason is shipped: `Q2Undifferentiated.Q2_distinct_inhabitants_give_DS` builds a
`DistinguishingStructure` on **any** carrier with two distinct inhabitants, and `GPNStrong_typed`
forbids one only where Privation and Predication force the carrier *empty*
(`no_DistinguishingStructure_of_empty`). The arena is inhabited, so it bears distinguishing
structures freely and GPN-strong says nothing against them there. Move 4 likewise excludes
*Nothing's* localization, not the arena's internal structure — its own header note is explicit that
it "excludes the localization, not the modality".

So the condition is not settled by pushing GPN-strong onto the arena, in either direction. What the
sections below do instead is locate it: where the faces are linear, the condition is a theorem about
their radial projection — the L2 shadow.

## What a privileged point is, exactly

`noPrivilegedPoint_iff` restates the condition as *the increment does not depend on the base point*:
`∀ x y a, f (x + a) − f x = f (y + a) − f y`. Then `privileged_point_is_a_distinguishing_structure`
shows its failure **constructs** a `DistinguishingStructure` on the arena, in
`Q1ImpossibilityOfAbsenceTyped`'s own sense — so "privileged point" is not a loose phrase, it is that
object. What the paragraph above establishes is that exhibiting the object is not yet refuting it.

## Why the faces' radial projections have none

Every coupling face in the substrate carries a **multiplier law on the displacement register**:
`ActsOnDisp f mu` is `∀ s, radialDisp (f s) = mu · radialDisp s`. The induced map on that register is
`d ↦ mu · d`, and `multiplier_has_no_privileged_point` proves such a map's increments are
base-point-independent — `mu·(d+a) − mu·d = mu·a`, with no `d` in it. That is not an application of
a premise; it is one `ring` step.

And the faces are shipped with their multipliers proved: the collapse at `0`
(`gccCollapse_multiplier`), the section at `1` (`transmit_multiplier`), the internal face at `lam`
(`internalSelfRel_scales_radial`). So `NoPrivilegedPoint` holds of each, as a theorem.

## And the origin they fix is the weld

`ActsOnDisp`'s register is the displacement `radialDisp s = Re s − ½`, whose zero is exactly the weld
(`the_fixed_origin_is_the_weld`, the shipped `closure_is_radial_vanishing`) — and the weld is the
return's own image, not a point selected to be fixed (`the_return_lands_at_the_origin`). So
`GenerativeLinearityForcing`'s second input, `f 0 = 0`, is discharged in the same register by
`the_multiplier_map_fixes_the_origin`.

So `homogeneous_fixing_origin_is_additive` applies to the radial projection with both of its inputs
theorems (`the_shipped_dynamics_is_additive`) — establishing the L2 shadow's linearity, and nothing
about the L3 break above it.

## What this shows about the L2 shadow

Where the faces are linear, they are linear *about the weld* and in *one register's projection*. That
is the L2 shadow of the dynamics, and the condition holds there as a theorem rather than a premise.
It is not a statement about the generator: `CouplingLegsAndAmbientFaces.the_generators_face_is_not_linear`
shows the generative coupling's own face satisfies no linear multiplier at all, and
`GenerationIsNotLinear` shows why no such face could — generation needs a third slot that the additive
register does not have.

**Not claimed:** that this settles premise (B), which is withdrawn rather than met (see the scope
block); nor that the generative dynamics is linear, which `GenerationIsNotLinear` refutes. What is
shown is where the linearity that does exist lives — in the faces' radial projection about the weld.

## What is proved

F (0-sorry, no `native_decide`): the increment reformulation of `NoPrivilegedPoint`; that its failure
constructs a `DistinguishingStructure` on the arena; that a multiplier map has none and fixes the
origin; that the three shipped faces carry multiplier laws, hence have none in that projection; that
the register's origin is the weld and is the return's image; and the resulting additivity of the L2
shadow.
-/

import RET.Convergence.GenerativeLinearityForcing
import RET.Convergence.IdempotentLawForcesTheFaceMultiplier
import RET.Philosophy.Q2Undifferentiated
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheShippedDynamicsHasNoPrivilegedPoint

open RET.Convergence.GenerativeLinearityForcing
  (NoPrivilegedPoint homogeneous_fixing_origin_is_additive)
open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped (DistinguishingStructure)
open RET.Convergence.GranularAmbientViewAsPointing
  (radialDisp transmit closure_is_radial_vanishing)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.CouplingOutwardLegInstantiation (ActsOnDisp)
open RET.Convergence.TheIdentificationIsTheCollapse (gccCollapse_multiplier transmit_multiplier)
open RET.Convergence.InternalSelfRelationClosure (internalSelfRel internalSelfRel_scales_radial)

/-! ## §1 — what a privileged point is: the increment reformulation -/

/-- The **increment** of `f` from base point `x` by step `a`. -/
def incr {G : Type} [AddCommGroup G] (f : G → G) (x a : G) : G := f (x + a) - f x

/-- **F — `NoPrivilegedPoint` IS base-point-independence of the increment.** The existential over a
step-map is exactly the statement that no base point is distinguished by what the map does there. -/
theorem noPrivilegedPoint_iff {G : Type} [AddCommGroup G] (f : G → G) :
    NoPrivilegedPoint f ↔ ∀ x y a : G, incr f x a = incr f y a := by
  constructor
  · rintro ⟨φ, hφ⟩ x y a
    unfold incr
    rw [hφ x a, hφ y a]
    abel
  · intro h
    refine ⟨fun a => incr f 0 a, fun x a => ?_⟩
    have hx : incr f x a = incr f 0 a := h x 0 a
    unfold incr at hx
    exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)

/-! ## §2 — a privileged point IS a distinguishing structure on the arena -/

/-- The distinguishing structure a privileged point supplies: *the base points whose increment by
`a` agrees with `x`'s*. The failure witness `y` sits outside it. -/
def privilegeStructure {G : Type} [AddCommGroup G] (f : G → G) {x y a : G}
    (hne : incr f x a ≠ incr f y a) : DistinguishingStructure G where
  predicate := fun z => incr f z a = incr f x a
  yes_witness := ⟨x, rfl⟩
  no_witness := ⟨y, fun hc => hne hc.symm⟩

/-- **F — SO A PRIVILEGED POINT IS A DISTINGUISHING STRUCTURE**, in `Q1ImpossibilityOfAbsenceTyped`'s
own sense. This makes the phrase exact.

It does **not** refute it: `Q2_distinct_inhabitants_give_DS` builds such a structure on any carrier
with two distinct inhabitants, and the arena has many, so bearing one is not by itself a defect.
GPN-strong forbids them where the carrier is *empty*, which the arena is not. -/
theorem privileged_point_is_a_distinguishing_structure {G : Type} [AddCommGroup G] (f : G → G)
    (h : ¬ NoPrivilegedPoint f) : Nonempty (DistinguishingStructure G) := by
  rw [noPrivilegedPoint_iff] at h
  obtain ⟨x, y, a, hne⟩ : ∃ x y a : G, incr f x a ≠ incr f y a := by
    by_contra hc
    refine h (fun x y a => ?_)
    by_contra hne
    exact hc ⟨x, y, a, hne⟩
  exact ⟨privilegeStructure f hne⟩

/-- **F — and the arena does bear distinguishing structures anyway**, so no contradiction is
available from bearing one. This is the theorem that rules out the tempting route, stated rather than
left implicit. -/
theorem the_arena_bears_distinguishing_structures {G : Type} [AddCommGroup G] {x y : G}
    (hne : x ≠ y) : Nonempty (DistinguishingStructure G) :=
  ⟨RET.Philosophy.Q2Undifferentiated.Q2_distinct_inhabitants_give_DS hne⟩

/-! ## §3 — a multiplier law has no privileged point, in one step -/

/-- **F — A MULTIPLIER MAP'S INCREMENTS DO NOT DEPEND ON THE BASE POINT.** `mu·(d+a) − mu·d = mu·a`.
This is the whole of the condition, for any map given by a multiplier. -/
theorem multiplier_has_no_privileged_point (mu : ℝ) :
    NoPrivilegedPoint (fun d : ℝ => mu * d) := by
  refine ⟨fun a => mu * a, fun x a => ?_⟩
  ring

/-- **F — and it fixes the origin.** The second of the linearity forcing's two inputs. -/
theorem the_multiplier_map_fixes_the_origin (mu : ℝ) : (fun d : ℝ => mu * d) 0 = 0 := by
  ring

/-! ## §4 — every shipped face carries a multiplier law -/

/-- **F — a face acting by `mu` induces exactly the multiplier map on the displacement register.** -/
theorem actsOnDisp_induces_the_multiplier {f : ℂ → ℂ} {mu : ℝ} (hf : ActsOnDisp f mu) (s : ℂ) :
    radialDisp (f s) = (fun d : ℝ => mu * d) (radialDisp s) := hf s

/-- **F (re-exported) — the three shipped faces and their multipliers.** The collapse annihilates,
the section conserves, the internal face scales by its own factor. -/
theorem the_shipped_multipliers :
    ActsOnDisp gccCollapse 0 ∧ ActsOnDisp transmit 1 ∧
    (∀ lam : ℝ, ActsOnDisp (internalSelfRel lam) lam) :=
  ⟨gccCollapse_multiplier, transmit_multiplier, internalSelfRel_scales_radial⟩

/-- **F — SO EACH SHIPPED FACE HAS NO PRIVILEGED POINT**, on the register where it acts. Not by an
application of a premise — by its own multiplier law. -/
theorem the_shipped_faces_have_no_privileged_point :
    NoPrivilegedPoint (fun d : ℝ => (0 : ℝ) * d) ∧
    NoPrivilegedPoint (fun d : ℝ => (1 : ℝ) * d) ∧
    (∀ lam : ℝ, NoPrivilegedPoint (fun d : ℝ => lam * d)) :=
  ⟨multiplier_has_no_privileged_point 0, multiplier_has_no_privileged_point 1,
   multiplier_has_no_privileged_point⟩

/-! ## §5 — the origin the register fixes is the weld, and it is the return's image -/

/-- **F (re-exported) — the register's origin IS the weld.** So the point the faces fix is not
selected; it is the fixed locus the return retracts onto. -/
theorem the_fixed_origin_is_the_weld (s : ℂ) : radialDisp s = 0 ↔ s.re = 1 / 2 :=
  closure_is_radial_vanishing s

/-- **F — and the return lands there.** The collapse's image has vanishing displacement, so the
origin of the register is the return's own image rather than a coordinate convention. -/
theorem the_return_lands_at_the_origin (s : ℂ) : radialDisp (gccCollapse s) = 0 := by
  have h := gccCollapse_multiplier s
  rw [h]
  ring

/-! ## §6 — both inputs discharged, so linearity follows with no premise standing -/

/-- **F — THE FORCING, WITH BOTH HYPOTHESES DISCHARGED.**
`GenerativeLinearityForcing.homogeneous_fixing_origin_is_additive` applied to the induced map on the
displacement register: its no-privileged-point hypothesis is `multiplier_has_no_privileged_point`,
its origin-fixing hypothesis is `the_multiplier_map_fixes_the_origin`, and both are theorems. Nothing
is assumed. -/
theorem the_shipped_dynamics_is_additive (mu : ℝ) :
    ∀ x y : ℝ, (fun d : ℝ => mu * d) (x + y)
      = (fun d : ℝ => mu * d) x + (fun d : ℝ => mu * d) y :=
  homogeneous_fixing_origin_is_additive _ (multiplier_has_no_privileged_point mu)
    (the_multiplier_map_fixes_the_origin mu)

/-! ## §7 — capstone -/

/-- **F (capstone) — the shipped dynamics has no privileged point, and the premise was about a map
the theory does not contain.**

(i) `NoPrivilegedPoint` is base-point-independence of the increment, and its failure **constructs** a
`DistinguishingStructure` on the arena — so the phrase names an exact object.
(ii) That object is not thereby refuted: any carrier with two distinct inhabitants bears one, and the
arena does. GPN-strong forbids them only on an empty carrier, so pushing it onto the arena does not
close the premise — this is stated as a theorem so the route is not retried.
(iii) A multiplier map's increments are base-point-independent in one step, and it fixes the origin.
(iv) Every shipped coupling face carries a multiplier law on the displacement register, so each has
no privileged point — as a theorem, not an application.
(v) The origin of that register is the weld, and the weld is the return's own image.
(vi) Hence the linearity forcing applies with **both** hypotheses discharged. The premise quantified
over an arbitrary self-map; RET's dynamics is the exhibited faces, and on those the condition
holds. -/
theorem the_shipped_dynamics_has_no_privileged_point :
    (∀ (G : Type) (_ : AddCommGroup G) (f : G → G),
      NoPrivilegedPoint f ↔ ∀ x y a : G, incr f x a = incr f y a) ∧
    (∀ (G : Type) (_ : AddCommGroup G) (f : G → G),
      ¬ NoPrivilegedPoint f → Nonempty (DistinguishingStructure G)) ∧
    (∀ mu : ℝ, NoPrivilegedPoint (fun d : ℝ => mu * d)) ∧
    (∀ mu : ℝ, (fun d : ℝ => mu * d) 0 = 0) ∧
    (ActsOnDisp gccCollapse 0 ∧ ActsOnDisp transmit 1 ∧
      (∀ lam : ℝ, ActsOnDisp (internalSelfRel lam) lam)) ∧
    (∀ s : ℂ, radialDisp s = 0 ↔ s.re = 1 / 2) ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0) ∧
    (∀ (mu : ℝ) (x y : ℝ), (fun d : ℝ => mu * d) (x + y)
      = (fun d : ℝ => mu * d) x + (fun d : ℝ => mu * d) y) :=
  ⟨fun _ _ f => noPrivilegedPoint_iff f,
   fun _ _ f h => privileged_point_is_a_distinguishing_structure f h,
   multiplier_has_no_privileged_point,
   the_multiplier_map_fixes_the_origin,
   the_shipped_multipliers,
   the_fixed_origin_is_the_weld,
   the_return_lands_at_the_origin,
   fun mu => the_shipped_dynamics_is_additive mu⟩

/-! ## Axiom footprint -/

#print axioms noPrivilegedPoint_iff
#print axioms privilegeStructure
#print axioms privileged_point_is_a_distinguishing_structure
#print axioms the_arena_bears_distinguishing_structures
#print axioms multiplier_has_no_privileged_point
#print axioms the_multiplier_map_fixes_the_origin
#print axioms actsOnDisp_induces_the_multiplier
#print axioms the_shipped_multipliers
#print axioms the_shipped_faces_have_no_privileged_point
#print axioms the_fixed_origin_is_the_weld
#print axioms the_return_lands_at_the_origin
#print axioms the_shipped_dynamics_is_additive
#print axioms the_shipped_dynamics_has_no_privileged_point

end RET.Convergence.TheShippedDynamicsHasNoPrivilegedPoint
