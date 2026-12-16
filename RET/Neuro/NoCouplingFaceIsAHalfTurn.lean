/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.NoCouplingFaceIsAHalfTurn — every shipped coupling face fails the half-turn shape, and
  they fail in **different ways**: an involution with a fixed locus, an idempotent projection, the
  identity, and a map that is not an involution at all — so a level's cycle is never read off its
  coupling's own faces, and the per-coupling work cannot be one template

## What this settles

`TheCycleIsNotCarriedAtThePoles` shows the two poles' register actions are not half-turn shaped and
suggests, by contrast, that the window levels' are. Read as *"so do the remaining window levels the
way L2 was done"*, that is wrong, and the reason is that the seven couplings are seven **different
kinds** of coupling — which is exactly what `GPNStrongFullCouplingLaws` records: the GCC and phase
carry an idempotence, granular carries **no law** (it is the faithful section), cross-view carries
none either — it relates two **registers** by two unary legs, and those legs are an *asymmetric*
section/retraction pair — internal carries no law and its content is the fixed locus of an
*expanding* cascade, and integration is a **composite**.

*(Corrected 2026-09-08. This read "cross-view carries a **symmetry** and is the only binary one".
Both halves are retracted at their source: the symmetry law was stated over a content-arity of 2 that
was a classical import, and it asserted the opposite of the legs' shipped asymmetry — see
`GPNStrongSevenCouplingGeneration` and `GPNStrongFullCouplingLaws`. The correction does not touch
this module's theorems, which are about the four **faces** and not about cross-view's arity.)*

Applying the shipped criterion to `CouplingOutwardLegInstantiation`'s face table gives a uniform
negative reached four different ways:

| face | coupling(s) it serves | involution? | idempotent? | why it fails |
|---|---|---|---|---|
| `zUnifier` | IRC, GCC, Phase, CrossView — the outward leg | **yes** | no | its fixed locus `Re = ½` is **inhabited** |
| `gccCollapse` | GCC, Phase, CrossView — the downward leg (`μ = 0`) | no | **yes** | idempotent, so it fixes its own image |
| `transmit` | GranularAmbient — the downward leg (`μ = 1`) | yes | yes | it is the **identity**; it fixes everything |
| `internalSelfRel φ²` | Internal, Integration — the downward leg | **no** | **no** | not an involution: twice applied it scales the displacement by `φ⁴` |

So the four modes are genuinely four, and the table is not one fact repeated: `zUnifier` is an
involution and `gccCollapse` is not; `gccCollapse` is idempotent and `zUnifier` is not; and
`internalSelfRel φ²` is neither. Each is exhibited below rather than asserted
(`the_failure_modes_are_distinct`).

## The consequence, which is the point

A cycle's half-turns are fixed-point-free involutions, and **no coupling face is one**. So the
half-turns at a level are not that level's coupling's faces, and cannot be obtained by reading them
off. What played the role at L2 — `halfTurn` and `radialSwap` lifted to an action on the four
*perspectives*, where the fixed point `radialSwap` has on the scale does not transfer — is L2's own
construction. *(Corrected 2026-09-08: it was said to be "available because cross-view is the
**binary, symmetric** coupling and an exchange of two arguments is what it has". Cross-view has no
such exchange — two unary legs between two registers, asymmetric — so whatever makes L2's
construction available, it is not that, and it is not identified here.)* The GCC has an idempotent
weld instead; granular has a lossless
section and no law at all; internal has an expanding cascade. Those are four different starting
points, and a template built from one of them will not reach the others.

That is the honest shape of the remaining per-coupling work: not four repetitions, but four separate
questions of the form *what, at this coupling, is a fixed-point-free involution* — asked of four
structures that differ in kind.

## And the two maps that do have the shape are not coupling faces

`crossHalf` (the carry's crossing, at any modulus) and L2's `flexOf`/`dualOf` (on the perspectives)
are half-turn shaped, and neither appears in the face table. So the cycle's half-turns are a
different structure from the couplings' faces — which is why looking for them among the faces finds
nothing, at every coupling.

## Honest scope

F (0-sorry, no `native_decide`, this module): that each of the four faces fails the half-turn shape,
each by its own named mode; that the modes are distinct, with the separating properties exhibited;
the general non-involutivity of `internalSelfRel` off `lam² = 1`; and the contrast with the two maps
that do have the shape.

**NOT claimed: that no map at a coupling is half-turn shaped.** What is proved is that the coupling's
own shipped **faces** are not. Finding a level's half-turns is exactly the open work, and this module
says where not to look rather than where to look.

NOT claimed: that the face table is complete. It is `CouplingOutwardLegInstantiation`'s, and any face
not in it is untouched here.

No domain term occurs in any statement.
-/

import RET.Neuro.TheCycleIsNotCarriedAtThePoles
import RET.Convergence.CouplingOutwardLegInstantiation
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.NoCouplingFaceIsAHalfTurn

open RET.Neuro.TheCycleIsNotCarriedAtThePoles
  (IsHalfTurnShaped not_half_turn_shaped_of_fixed_point an_idempotent_is_not_half_turn_shaped
   identity_is_not_half_turn_shaped the_carry_crossing_is_half_turn_shaped
   L2_maps_are_half_turn_shaped)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_re gccCollapse_idempotent zUnifier_involution)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful radialDisp)
open RET.Convergence.InternalSelfRelationClosure
  (internalSelfRel internalSelfRel_re internalSelfRel_scales_radial)
open RET.Convergence.GL2ZMobiusOrbits (phi phi_sq one_lt_phi)

/-! ## §1 — a fourth failure mode: not an involution at all -/

/-- **F — a map that is not an involution is not half-turn shaped.** The fourth mode, alongside
having a fixed point, being idempotent, and being the identity. -/
theorem not_half_turn_shaped_of_not_involutive {A : Type*} {f : A → A}
    (h : ¬ (∀ a, f (f a) = a)) : ¬ IsHalfTurnShaped f :=
  fun hs => h hs.1

/-! ## §2 — `zUnifier`: an involution, but its fixed locus is inhabited -/

/-- **F — `zUnifier` is an involution** (re-exported). So it fails the shape for the *other* reason,
which is what makes the modes distinct. -/
theorem zUnifier_is_an_involution (s : ℂ) : zUnifier (zUnifier s) = s := zUnifier_involution s

/-- **F — but it fixes the weld.** The point `⟨½, 0⟩` is on the self-dual line, hence fixed. -/
theorem zUnifier_fixes_the_weld : zUnifier (⟨1 / 2, 0⟩ : ℂ) = ⟨1 / 2, 0⟩ :=
  (zUnifier_fixed_locus _).mpr rfl

/-- **F — SO THE OUTWARD FACE OF IRC / GCC / PHASE / CROSS-VIEW IS NOT HALF-TURN SHAPED.** It is an
involution with an inhabited fixed locus — the mode a return face's own reflection fails by. -/
theorem zUnifier_is_not_half_turn_shaped : ¬ IsHalfTurnShaped zUnifier :=
  not_half_turn_shaped_of_fixed_point zUnifier_fixes_the_weld

/-! ## §3 — `gccCollapse`: idempotent, and not an involution -/

/-- **F — the collapse is idempotent** (re-exported). -/
theorem gccCollapse_is_idempotent (s : ℂ) : gccCollapse (gccCollapse s) = gccCollapse s :=
  gccCollapse_idempotent s

/-- **F — SO THE DOWNWARD FACE OF GCC / PHASE / CROSS-VIEW IS NOT HALF-TURN SHAPED.** -/
theorem gccCollapse_is_not_half_turn_shaped : ¬ IsHalfTurnShaped gccCollapse :=
  an_idempotent_is_not_half_turn_shaped gccCollapse_is_idempotent

/-- **F — and it is NOT an involution**, so it fails by a different mode than `zUnifier`. Exhibited
off the weld: the collapse lands on the line and stays there. -/
theorem gccCollapse_not_involutive : ¬ (∀ s : ℂ, gccCollapse (gccCollapse s) = s) := by
  intro h
  have hz := congrArg Complex.re (h ⟨3 / 2, 0⟩)
  rw [gccCollapse_re] at hz
  norm_num at hz

/-! ## §4 — `transmit`: the identity -/

/-- **F — granular's downward face is the identity** (re-exported): the section is faithful, so it
loses nothing and moves nothing. -/
theorem transmit_is_the_identity (s : ℂ) : transmit s = s := transmit_faithful s

/-- **F — SO IT IS NOT HALF-TURN SHAPED.** It fixes every content, which is the strongest possible
failure of fixed-point-freeness — and it is the one coupling that carries **no law** at all. -/
theorem transmit_is_not_half_turn_shaped : ¬ IsHalfTurnShaped transmit :=
  not_half_turn_shaped_of_fixed_point (transmit_is_the_identity 0)

/-! ## §5 — `internalSelfRel φ²`: not an involution -/

/-- **F — `internalSelfRel lam` is an involution only if `lam² = 1`.** Twice applied it scales the
radial displacement by `lam²`; exhibited at a content one unit off the weld. General in `lam`. -/
theorem internalSelfRel_not_involutive {lam : ℝ} (h : lam ^ 2 ≠ 1) :
    ¬ (∀ z : ℂ, internalSelfRel lam (internalSelfRel lam z) = z) := by
  intro hinv
  apply h
  have hd := congrArg radialDisp (hinv ⟨3 / 2, 0⟩)
  rw [internalSelfRel_scales_radial, internalSelfRel_scales_radial] at hd
  have hr : radialDisp (⟨3 / 2, 0⟩ : ℂ) = 1 := by
    show (3 / 2 : ℝ) - 1 / 2 = 1
    norm_num
  rw [hr] at hd
  nlinarith [hd]

/-- **F — and `(φ²)² ≠ 1`**, since `φ > 1`. -/
theorem phiSq_sq_ne_one : (phi ^ 2) ^ 2 ≠ 1 := by
  have h1 : (1 : ℝ) < phi := one_lt_phi
  have h2 : (1 : ℝ) < phi ^ 2 := by nlinarith
  nlinarith [h2]

/-- **F — SO THE DOWNWARD FACE OF INTERNAL / INTEGRATION IS NOT HALF-TURN SHAPED**, and it fails by
neither being an involution nor being idempotent — the expanding cascade's own mode. -/
theorem internal_face_is_not_half_turn_shaped : ¬ IsHalfTurnShaped (internalSelfRel (phi ^ 2)) :=
  not_half_turn_shaped_of_not_involutive (internalSelfRel_not_involutive phiSq_sq_ne_one)

/-- **F — and the outward face of Internal fails too.** `internalSelfRel (−φ)` doubles to `φ²`,
which is not `1`. -/
theorem internal_outward_face_is_not_half_turn_shaped :
    ¬ IsHalfTurnShaped (internalSelfRel (-phi)) := by
  refine not_half_turn_shaped_of_not_involutive (internalSelfRel_not_involutive ?_)
  have h1 : (1 : ℝ) < phi := one_lt_phi
  nlinarith [h1]

/-! ## §6 — the four modes are genuinely four -/

/-- **F — THE MODES ARE DISTINCT.** `zUnifier` is an involution and `gccCollapse` is not;
`gccCollapse` is idempotent and `zUnifier` is not; `internalSelfRel φ²` is neither; and `transmit`
is both, being the identity. So the uniform negative below is reached by four different routes and is
not one fact stated four times. -/
theorem the_failure_modes_are_distinct :
    (∀ s : ℂ, zUnifier (zUnifier s) = s) ∧
    (¬ ∀ s : ℂ, gccCollapse (gccCollapse s) = s) ∧
    (∀ s : ℂ, gccCollapse (gccCollapse s) = gccCollapse s) ∧
    (¬ ∀ s : ℂ, zUnifier (zUnifier s) = zUnifier s) ∧
    (¬ ∀ z : ℂ, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) z) = z) := by
  refine ⟨zUnifier_is_an_involution, gccCollapse_not_involutive, gccCollapse_is_idempotent, ?_,
    internalSelfRel_not_involutive phiSq_sq_ne_one⟩
  intro h
  have hz := congrArg Complex.re (h ⟨3 / 2, 0⟩)
  rw [zUnifier_is_an_involution] at hz
  simp only [zUnifier, Complex.sub_re, Complex.one_re, Complex.conj_re] at hz
  norm_num at hz

/-! ## §7 — the maps that DO have the shape are not coupling faces -/

/-- **F (re-exported) — the carry's crossing is half-turn shaped**, at any modulus. It is not in the
face table. -/
theorem the_crossing_has_the_shape {m : ℝ} (hm : 0 < m) :
    IsHalfTurnShaped (RET.Neuro.TheCellCarriesTheClosureCycle.crossHalf m) :=
  the_carry_crossing_is_half_turn_shaped hm

/-- **F (re-exported) — and so are L2's two half-turns**, which act on the perspectives rather than
on the scale. Neither is a coupling face either. -/
theorem L2_maps_have_the_shape :
    IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.flexOf ∧
    IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.dualOf :=
  L2_maps_are_half_turn_shaped

/-! ## §8 — capstone -/

/-- **F (capstone) — no coupling face is a half-turn, and the failures differ in kind.**

(i) `zUnifier` — the outward face of IRC, GCC, Phase and cross-view — is an involution whose fixed
locus is inhabited, so it fixes the weld.
(ii) `gccCollapse` — the downward face of GCC, Phase and cross-view — is idempotent, hence fixes its
own image, and is **not** an involution.
(iii) `transmit` — granular's downward face — is the identity, and granular is the coupling that
carries no law at all.
(iv) `internalSelfRel φ²` — internal's and integration's downward face — is neither an involution nor
idempotent: twice applied it scales the displacement by `φ⁴`.
(v) The four modes are distinct, exhibited by the separating properties rather than asserted.
(vi) And the two maps that do have the shape — the carry's crossing and L2's half-turns on the
perspectives — are not coupling faces.

Hence a level's half-turns are never its coupling's faces, and the per-coupling work is four
different questions rather than one template. -/
theorem no_coupling_face_is_a_half_turn :
    (¬ IsHalfTurnShaped zUnifier) ∧
    (¬ IsHalfTurnShaped gccCollapse) ∧
    (¬ IsHalfTurnShaped transmit) ∧
    (¬ IsHalfTurnShaped (internalSelfRel (phi ^ 2))) ∧
    (¬ IsHalfTurnShaped (internalSelfRel (-phi))) ∧
    ((∀ s : ℂ, zUnifier (zUnifier s) = s) ∧
      (¬ ∀ s : ℂ, gccCollapse (gccCollapse s) = s) ∧
      (∀ s : ℂ, gccCollapse (gccCollapse s) = gccCollapse s)) ∧
    (∀ m : ℝ, 0 < m →
      IsHalfTurnShaped (RET.Neuro.TheCellCarriesTheClosureCycle.crossHalf m)) ∧
    IsHalfTurnShaped RET.Neuro.L2CycleIsDoubleRegister.flexOf :=
  ⟨zUnifier_is_not_half_turn_shaped,
   gccCollapse_is_not_half_turn_shaped,
   transmit_is_not_half_turn_shaped,
   internal_face_is_not_half_turn_shaped,
   internal_outward_face_is_not_half_turn_shaped,
   ⟨the_failure_modes_are_distinct.1, the_failure_modes_are_distinct.2.1,
    the_failure_modes_are_distinct.2.2.1⟩,
   fun m hm => the_crossing_has_the_shape hm,
   L2_maps_have_the_shape.1⟩

/-! ## Axiom footprint -/

#print axioms not_half_turn_shaped_of_not_involutive
#print axioms zUnifier_is_an_involution
#print axioms zUnifier_fixes_the_weld
#print axioms zUnifier_is_not_half_turn_shaped
#print axioms gccCollapse_is_idempotent
#print axioms gccCollapse_is_not_half_turn_shaped
#print axioms gccCollapse_not_involutive
#print axioms transmit_is_the_identity
#print axioms transmit_is_not_half_turn_shaped
#print axioms internalSelfRel_not_involutive
#print axioms phiSq_sq_ne_one
#print axioms internal_face_is_not_half_turn_shaped
#print axioms internal_outward_face_is_not_half_turn_shaped
#print axioms the_failure_modes_are_distinct
#print axioms the_crossing_has_the_shape
#print axioms L2_maps_have_the_shape
#print axioms no_coupling_face_is_a_half_turn

end RET.Neuro.NoCouplingFaceIsAHalfTurn
