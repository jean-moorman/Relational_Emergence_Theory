/-
Copyright (c) 2026 RET program. GPL-3.0.

# IdempotentLawForcesTheFaceMultiplier — an idempotent law on the coupling quotient constrains its
  coupling's `ℂ`-face: through any realization whatever, the face's radial displacement multiplier is
  forced to `0` or `1`, or else the realization puts its whole image on the weld and witnesses
  nothing; this is the criterion that retired the internal coupling's idempotence law

## ⚠ AUDIT 2026-10-06 — §5's radial coordinate realizes the return by the erasure, on one rung

§1–§4 are general — any idempotent quotient operation, any face, any intertwiner — and are not
affected. §5 (`radOn`, `rad`, `collapseWitness`) is not RET-native, in three places.

* **The target holds one output of the carry.** `radialDisp s = Re s − ½` is a single real centred on
  one rung's weld. The return has two outputs, the within-rung position and the carried rung
  (`WeldIsCarryNotErasure.carry_conserves`, `carry_injective`); a single real holds only the first.
  So `radOn` sends `gcc _` and `integration _` to the constant `0`, which on this register is
  `WeldIsCarryNotErasure.erase` — the map `PlasticRegisterIsForced.erasure_is_barred_given_gpn` bars.
  Every generated term's realization is therefore independent of the passage count.
* **`c` is the carried rung, not a free real.** The bedrock receives radial content only through the
  return's carry: each completed passage carries one rung
  (`TheLegsForceTheDoubling.completion_carries_and_rebases`) and the sink end of rung `n` is the bedrock
  of rung `n + 1` (`TheThreeLivesWithinTheRung.the_sink_end_is_the_next_bedrock`). The former reading
  of `the_witness_is_scale_free` — that an absolute placement "attaches outside the derivation" —
  asserted structure outside the self-relation and is withdrawn.
* **The pass-through clauses are chosen, not shipped faces.** Only the `gcc` clause (`0`,
  `gccCollapse_multiplier`) and the `granular` clause (`1`, `transmit_multiplier`) are shipped
  multipliers. The internal coupling's face multiplies by `φ²` (`internal_multiplier`), and its clause
  here passes the value through; no shipped theorem gives a pass-through for `phase` or `crossView`
  either. The internal coupling acts on within-passage content and not on the bedrock, which is IRC's
  role (maintainer, 2026-10-06).

Downstream, `TheRealizationIsTheSpiral.spiral` is `collapseWitness` plus the winding, so its radial
coordinate and what is stated on it (`TheSinkReadingIsTheSourceReading`,
`TheArrowsEndsForceTheReflection`, the RH-antecedent discharge "at every bedrock scale") read this
rung-0 erasure. The realization is re-founded on the rung, its scale view and the winding, with
realized content the reconciliation's own output, in `TheRealizationIsTheSpiral` §2b
(`carryPoint`); content does not sit off the weld, so the within-rung position is not a coordinate.

## What this is for

The RH antecedent is discharged on `ℂ`, against `GCCSpectralCollapse.gccCollapse`; generation is
defined on the quotient `GenF`, against `GPNStrongFullCouplingLaws.gccF`
(`GeneratedTermsAreRealizedOnTheWeld`). Joining them needs a **realization** — a map carrying the
quotient's operations to the couplings' shipped faces. This module supplies the constraint every such
map must satisfy, and applies it.

The constraint is not about the collapse in particular. It is about **any** operation the quotient
makes idempotent.

## The criterion

For any idempotent `C` on the quotient, any face `f` acting on the radial displacement by `mu`, and
any `R` intertwining them, the idempotence pushes along `R`'s image
(`intertwined_face_is_idempotent_on_the_image`), giving

  > `mu · (mu · d) = mu · d` at every `d = radialDisp (R q)`
  > (`realization_forces_the_multiplier_equation`)

and hence `mu ∈ {0,1}` **or** every `d` is zero — the image entirely on the weld
(`realizable_forces_multiplier_or_radial_blindness`). This is
`TheIdentificationIsTheCollapse.idempotent_displacement_multiplier` moved one level: there the
*face's* own idempotence forces `mu`; here the *quotient law* does, through any intertwiner.

**A radially blind realization is not a weak realization, it is a vacuous one.** It sends the bedrock
and a fully collapsed term to the same weld, so it cannot witness that generated content is on the
weld — it puts *all* content there whatever the content is. Used in the antecedent chain it would
make the conclusion hold because the map is blind, not because generation lands anywhere.

## Why an expanding face cannot carry an idempotent law

The mechanism, and it is measurable. `InternalSelfRelationClosure.internalSelfRel_iterate_radial`
gives `radialDisp (f^[n] s) = lam^n · radialDisp s`, and off the weld with `lam > 1` the map
`n ↦ lam^n · d` is injective (`the_face_is_count_faithful`): the displacement records how many times
the face was applied. An idempotent law identifies one application with two. So the law asserts an
identification the face refutes, and the only maps that satisfy both are the ones that see neither —
the radially blind.

## The law this retired

`GPNStrongFullCouplingLaws` carried `internal_idem : internal (internal x) = internal x`, glossed as
*"the `x(x)=x` self-relation fixed-point"*. The internal coupling's shipped face is
`internalSelfRel φ²` with multiplier `φ²` (`TheIdentificationIsTheCollapse.internal_multiplier`), and
`φ² ∉ {0,1}` (`phiSq_is_not_idempotent`). By the criterion, **every** realization of that coupling by
that face was radially blind (`internal_realization_is_radially_blind`), and such realizations exist
(`internal_realizations_exist` — any constant at a weld point), so the law was not merely unproved,
it was **unrealizable**: it admitted only maps that witness nothing.

The maintainer's ruling (2026-09-03) was to drop `internal_idem`, on the ground that `x(x)=x` at the
internal coupling is a **fixed-point condition on content** — which is exactly what
`InternalSelfRelationClosure.cascadeStable_iff_selfRelates` proves it to be — and not idempotence of
the operation. The law is gone from `FullCouplingRel`; the theorems below that used it now take the
idempotence as an **explicit hypothesis**, so they record why it went without asserting it.

The defect was one cell, not a layer. Of the three couplings that carried an idempotence law, `gcc`
and `phase` have `μ = 0` faces and pass the criterion; `internal` alone did not.

## What is NOT claimed

**That `internalF` is now non-idempotent.** Dropping a law removes an identification; it does not
assert the negation. Proving `internalF (internalF q) ≠ internalF q` needs an invariant separating
the two through the *remaining* laws, and none is offered.

**That `collapseWitness` is the whole realization.** It realizes the collapse and the section
simultaneously, non-blindly, which shows the criterion's permitted branch is inhabited; it is
isometrically constant, so it carries only the radial register.

`TheRealizationIsTheSpiral.no_realization_of_the_collapse_moves_the_isometric`: a realization of the
collapse by `gccCollapse` keeps the isometric coordinate, and a realization of the section by
`transmit` moves nothing. `TheRealizationIsTheSpiral.spiral` is `collapseWitness` plus the return
loop's winding, and `collapseWitness` is its winding-zero fibre.

**Anything about `crossView`.** Not because of an arity mismatch — that reason is withdrawn
(2026-09-08): cross-view's content-arity 2 was the classical import, and the constructor is now unary
like every other. The criterion is about **idempotent** quotient laws, and cross-view now carries no
quotient law at all (`GPNStrongFullCouplingLaws`, same retraction), so there is nothing here for the
criterion to act on. Its native content is a section/retraction pair between two registers, whose
asymmetry lives at the register level.

## What is proved

F (0-sorry, no `native_decide`): the count-faithfulness of an expanding face off the weld; the
criterion in three steps and its corollary; the internal application under an explicit idempotence
hypothesis, together with the existence of such realizations, so the blindness result is not
vacuously true; the construction of `rad`, its descent through every clause of the relation, the
witness's two intertwinings, its value at an integration output as the collapse of its value at the
section's output (`collapseWitness_intertwines_the_generator`, from `rad_integrationF`), and its
non-blindness at every non-zero bedrock value.
-/

import RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
import RET.Convergence.TheIdentificationIsTheCollapse
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.IdempotentLawForcesTheFaceMultiplier

open Complex
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws
  (FullCouplingRel GenF GenF.mk gccF granularF internalF phaseF integrationF
   gccF_idem phaseF_idem)
open RET.Convergence.GranularAmbientViewAsPointing (radialDisp transmit transmit_faithful)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.InternalSelfRelationClosure
  (internalSelfRel internalSelfRel_scales_radial internalSelfRel_iterate_radial)
open RET.Convergence.CouplingOutwardLegInstantiation (ActsOnDisp transmit_downward)
open RET.Convergence.TheIdentificationIsTheCollapse
  (internal_multiplier phiSq_is_not_idempotent internal_face_is_not_idempotent
   gccCollapse_multiplier transmit_multiplier)
open RET.Convergence.GL2ZMobiusOrbits (phi one_lt_phi phi_sq)

variable {α : Type}

/-! ## §1 — why an expanding face cannot carry an idempotent law -/

/-- **F (re-exported) — the face scales the radial displacement by `lam^n` under `n` applications.**
The isometric coordinate is untouched, so this is the whole of what iterating the face does. -/
theorem the_face_carries_the_count (lam : ℝ) (s : ℂ) (n : ℕ) :
    radialDisp ((internalSelfRel lam)^[n] s) = lam ^ n * radialDisp s :=
  internalSelfRel_iterate_radial lam s n

theorem pow_strictMono {lam : ℝ} (h : 1 < lam) : StrictMono (fun n : ℕ => lam ^ n) := by
  intro m n hmn
  exact pow_lt_pow_right₀ h hmn

/-- **F — THE COUNT IS RECOVERABLE, off the weld.** For an expanding face and a point with
non-vanishing radial displacement, distinct application counts give distinct displacements. So an
idempotent law — which identifies one application with two — asserts an identification the face
refutes. -/
theorem the_face_is_count_faithful {lam : ℝ} (hlam : 1 < lam) {s : ℂ} (hs : radialDisp s ≠ 0)
    {m n : ℕ} (h : radialDisp ((internalSelfRel lam)^[m] s) =
      radialDisp ((internalSelfRel lam)^[n] s)) : m = n := by
  rw [the_face_carries_the_count, the_face_carries_the_count] at h
  exact (pow_strictMono hlam).injective (mul_right_cancel₀ hs h)

/-- **F — the two-step instance, which is the one the criterion uses.** Off the weld a second
application genuinely moves the displacement. -/
theorem two_applications_differ {lam : ℝ} (hlam : 1 < lam) {s : ℂ} (hs : radialDisp s ≠ 0) :
    radialDisp (internalSelfRel lam (internalSelfRel lam s)) ≠
      radialDisp (internalSelfRel lam s) := by
  rw [internalSelfRel_scales_radial, internalSelfRel_scales_radial]
  intro hc
  have hlam0 : lam ≠ 0 := ne_of_gt (by linarith)
  have h2 : lam * radialDisp s = radialDisp s := mul_left_cancel₀ hlam0 hc
  have h3 : (lam - 1) * radialDisp s = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linarith
  · exact hs h

/-- **F (re-exported) — and the shipped internal face is not idempotent**, which is the same fact
stated as the substrate states it. -/
theorem the_face_is_not_idempotent :
    ¬ (∀ s : ℂ, internalSelfRel (phi ^ 2) (internalSelfRel (phi ^ 2) s)
        = internalSelfRel (phi ^ 2) s) :=
  internal_face_is_not_idempotent

/-! ## §2 — the criterion -/

/-- A **realization** of a quotient operation `C` by a face `f`: a map intertwining them. -/
def Realizes (C : GenF α → GenF α) (f : ℂ → ℂ) (R : GenF α → ℂ) : Prop :=
  ∀ q : GenF α, R (C q) = f (R q)

/-- A realization is **radially blind** when every point of its image sits on the weld. Such a map
sends the bedrock and a collapsed term to the same place, so it witnesses nothing about where content
lands: it puts everything on the weld whatever the content is. -/
def RadiallyBlind (R : GenF α → ℂ) : Prop := ∀ q : GenF α, radialDisp (R q) = 0

/-- **F — STEP ONE: an idempotent quotient operation makes its face idempotent along the image.**
Nothing about registers or multipliers enters; this is the intertwining applied twice against the
operation's own law. -/
theorem intertwined_face_is_idempotent_on_the_image
    {C : GenF α → GenF α} {f : ℂ → ℂ} {R : GenF α → ℂ}
    (hC : ∀ q, C (C q) = C q) (hR : Realizes C f R) (q : GenF α) :
    f (f (R q)) = f (R q) := by
  have h := congrArg R (hC q)
  rw [hR (C q), hR q] at h
  exact h

/-- **F — STEP TWO: hence the multiplier equation, at every point of the image.** -/
theorem realization_forces_the_multiplier_equation
    {C : GenF α → GenF α} {f : ℂ → ℂ} {mu : ℝ} {R : GenF α → ℂ}
    (hC : ∀ q, C (C q) = C q) (hf : ActsOnDisp f mu) (hR : Realizes C f R) (q : GenF α) :
    mu * (mu * radialDisp (R q)) = mu * radialDisp (R q) := by
  have h := intertwined_face_is_idempotent_on_the_image hC hR q
  have h2 := congrArg radialDisp h
  rwa [hf (f (R q)), hf (R q)] at h2

/-- **F — THE CRITERION. An idempotent quotient law is realizable by a face of multiplier `mu` only
if `mu ∈ {0,1}`, or else the realization is radially blind.**

So a law imposed upstairs constrains the face downstairs, through any intertwiner whatever. This is
`idempotent_displacement_multiplier` moved one level — there the face's own idempotence forces `mu`;
here the quotient law's does. -/
theorem realizable_forces_multiplier_or_radial_blindness
    {C : GenF α → GenF α} {f : ℂ → ℂ} {mu : ℝ} {R : GenF α → ℂ}
    (hC : ∀ q, C (C q) = C q) (hf : ActsOnDisp f mu) (hR : Realizes C f R) :
    (mu = 0 ∨ mu = 1) ∨ RadiallyBlind R := by
  by_cases hb : RadiallyBlind R
  · exact Or.inr hb
  · left
    obtain ⟨q, hq⟩ : ∃ q : GenF α, radialDisp (R q) ≠ 0 := by
      by_contra hcon
      exact hb fun q => by
        by_contra hn
        exact hcon ⟨q, hn⟩
    have h := realization_forces_the_multiplier_equation hC hf hR q
    have hmu : mu * mu = mu := mul_right_cancel₀ hq (by linear_combination h)
    rcases mul_eq_zero.mp (show mu * (mu - 1) = 0 by linear_combination hmu) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)

/-! ## §3 — the law this retired

`internal_idem` is no longer in `FullCouplingRel`, so the theorems here take its idempotence as an
**explicit hypothesis**. They record what the law cost while it stood; they do not assert it. -/

/-- **F — `φ²` is neither `0` nor `1`**, re-exported at the point of use. -/
theorem the_internal_multiplier_is_neither : phi ^ 2 ≠ 0 ∧ phi ^ 2 ≠ 1 :=
  phiSq_is_not_idempotent

/-- **F — WHAT THE LAW COST. Had the internal coupling been idempotent on the quotient, every
realization of it by its shipped face would be radially blind:** every point of the image on the
weld, so the map separates nothing and witnesses nothing.

The hypothesis is exactly the retracted `internal_idem`. This is the theorem the ruling acted on. -/
theorem internal_realization_is_radially_blind
    (hidem : ∀ q : GenF α, internalF (internalF q) = internalF q)
    {R : GenF α → ℂ} (hR : Realizes internalF (internalSelfRel (phi ^ 2)) R) :
    RadiallyBlind R := by
  rcases realizable_forces_multiplier_or_radial_blindness hidem internal_multiplier hR with hmu | hb
  · exfalso
    rcases hmu with h | h
    · exact the_internal_multiplier_is_neither.1 h
    · exact the_internal_multiplier_is_neither.2 h
  · exact hb

/-- **F — AND SUCH REALIZATIONS EXIST**, so the previous theorem was never vacuously true. Any
constant map at a point of the weld realizes the internal coupling by its shipped face: the face
fixes the weld, so the intertwining holds on both coordinates.

This is what made the law **unrealizable rather than merely unproved** — the maps were there, and
every one of them was blind. -/
theorem internal_realizations_exist (y : ℝ) :
    Realizes (α := α) internalF (internalSelfRel (phi ^ 2)) (fun _ => (⟨1 / 2, y⟩ : ℂ)) := by
  intro q
  apply Complex.ext
  · show (1 / 2 : ℝ) = 1 / 2 + phi ^ 2 * radialDisp (⟨1 / 2, y⟩ : ℂ)
    unfold radialDisp
    norm_num
  · rfl

/-- **F (assembled) — the ground of the retraction.** Realizations of the internal coupling by its
shipped dynamics face exist, and under the retracted law every one of them was radially blind. A law
admitting only witnesses that witness nothing is not a weak law; it is an unrealizable one. -/
theorem the_retracted_law_was_unrealizable
    (hidem : ∀ q : GenF α, internalF (internalF q) = internalF q) :
    (∃ R : GenF α → ℂ, Realizes internalF (internalSelfRel (phi ^ 2)) R) ∧
    (∀ R : GenF α → ℂ, Realizes internalF (internalSelfRel (phi ^ 2)) R → RadiallyBlind R) :=
  ⟨⟨fun _ => (⟨1 / 2, 0⟩ : ℂ), internal_realizations_exist 0⟩,
   fun R hR => internal_realization_is_radially_blind hidem hR⟩

/-! ## §4 — the laws that survive the criterion -/

/-- **F (re-exported) — the two surviving idempotent laws have `μ = 0` faces**, so they pass the
criterion, and the section's face has `μ = 1`. The split is not a classification imposed on the
couplings; it is the criterion evaluated at each shipped face. -/
theorem the_surviving_laws_pass :
    (∀ q : GenF α, gccF (gccF q) = gccF q) ∧
    (∀ q : GenF α, phaseF (phaseF q) = phaseF q) ∧
    ActsOnDisp gccCollapse 0 ∧ ActsOnDisp transmit 1 :=
  ⟨gccF_idem, phaseF_idem, gccCollapse_multiplier, transmit_multiplier⟩

/-! ## §5 — the permitted branch is inhabited: a radially non-blind witness -/

/-- The radial coordinate of a cascade term, with the bedrock at `c`. The collapse clause is the
shipped multiplier `0` (`gccCollapse_multiplier`) and the section clause the shipped multiplier `1`
(`transmit_multiplier`). The terminal coupling's clause is `0`, which every realization of it by the
sink reading has (`TheSinkReadingIsTheSourceReading.realizing_integration_forces_zero_radial`). The
`internal`, `phase` and `crossView` clauses pass the value through; they are not their faces'
actions (see the module's 2026-10-06 audit). -/
noncomputable def radOn (c : ℝ) : Gen α → ℝ
  | .irc => c
  | .raw _ => c
  | .gcc _ => 0
  | .internal x => radOn c x
  | .crossView x => radOn c x
  | .phase x => radOn c x
  | .granular x => radOn c x
  | .integration _ => 0

/-- **F — the radial coordinate descends through EVERY clause of the coupling relation.** The two
laws and the six congruences. The collapse and the terminal coupling are constant at `0`, which
discharges their clauses outright; the section and the remaining couplings pass the value through.

*Corrected 2026-09-08.* Cross-view's clause was `max (radOn c x) (radOn c y)`, discharging a symmetry
law by `max_comm`; both the law and the second argument are retracted, so the clause is a
pass-through like the other unary couplings' and asserts no radial action of its own. -/
theorem radOn_respects (c : ℝ) {a b : Gen α} (h : FullCouplingRel a b) :
    radOn c a = radOn c b := by
  induction h with
  | gcc_idem x => rfl
  | phase_idem x => rfl
  | gcc_congr h ih => rfl
  | internal_congr h ih => exact ih
  | phase_congr h ih => exact ih
  | granular_congr h ih => exact ih
  | integration_congr h ih => rfl
  | crossView_congr h ih => exact ih

/-- The radial coordinate on the quotient, at bedrock scale `c`. -/
noncomputable def rad (c : ℝ) : GenF α → ℝ :=
  Quot.lift (radOn c) (fun _ _ h => radOn_respects c h)

@[simp] theorem rad_mk (c : ℝ) (g : Gen α) : rad c (GenF.mk g) = radOn c g := rfl

theorem rad_gccF (c : ℝ) (q : GenF α) : rad c (gccF q) = 0 :=
  Quot.inductionOn q (fun _ => rfl)

theorem rad_granularF (c : ℝ) (q : GenF α) : rad c (granularF q) = rad c q :=
  Quot.inductionOn q (fun _ => rfl)

theorem rad_integrationF (c : ℝ) (q : GenF α) : rad c (integrationF q) = 0 :=
  Quot.inductionOn q (fun _ => rfl)

theorem rad_bedrock (c : ℝ) : rad c (GenF.mk (Gen.irc : Gen α)) = c := rfl

/-- The witness realization: the radial coordinate placed on the closure coordinate, at zero
isometric content. -/
noncomputable def collapseWitness (c : ℝ) (q : GenF α) : ℂ := ⟨1 / 2 + rad c q, 0⟩

@[simp] theorem collapseWitness_re (c : ℝ) (q : GenF α) :
    (collapseWitness c q).re = 1 / 2 + rad c q := rfl

@[simp] theorem collapseWitness_im (c : ℝ) (q : GenF α) : (collapseWitness c q).im = 0 := rfl

theorem collapseWitness_radialDisp (c : ℝ) (q : GenF α) :
    radialDisp (collapseWitness c q) = rad c q := by
  unfold radialDisp
  rw [collapseWitness_re]
  ring

/-- **F — the witness realizes the COLLAPSE.** `μ = 0` is a permitted branch, and it is inhabited. -/
theorem collapseWitness_intertwines_the_collapse (c : ℝ) :
    Realizes (α := α) gccF gccCollapse (collapseWitness c) := by
  intro q
  apply Complex.ext
  · rw [collapseWitness_re, rad_gccF, GCCSpectralCollapse.gccCollapse_re]; ring
  · rw [collapseWitness_im, GCCSpectralCollapse.gccCollapse_im, collapseWitness_im]

/-- **F — and it realizes the SECTION**, simultaneously. `μ = 1` is the other permitted branch, and
the section's face is the identity, so the same map serves. -/
theorem collapseWitness_intertwines_the_section (c : ℝ) :
    Realizes (α := α) granularF transmit (collapseWitness c) := by
  intro q
  rw [transmit_faithful]
  apply Complex.ext
  · rw [collapseWitness_re, rad_granularF, collapseWitness_re]
  · rw [collapseWitness_im, collapseWitness_im]

/-- **F — and the GENERATOR's output is the collapse of the section's output**, by the integration
clause of `radOn` (`rad_integrationF`). -/
theorem collapseWitness_intertwines_the_generator (c : ℝ) (q : GenF α) :
    collapseWitness c (integrationF q) = gccCollapse (collapseWitness c (granularF q)) :=
  Complex.ext (by rw [collapseWitness_re, rad_integrationF, GCCSpectralCollapse.gccCollapse_re]; ring)
    (by rw [collapseWitness_im, GCCSpectralCollapse.gccCollapse_im, collapseWitness_im])

/-- **F — THE WITNESS IS NOT RADIALLY BLIND**, at any non-zero bedrock scale. So the criterion's
permitted branch is genuinely inhabited, and not only by maps that witness nothing. -/
theorem collapseWitness_is_not_radially_blind (c : ℝ) (hc : c ≠ 0) :
    ¬ RadiallyBlind (α := α) (collapseWitness c) := by
  intro hb
  have h := hb (GenF.mk (Gen.irc : Gen α))
  rw [collapseWitness_radialDisp, rad_bedrock] at h
  exact hc h

/-- **F — and it separates**: the bedrock and its collapse have different radial displacements. This
is exactly what a blind realization cannot do. -/
theorem collapseWitness_separates (c : ℝ) (hc : c ≠ 0) :
    radialDisp (collapseWitness c (GenF.mk (Gen.irc : Gen α))) ≠
      radialDisp (collapseWitness c (gccF (GenF.mk (Gen.irc : Gen α)))) := by
  rw [collapseWitness_radialDisp, collapseWitness_radialDisp, rad_gccF, rad_bedrock]
  exact hc

/-- **F — for every bedrock value the collapse's image has zero radial displacement, and for every
non-zero bedrock value the bedrock's does not; and the witness realizes the collapse at every
bedrock value.** The bedrock value is the carried rung (see the module's 2026-10-06 audit). -/
theorem the_witness_is_scale_free :
    (∀ (c : ℝ) (q : GenF α), radialDisp (collapseWitness c (gccF q)) = 0) ∧
    (∀ c : ℝ, c ≠ 0 →
      radialDisp (collapseWitness c (GenF.mk (Gen.irc : Gen α))) ≠ 0) ∧
    (∀ c : ℝ, Realizes (α := α) gccF gccCollapse (collapseWitness c)) := by
  refine ⟨fun c q => ?_, fun c hc => ?_, fun c => collapseWitness_intertwines_the_collapse c⟩
  · rw [collapseWitness_radialDisp, rad_gccF]
  · rw [collapseWitness_radialDisp, rad_bedrock]; exact hc

/-! ## §6 — capstone -/

/-- **F (capstone) — an idempotent quotient law forces its face's multiplier.**

(i) An expanding face is faithful to its application count off the weld, so an idempotent law — which
identifies one application with two — asserts an identification the face refutes.
(ii) The criterion: for any idempotent `C`, any face of multiplier `mu`, and any intertwiner, either
`mu ∈ {0,1}` or the realization is radially blind — its whole image on the weld, witnessing nothing.
(iii) Applied to the internal coupling under the now-retracted `internal_idem`: its face's multiplier
is `φ²`, neither `0` nor `1`, so every realization was blind — and such realizations exist, so the
law admitted only witnesses that witness nothing. That is the ground on which it was dropped.
(iv) The surviving idempotent laws pass: `gcc` and `phase` have `μ = 0` faces, and the section's is
`μ = 1`.
(v) And the permitted branch is inhabited non-blindly: a radial coordinate descending through every
clause of the relation realizes the collapse and the section simultaneously, separating the bedrock
from its collapse at every non-zero bedrock value. -/
theorem idempotent_law_forces_the_face_multiplier :
    (∀ (lam : ℝ), 1 < lam → ∀ (s : ℂ), radialDisp s ≠ 0 →
      radialDisp (internalSelfRel lam (internalSelfRel lam s)) ≠
        radialDisp (internalSelfRel lam s)) ∧
    (∀ {C : GenF α → GenF α} {f : ℂ → ℂ} {mu : ℝ} {R : GenF α → ℂ},
      (∀ q, C (C q) = C q) → ActsOnDisp f mu → Realizes C f R →
      (mu = 0 ∨ mu = 1) ∨ RadiallyBlind R) ∧
    ((∀ q : GenF α, internalF (internalF q) = internalF q) →
      (∃ R : GenF α → ℂ, Realizes internalF (internalSelfRel (phi ^ 2)) R) ∧
      (∀ R : GenF α → ℂ, Realizes internalF (internalSelfRel (phi ^ 2)) R → RadiallyBlind R)) ∧
    ((∀ q : GenF α, gccF (gccF q) = gccF q) ∧ ActsOnDisp gccCollapse 0) ∧
    (∀ c : ℝ, Realizes (α := α) gccF gccCollapse (collapseWitness c)) ∧
    (∀ c : ℝ, Realizes (α := α) granularF transmit (collapseWitness c)) ∧
    (∀ c : ℝ, c ≠ 0 → ¬ RadiallyBlind (α := α) (collapseWitness c)) :=
  ⟨fun lam hlam s hs => two_applications_differ hlam hs,
   fun hC hf hR => realizable_forces_multiplier_or_radial_blindness hC hf hR,
   fun hidem => the_retracted_law_was_unrealizable hidem,
   ⟨gccF_idem, gccCollapse_multiplier⟩,
   collapseWitness_intertwines_the_collapse,
   collapseWitness_intertwines_the_section,
   collapseWitness_is_not_radially_blind⟩

/-! ## Axiom footprint -/

#print axioms the_face_carries_the_count
#print axioms the_face_is_count_faithful
#print axioms two_applications_differ
#print axioms the_face_is_not_idempotent
#print axioms intertwined_face_is_idempotent_on_the_image
#print axioms realization_forces_the_multiplier_equation
#print axioms realizable_forces_multiplier_or_radial_blindness
#print axioms internal_realization_is_radially_blind
#print axioms internal_realizations_exist
#print axioms the_retracted_law_was_unrealizable
#print axioms the_surviving_laws_pass
#print axioms radOn_respects
#print axioms rad_gccF
#print axioms rad_granularF
#print axioms rad_bedrock
#print axioms collapseWitness_intertwines_the_collapse
#print axioms collapseWitness_intertwines_the_section
#print axioms collapseWitness_intertwines_the_generator
#print axioms collapseWitness_is_not_radially_blind
#print axioms collapseWitness_separates
#print axioms the_witness_is_scale_free
#print axioms idempotent_law_forces_the_face_multiplier

end RET.Convergence.IdempotentLawForcesTheFaceMultiplier
