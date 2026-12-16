/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnIsRealizedOnTheCover — a map returning each content to the midpoint of its two
  end-presentations is unique, and so is a return face of the ends' exchange with no privileged point;
  every realization carrying the collapse to `gccCollapse`, the section to `transmit` and the
  integration to either of them sends `integrationF q` and `gccF (granularF q)` to one point; the cover
  realization `coverQ b` is one, and puts every integration output on the weld

## §1 — the return read from the two end-presentations

`ReturnsToTheMediator I` is defined as `I s + I s = s + zUnifier s` for every `s`: `I s` is the midpoint
of `s` and its exchange. `reconcile zUnifier` satisfies it (`reconcile_returns_to_the_mediator`), and it
is the only map that does (`the_mediator_is_unique`). A return face of `zUnifier` with no privileged
point is `gccCollapse` (`the_return_face_is_unique_on_the_cover`).

## §2 — the cover realization

`coverOn b` is defined on the free cascade: the bedrock and the raw seeds at `b`, `gcc` by
`gccCollapse`, `granular` by `transmit`, `phase` by `reconcile zUnifier`, `internal` and `crossView` by
`transmit`, and `integration` by `reconcile zUnifier`. It respects every clause of
`GPNStrongFullCouplingLaws.FullCouplingRel` (`coverOn_respects`), so it descends to `coverQ b` on `GenF`.

## §3 — the radial presentation, in every return realization

For every realization `R : GenF α → ℂ` carrying `gccF` to `gccCollapse`, `granularF` to `transmit`, and
`integrationF` to a map `I` that returns each content to the mediator or is a return face of `zUnifier`
with no privileged point, `R (integrationF q) = R (gccF (granularF q))` for every `q`
(`the_radial_presentation_in_every_return_realization`). The integration premise names only the
integration's own face. So `integration = gcc ∘ granular` holds in every such realization; it is not a
clause of the coupling quotient, on which the two sides are distinct
(`GPNStrongFullCouplingLaws.integrationF_ne_gccF`).

## §4 — what the cover realization does

* Every map `I` with `ReturnsToTheMediator I`, and every return face of `zUnifier` with no privileged
  point, realizes `integrationF` exactly as `coverQ b` does (`the_realized_return_is_forced`).
* Every integration output has real part `½` and lies in `Weld zUnifier`
  (`every_generated_term_is_realized_on_the_weld`).
* `coverQ b (integrationF q) = coverQ b (gccF (granularF q))` for every `q`
  (`the_radial_presentation_on_the_cover`).

None of these results reads the `internal` or `crossView` clause of `coverOn`.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.GPNStrongFullCouplingLaws
import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.GranularAmbientViewAsPointing
import RET.Convergence.RHConverterFixedPointAssembly
import RET.Convergence.MirrorFaceReconciliation
import RET.Convergence.ReturnFaceIsTheSymmetrization
import RET.Convergence.GenerativeLinearityForcing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnIsRealizedOnTheCover

open Complex
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws
  (FullCouplingRel GenF gccF granularF integrationF)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_idempotent)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier zUnifier_fixed_locus)
open RET.Convergence.MirrorFaceReconciliation (reconcile reconcile_FE_eq_gccCollapse mirror_idempotent)
open RET.Convergence.ReturnFaceIsTheSymmetrization (IsReturnFace Weld returnFace_fixes_the_weld)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)

universe u

/-! ## §1 — the return read from the two end-presentations -/

/-- A map **returns each content to the mediator** of its two end-presentations when `I s` is the
midpoint of `s` and `zUnifier s`: `I s + I s = s + zUnifier s`. (A definition.) -/
def ReturnsToTheMediator (I : ℂ → ℂ) : Prop := ∀ s, I s + I s = s + zUnifier s

/-- **F — `reconcile zUnifier` returns each content to the mediator.** -/
theorem reconcile_returns_to_the_mediator : ReturnsToTheMediator (reconcile zUnifier) := fun s => by
  unfold reconcile; ring

/-- **F — and it is the only map that does.** -/
theorem the_mediator_is_unique {I : ℂ → ℂ} (h : ReturnsToTheMediator I) : I = reconcile zUnifier := by
  funext s
  have h1 := h s
  have h2 := reconcile_returns_to_the_mediator s
  have h3 : (2 : ℂ) * (I s - reconcile zUnifier s) = 0 := by linear_combination h1 - h2
  have h4 : I s - reconcile zUnifier s = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact h
  exact sub_eq_zero.mp h4

/-- **F — A RETURN FACE OF THE EXCHANGE WITH NO PRIVILEGED POINT IS THE PROJECTION ONTO THE WELD.** -/
theorem the_return_face_is_unique_on_the_cover (C : ℂ → ℂ) (hC : IsReturnFace zUnifier C)
    (hn : NoPrivilegedPoint C) : C = gccCollapse := by
  obtain ⟨φ, hφ⟩ := hn
  set w : ℂ := 1 / 2 with hw
  have hfix : ∀ z : ℂ, z.re = 1 / 2 → C z = z := fun z hz =>
    returnFace_fixes_the_weld hC ((zUnifier_fixed_locus z).mpr hz)
  have hCw : C w = w := hfix w (by simp [hw])
  let D : ℂ → ℂ := fun a => C (w + a) - w
  have hD : ∀ a, D a = φ a := fun a => by
    show C (w + a) - w = φ a
    rw [hφ, hCw]; ring
  have hDadd : ∀ a b, D (a + b) = D a + D b := fun a b => by
    show C (w + (a + b)) - w = (C (w + a) - w) + (C (w + b) - w)
    rw [← add_assoc, hφ, ← hD b]
    show C (w + a) + (C (w + b) - w) - w = (C (w + a) - w) + (C (w + b) - w)
    ring
  have hD0 : ∀ θ : ℝ, D ((θ : ℂ) * I) = (θ : ℂ) * I := fun θ => by
    show C (w + (θ : ℂ) * I) - w = (θ : ℂ) * I
    rw [hfix _ (by simp [hw])]; ring
  have hdepth : ∀ t : ℝ, D (t : ℂ) = 0 := fun t => by
    have hinv : C (zUnifier (w + t)) = C (w + t) := hC.invariant _
    have he : zUnifier (w + t) = w + ((-t : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [zUnifier, hw]; ring
      · simp [zUnifier, hw]
    rw [he] at hinv
    have hsym : D ((-t : ℝ) : ℂ) = D (t : ℂ) := by
      show C (w + ((-t : ℝ) : ℂ)) - w = C (w + (t : ℂ)) - w; rw [hinv]
    have hsum : D (t : ℂ) + D ((-t : ℝ) : ℂ) = 0 := by
      rw [← hDadd]
      push_cast
      show C (w + ((t : ℂ) + -(t : ℂ))) - w = 0
      rw [add_neg_cancel, add_zero, hCw, sub_self]
    rw [hsym] at hsum
    have : (2 : ℂ) * D (t : ℂ) = 0 := by linear_combination hsum
    simpa using this
  funext s
  have hs : s = w + (((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I) := by
    apply Complex.ext <;> simp [hw]
  have hCs : C s = w + D (((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I) := by
    conv_lhs => rw [hs]
    show C (w + _) = w + (C (w + _) - w); ring
  rw [hCs, hDadd, hdepth, hD0, zero_add]
  apply Complex.ext <;> simp [hw, gccCollapse]

/-! ## §2 — the cover realization -/

/-- The **cover realization** on the free cascade, at bedrock `b` (a definition): the bedrock and the
raw seeds at `b`; `gcc` by `gccCollapse`; `granular` by `transmit`; `phase` by `reconcile zUnifier`;
`internal` and `crossView` by `transmit`; `integration` by `reconcile zUnifier`. -/
noncomputable def coverOn {α : Type u} (b : ℂ) : Gen α → ℂ
  | .irc => b
  | .raw _ => b
  | .gcc x => gccCollapse (coverOn b x)
  | .granular x => transmit (coverOn b x)
  | .phase x => reconcile zUnifier (coverOn b x)
  | .internal x => transmit (coverOn b x)
  | .crossView x => transmit (coverOn b x)
  | .integration x => reconcile zUnifier (coverOn b x)

/-- **F — the cover realization respects every clause of the coupling relation.** -/
theorem coverOn_respects {α : Type u} (b : ℂ) {x y : Gen α} (h : FullCouplingRel x y) :
    coverOn b x = coverOn b y := by
  induction h with
  | gcc_idem x => exact gccCollapse_idempotent _
  | phase_idem x => exact mirror_idempotent _
  | gcc_congr _ ih => simp only [coverOn, ih]
  | internal_congr _ ih => simp only [coverOn, ih]
  | phase_congr _ ih => simp only [coverOn, ih]
  | granular_congr _ ih => simp only [coverOn, ih]
  | integration_congr _ ih => simp only [coverOn, ih]
  | crossView_congr _ ih => simp only [coverOn, ih]

/-- The cover realization on the coupling quotient, at bedrock `b` (a definition: `coverOn b`
descended through `coverOn_respects`). -/
noncomputable def coverQ {α : Type u} (b : ℂ) : GenF α → ℂ :=
  Quot.lift (coverOn b) (fun _ _ h => coverOn_respects b h)

theorem coverQ_gccF {α : Type u} (b : ℂ) (q : GenF α) :
    coverQ b (gccF q) = gccCollapse (coverQ b q) :=
  Quot.inductionOn q (fun _ => rfl)

theorem coverQ_granularF {α : Type u} (b : ℂ) (q : GenF α) :
    coverQ b (granularF q) = transmit (coverQ b q) :=
  Quot.inductionOn q (fun _ => rfl)

theorem coverQ_integrationF {α : Type u} (b : ℂ) (q : GenF α) :
    coverQ b (integrationF q) = reconcile zUnifier (coverQ b q) :=
  Quot.inductionOn q (fun _ => rfl)

theorem coverQ_bedrock {α : Type u} (b : ℂ) :
    coverQ b (GPNStrongFullCouplingLaws.GenF.mk (Gen.irc : Gen α)) = b := rfl

/-! ## §3 — the radial presentation, in every return realization -/

/-- **F — THE RADIAL PRESENTATION IN EVERY RETURN REALIZATION.** If `R` carries `gccF` to `gccCollapse`,
`granularF` to `transmit`, and `integrationF` to a map `I` that either returns each content to the
mediator of its end-presentations or is a return face of `zUnifier` with no privileged point, then
`R (integrationF q) = R (gccF (granularF q))` for every `q`. -/
theorem the_radial_presentation_in_every_return_realization {α : Type u} {I : ℂ → ℂ}
    (hI : ReturnsToTheMediator I ∨ (IsReturnFace zUnifier I ∧ NoPrivilegedPoint I))
    {R : GenF α → ℂ} (hgcc : ∀ q, R (gccF q) = gccCollapse (R q))
    (hsec : ∀ q, R (granularF q) = transmit (R q)) (hint : ∀ q, R (integrationF q) = I (R q))
    (q : GenF α) : R (integrationF q) = R (gccF (granularF q)) := by
  have hI' : I = gccCollapse := by
    rcases hI with h | ⟨hC, hn⟩
    · rw [the_mediator_is_unique h]; exact funext reconcile_FE_eq_gccCollapse
    · exact the_return_face_is_unique_on_the_cover I hC hn
  rw [hint, hgcc, hsec, transmit_faithful, hI']

/-! ## §4 — what the cover realization does -/

/-- **F — THE REALIZED RETURN IS FORCED, BY EITHER READING OF THE RETURN.** Every map returning each
content to the mediator of its end-presentations, and every return face of `zUnifier` with no privileged
point, realizes `integrationF` exactly as `coverQ b` does. -/
theorem the_realized_return_is_forced {α : Type u} (b : ℂ) :
    (∀ I : ℂ → ℂ, ReturnsToTheMediator I →
      ∀ q : GenF α, coverQ b (integrationF q) = I (coverQ b q)) ∧
    (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C →
      ∀ q : GenF α, coverQ b (integrationF q) = C (coverQ b q)) := by
  refine ⟨fun I hI q => ?_, fun C hC hn q => ?_⟩
  · rw [the_mediator_is_unique hI, coverQ_integrationF]
  · rw [the_return_face_is_unique_on_the_cover C hC hn, coverQ_integrationF,
      reconcile_FE_eq_gccCollapse]

/-- **F — EVERY INTEGRATION OUTPUT IS REALIZED ON THE WELD**: real part `½`, in `Weld zUnifier`. -/
theorem every_generated_term_is_realized_on_the_weld {α : Type u} (b : ℂ) (p : GenF α) :
    (coverQ b (integrationF p)).re = 1 / 2 ∧ coverQ b (integrationF p) ∈ Weld zUnifier := by
  have hre : (coverQ b (integrationF p)).re = 1 / 2 := by
    rw [coverQ_integrationF, reconcile_FE_eq_gccCollapse]; rfl
  exact ⟨hre, (zUnifier_fixed_locus _).mpr hre⟩

/-- **F — THE RADIAL PRESENTATION, ON THE COVER.** The cover realization sends an integration output
and the collapse of the section's output on the same argument to one point. -/
theorem the_radial_presentation_on_the_cover {α : Type u} (b : ℂ) (q : GenF α) :
    coverQ b (integrationF q) = coverQ b (gccF (granularF q)) := by
  rw [coverQ_integrationF, coverQ_gccF, coverQ_granularF, reconcile_FE_eq_gccCollapse,
    transmit_faithful]

/-! ## §5 — capstone -/

/-- **F (capstone) — the return is realized on the cover.**

(i) `reconcile zUnifier` is the only map returning each content to the midpoint of its two
end-presentations, and `gccCollapse` the only return face of `zUnifier` with no privileged point.
(ii) Every realization carrying `gccF` to `gccCollapse`, `granularF` to `transmit` and `integrationF` to
such a map or face sends `integrationF q` and `gccF (granularF q)` to one point.
(iii) Every such map and every such face realizes `integrationF` as `coverQ b` does.
(iv) Every integration output is realized with real part `½`, in `Weld zUnifier`.
(v) `coverQ b` sends `integrationF q` and `gccF (granularF q)` to one point. -/
theorem the_return_is_realized_on_the_cover {α : Type u} :
    (∀ I : ℂ → ℂ, ReturnsToTheMediator I → I = reconcile zUnifier) ∧
    (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C → C = gccCollapse) ∧
    (∀ (I : ℂ → ℂ) (R : GenF α → ℂ),
      (ReturnsToTheMediator I ∨ (IsReturnFace zUnifier I ∧ NoPrivilegedPoint I)) →
      (∀ q, R (gccF q) = gccCollapse (R q)) → (∀ q, R (granularF q) = transmit (R q)) →
      (∀ q, R (integrationF q) = I (R q)) →
      ∀ q, R (integrationF q) = R (gccF (granularF q))) ∧
    (∀ b : ℂ,
      (∀ I : ℂ → ℂ, ReturnsToTheMediator I →
        ∀ q : GenF α, coverQ b (integrationF q) = I (coverQ b q)) ∧
      (∀ C : ℂ → ℂ, IsReturnFace zUnifier C → NoPrivilegedPoint C →
        ∀ q : GenF α, coverQ b (integrationF q) = C (coverQ b q))) ∧
    (∀ (b : ℂ) (p : GenF α),
      (coverQ b (integrationF p)).re = 1 / 2 ∧ coverQ b (integrationF p) ∈ Weld zUnifier) ∧
    (∀ (b : ℂ) (q : GenF α), coverQ b (integrationF q) = coverQ b (gccF (granularF q))) :=
  ⟨fun _ h => the_mediator_is_unique h, the_return_face_is_unique_on_the_cover,
   fun _ _ hI hgcc hsec hint q =>
     the_radial_presentation_in_every_return_realization hI hgcc hsec hint q,
   the_realized_return_is_forced, every_generated_term_is_realized_on_the_weld,
   the_radial_presentation_on_the_cover⟩

/-! ## Axiom footprint -/

#print axioms reconcile_returns_to_the_mediator
#print axioms the_mediator_is_unique
#print axioms the_return_face_is_unique_on_the_cover
#print axioms coverOn_respects
#print axioms coverQ_integrationF
#print axioms the_realized_return_is_forced
#print axioms every_generated_term_is_realized_on_the_weld
#print axioms the_radial_presentation_on_the_cover
#print axioms the_radial_presentation_in_every_return_realization
#print axioms the_return_is_realized_on_the_cover

end RET.Convergence.TheReturnIsRealizedOnTheCover
