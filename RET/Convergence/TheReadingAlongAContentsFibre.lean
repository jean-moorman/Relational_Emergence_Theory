/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReadingAlongAContentsFibre — the fibre of a content at height `t` is the radial line through its
  mediator; the ends' exchange reverses it and fixes only the mediator; the collapse, the integration
  output and every exchange of a pair on it carry it to the mediator; the forced reading along it is
  carried to its conjugate by the reversal, is real at the mediator, and reads Nothing in exchange
  pairs; and the statement that it reads Nothing only at the mediator is `RiemannHypothesis`

## §1 — the fibre and its mediator

`fibrePoint t δ := ⟨½ + δ, t⟩`. The ends' exchange `zUnifier` sends `fibrePoint t δ` to
`fibrePoint t (−δ)` (`the_exchange_reverses_the_fibre`) and fixes it exactly at `δ = 0`
(`the_mediator_is_the_fibres_fixed_point`). The collapse carries every point of the fibre to
`fibrePoint t 0` (`the_collapse_carries_the_fibre_to_its_mediator`), and so does the integration output
(`the_integration_output_is_the_mediator`). For each `δ`, the point fixed by every exchange of the pair
`{fibrePoint t δ, fibrePoint t (−δ)}` with no privileged point is exactly `fibrePoint t 0`
(`the_mediator_is_the_pairs_unique_reconciliation`).

## §2 — the forced reading along the fibre

`fibreReading t δ := spectralPoleReading (fibrePoint t δ)`. The reversal carries it to its conjugate,
`fibreReading t (−δ) = conj (fibreReading t δ)` (`fibreReading_neg`); at the mediator it is real
(`the_reading_at_the_mediator_is_real`) and equals the whole read through the integration cascade at
every point of the fibre (`the_mediators_reading_is_the_whole_reading`); it reads Nothing at `δ` exactly
when it reads Nothing at `−δ` (`nothing_along_the_fibre_comes_in_exchange_pairs`).

## §3 — the statement, and its equivalence

`ReadsNothingOnlyAtTheMediator`: along every fibre, a node of the total lies at the mediator. It is
equivalent to every node of the total having depth `½` (`readsNothingOnlyAtTheMediator_iff`) and to
Mathlib's `RiemannHypothesis` (`readsNothingOnlyAtTheMediator_iff_riemannHypothesis`). This module
proves the equivalences; it does not prove the statement.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheNodesFormTheKleinOrbits
import RET.Convergence.TheNodesPositionIsTheImageOfTheLegs
import RET.Convergence.TheWholeIsReadThroughTheIntegrationCascade
import RET.Convergence.TheSinkReadingIsTheSourceReading
import Mathlib

namespace RET.Convergence.TheReadingAlongAContentsFibre

open Complex
open RET.Convergence.TheSpectralPoleReadingIsUnique
  (spectralPoleReading spectralPoleReading_one_sub a_reading_exists_iff)
open RET.Convergence.TheTotalsZeroIsTheClosure (totalNode)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GenerativeLinearityForcing (NoPrivilegedPoint)
open RET.Convergence.TheWholeIsReadThroughTheIntegrationCascade
  (integrationOutput integrationOutput_eq wholeReading)

/-! ## §1 — the fibre and its mediator -/

/-- The point of the fibre at height `t` with radial displacement `δ`. -/
noncomputable def fibrePoint (t δ : ℝ) : ℂ := ⟨1 / 2 + δ, t⟩

@[simp] theorem fibrePoint_re (t δ : ℝ) : (fibrePoint t δ).re = 1 / 2 + δ := rfl

@[simp] theorem fibrePoint_im (t δ : ℝ) : (fibrePoint t δ).im = t := rfl

/-- **F — every point is a point of the fibre at its own height.** -/
theorem eq_fibrePoint (s : ℂ) : s = fibrePoint s.im (s.re - 1 / 2) := by
  apply Complex.ext <;> simp

/-- **F — the ends' exchange reverses the fibre.** -/
theorem the_exchange_reverses_the_fibre (t δ : ℝ) :
    zUnifier (fibrePoint t δ) = fibrePoint t (-δ) := by
  apply Complex.ext
  · simp [zUnifier, fibrePoint]; ring
  · simp [zUnifier, fibrePoint]

/-- **F — the exchange fixes a point of the fibre exactly at the mediator.** -/
theorem the_mediator_is_the_fibres_fixed_point (t δ : ℝ) :
    zUnifier (fibrePoint t δ) = fibrePoint t δ ↔ δ = 0 := by
  rw [the_exchange_reverses_the_fibre]
  constructor
  · intro h
    have := congrArg Complex.re h
    simp only [fibrePoint_re] at this
    linarith
  · rintro rfl; rw [neg_zero]

/-- **F — the collapse carries every point of the fibre to its mediator.** -/
theorem the_collapse_carries_the_fibre_to_its_mediator (t δ : ℝ) :
    gccCollapse (fibrePoint t δ) = fibrePoint t 0 := by
  apply Complex.ext <;> simp [gccCollapse, fibrePoint]

/-- **F — and so does the integration output.** -/
theorem the_integration_output_is_the_mediator (t δ : ℝ) :
    integrationOutput (fibrePoint t δ) = fibrePoint t 0 := by
  rw [integrationOutput_eq]
  apply Complex.ext <;> simp [fibrePoint]

/-- **F — the mediator is the pair's unique reconciliation.** The point fixed by every exchange of the
pair `{fibrePoint t δ, fibrePoint t (−δ)}` with no privileged point is exactly `fibrePoint t 0`. -/
theorem the_mediator_is_the_pairs_unique_reconciliation (t δ : ℝ) (x : ℂ) :
    (∀ f : ℂ → ℂ, NoPrivilegedPoint f → f (fibrePoint t δ) = fibrePoint t (-δ) →
        f (fibrePoint t (-δ)) = fibrePoint t δ → f x = x) ↔ x = fibrePoint t 0 := by
  rw [RET.Convergence.TheSinkReadingIsTheSourceReading.the_mediator_is_unique]
  have h : (fibrePoint t δ + fibrePoint t (-δ)) / 2 = fibrePoint t 0 := by
    apply Complex.ext
    · simp [fibrePoint]; ring
    · simp [fibrePoint]
  rw [h]

/-! ## §2 — the forced reading along the fibre -/

/-- The forced reading along the fibre at height `t`. -/
noncomputable def fibreReading (t δ : ℝ) : ℂ := spectralPoleReading (fibrePoint t δ)

/-- **F — no reading exists at the sink pole, so the forced reading there is `0`.** -/
theorem spectralPoleReading_zero : spectralPoleReading 0 = 0 := by
  unfold spectralPoleReading
  rw [dif_neg]
  intro h
  exact ((a_reading_exists_iff _).mp h).1 (by simp)

/-- **F — likewise at the source pole.** -/
theorem spectralPoleReading_one : spectralPoleReading 1 = 0 := by
  unfold spectralPoleReading
  rw [dif_neg]
  intro h
  exact ((a_reading_exists_iff _).mp h).2 rfl

/-- **F — the exchange carries the forced reading to its conjugate, at every point.** -/
theorem spectralPoleReading_zUnifier (s : ℂ) :
    spectralPoleReading (zUnifier s) = (starRingEnd ℂ) (spectralPoleReading s) := by
  by_cases h0 : s = 0
  · subst h0
    simp [zUnifier, spectralPoleReading_zero, spectralPoleReading_one]
  by_cases h1 : s = 1
  · subst h1
    simp [zUnifier, spectralPoleReading_zero, spectralPoleReading_one]
  have hc0 : (starRingEnd ℂ) s ≠ 0 := by rwa [map_ne_zero]
  have hc1 : (starRingEnd ℂ) s ≠ 1 := by
    intro h; apply h1; have := congrArg (starRingEnd ℂ) h; simpa using this
  show spectralPoleReading (1 - (starRingEnd ℂ) s) = _
  rw [spectralPoleReading_one_sub hc0 hc1,
    RET.Convergence.TheNodesFormTheKleinOrbits.spectralPoleReading_conj h0 h1]

/-- **F — THE REVERSAL OF THE FIBRE CARRIES THE READING TO ITS CONJUGATE.** -/
theorem fibreReading_neg (t δ : ℝ) :
    fibreReading t (-δ) = (starRingEnd ℂ) (fibreReading t δ) := by
  unfold fibreReading
  rw [← the_exchange_reverses_the_fibre, spectralPoleReading_zUnifier]

/-- **F — at the mediator the reading is real.** -/
theorem the_reading_at_the_mediator_is_real (t : ℝ) : (fibreReading t 0).im = 0 := by
  have h := fibreReading_neg t 0
  rw [neg_zero] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **F — at every point of the fibre, the whole read through the integration cascade is the reading
at the mediator.** -/
theorem the_mediators_reading_is_the_whole_reading (t δ : ℝ) :
    wholeReading (fibrePoint t δ) = fibreReading t 0 := by
  unfold wholeReading fibreReading
  rw [the_integration_output_is_the_mediator]

/-- **F — along the fibre the reading reads Nothing in exchange pairs.** -/
theorem nothing_along_the_fibre_comes_in_exchange_pairs (t δ : ℝ) :
    fibreReading t δ = 0 ↔ fibreReading t (-δ) = 0 := by
  rw [fibreReading_neg, map_eq_zero]

/-! ## §3 — the statement, and its equivalence -/

/-- **The statement**: along every fibre, a node of the total lies at the mediator. -/
def ReadsNothingOnlyAtTheMediator : Prop :=
  ∀ t δ : ℝ, totalNode (fibrePoint t δ) → δ = 0

/-- **F — it is every node of the total having depth `½`.** -/
theorem readsNothingOnlyAtTheMediator_iff :
    ReadsNothingOnlyAtTheMediator ↔ ∀ s : ℂ, totalNode s → s.re = 1 / 2 := by
  constructor
  · intro h s hs
    rw [eq_fibrePoint s] at hs
    have := h _ _ hs
    linarith
  · intro h t δ hs
    have := h _ hs
    simp only [fibrePoint_re] at this
    linarith

/-- **F — and it is Mathlib's `RiemannHypothesis`.** -/
theorem readsNothingOnlyAtTheMediator_iff_riemannHypothesis :
    ReadsNothingOnlyAtTheMediator ↔ RiemannHypothesis := by
  rw [readsNothingOnlyAtTheMediator_iff,
    RET.Convergence.TheNodesPositionIsTheImageOfTheLegs.riemannHypothesis_iff_every_node_is_a_legs_image]
  simp only [RET.Convergence.TheNodesPositionIsTheImageOfTheLegs.isLegsImage_iff]

/-! ## §4 — capstone -/

/-- **F (capstone) — the reading along a content's fibre.**

(i) The ends' exchange reverses the fibre and fixes exactly its mediator; the collapse and the
integration output carry every point of the fibre to the mediator; the mediator is the unique point
fixed by every exchange of a pair on the fibre with no privileged point.
(ii) The reversal carries the forced reading to its conjugate; the reading is real at the mediator,
where it is the whole read through the integration cascade; it reads Nothing in exchange pairs.
(iii) The statement that along every fibre a node lies at the mediator is equivalent to every node
having depth `½`, and to `RiemannHypothesis`. -/
theorem the_reading_along_a_contents_fibre :
    (∀ t δ : ℝ, zUnifier (fibrePoint t δ) = fibrePoint t (-δ)) ∧
    (∀ t δ : ℝ, zUnifier (fibrePoint t δ) = fibrePoint t δ ↔ δ = 0) ∧
    (∀ t δ : ℝ, gccCollapse (fibrePoint t δ) = fibrePoint t 0 ∧
      integrationOutput (fibrePoint t δ) = fibrePoint t 0) ∧
    (∀ (t δ : ℝ) (x : ℂ),
      (∀ f : ℂ → ℂ, NoPrivilegedPoint f → f (fibrePoint t δ) = fibrePoint t (-δ) →
        f (fibrePoint t (-δ)) = fibrePoint t δ → f x = x) ↔ x = fibrePoint t 0) ∧
    (∀ t δ : ℝ, fibreReading t (-δ) = (starRingEnd ℂ) (fibreReading t δ)) ∧
    (∀ t : ℝ, (fibreReading t 0).im = 0) ∧
    (∀ t δ : ℝ, wholeReading (fibrePoint t δ) = fibreReading t 0) ∧
    (∀ t δ : ℝ, fibreReading t δ = 0 ↔ fibreReading t (-δ) = 0) ∧
    (ReadsNothingOnlyAtTheMediator ↔ ∀ s : ℂ, totalNode s → s.re = 1 / 2) ∧
    (ReadsNothingOnlyAtTheMediator ↔ RiemannHypothesis) :=
  ⟨the_exchange_reverses_the_fibre, the_mediator_is_the_fibres_fixed_point,
   fun t δ => ⟨the_collapse_carries_the_fibre_to_its_mediator t δ,
     the_integration_output_is_the_mediator t δ⟩,
   the_mediator_is_the_pairs_unique_reconciliation,
   fibreReading_neg, the_reading_at_the_mediator_is_real,
   the_mediators_reading_is_the_whole_reading,
   nothing_along_the_fibre_comes_in_exchange_pairs,
   readsNothingOnlyAtTheMediator_iff,
   readsNothingOnlyAtTheMediator_iff_riemannHypothesis⟩

/-! ## Axiom footprint -/

#print axioms the_exchange_reverses_the_fibre
#print axioms the_mediator_is_the_fibres_fixed_point
#print axioms the_mediator_is_the_pairs_unique_reconciliation
#print axioms spectralPoleReading_zUnifier
#print axioms fibreReading_neg
#print axioms the_reading_at_the_mediator_is_real
#print axioms the_mediators_reading_is_the_whole_reading
#print axioms nothing_along_the_fibre_comes_in_exchange_pairs
#print axioms readsNothingOnlyAtTheMediator_iff
#print axioms readsNothingOnlyAtTheMediator_iff_riemannHypothesis
#print axioms the_reading_along_a_contents_fibre

end RET.Convergence.TheReadingAlongAContentsFibre
