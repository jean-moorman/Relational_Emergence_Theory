/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheLoopsHeatTraceIsTheCompletedZeta — the deck sum of the return loop's forced winding reading, its
  exchange law under the ruler's ends exchange, and the deck sum with its two ends' terms removed

## §1 — the deck sum

The return loop's winding points are the deck, `deckHom n = n · pitch · i` (`BridgeCompositionIsProduct`),
faithfully indexed by the winding number (`deckHom_injective`), and every deck point is the winding of
a cascade term, `winding g = deckHom (degree g)` (`TheDeckIsTheDegreeSpectrum`). The reading of the
winding `n` at radial scale `x` is `exp (−π n² x)`; that reading is forced, with no continuity and no
register hypothesis, by `TheCircleForcesTheWindingReading.the_winding_reading_is_forced`. The variable
`x` is the radial register's scale acting on the cover. Summing the reading over the deck:

  > `heatTrace x := ∑' d : deck, exp (−π · (windingNumber d)² · x)`

(the definition's name is kept for its importers; `TheCircleForcesTheWindingReading.the_deck_sum_is_the_heat_trace`
identifies it with the deck sum of every winding reading).

`windingNumber_of_winding`: the deck point of a cascade term `g` has winding number `degree g`.
`heatTrace_eq_int_sum`: the sum over the deck is the sum over the degree spectrum `ℤ`.
`heatTrace_eq_evenKernel`: for `x > 0` it is Mathlib's `evenKernel 0 x`.

## §2 — the exchange law

`the_exchange_law`: `heatTrace (1/x) = x^{½} · heatTrace x` for `x > 0`. The proof is
`Real.tsum_exp_neg_mul_int_sq`: the sum over the deck (the discrete pole) equals the sum over the dual
deck (the spectral pole). The exchange that carries one to the other reads the cover through the phase
circle's own character, and on a winding's readings it inverts the rate
(`TheCircleForcesTheWindingReading.the_exchange_reads_by_the_circles_character`,
`the_exchange_inverts_the_rate`). On the scale, `x ↦ 1/x` exchanges the source end `x → 0` with the sink
end `x → ∞`, and the weight `x^{½}` is the geometric mean of the two ends' readings.

## §3 — the two ends' terms, removed

At each end one term of the deck sum does not decay: `1` as `x → ∞`, and by the exchange law its image
`x^{−½}` as `x → 0`. `endsRemoved` removes the one at each end; it is Mathlib's `f_modif` for the
Riemann zeta (`endsRemoved_eq_f_modif`). The spectral pole's reading of the deck sum — and its equality
with `completedRiemannZeta` — is `TheSpectralPoleReadingIsUnique`, where the reading is characterized
rather than written down.

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheRealizationIsTheSpiral
import Mathlib

namespace RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta

open Complex Real HurwitzZeta
open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase (degree)
open RET.Convergence.TheDeckIsTheDegreeSpectrum (winding)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (deckHom deckHom_injective)

/-! ## §1 — the deck sum -/

/-- The **deck**: the return loop's winding points on the closure coordinate. -/
abbrev Deck : Type := Set.range deckHom

/-- The deck is faithfully indexed by the winding number. -/
noncomputable def deckEquiv : ℤ ≃ Deck := Equiv.ofInjective deckHom deckHom_injective

/-- The **winding number** of a deck point. -/
noncomputable def windingNumber (d : Deck) : ℤ := deckEquiv.symm d

/-- **F — the deck point of a cascade term has winding number `degree g`.** -/
theorem windingNumber_of_winding {α : Type} (g : GenC α) :
    windingNumber ⟨winding g, degree g, rfl⟩ = degree g := by
  unfold windingNumber
  exact deckEquiv.symm_apply_apply (degree g)

/-- The **deck sum of the return loop**: the forced reading `exp (−π n² x)` of each winding at radial
scale `x`, summed over the deck. -/
noncomputable def heatTrace (x : ℝ) : ℝ :=
  ∑' d : Deck, Real.exp (-π * ((windingNumber d : ℤ) : ℝ) ^ 2 * x)

/-- **F — the sum over the deck is the sum over the degree spectrum.** -/
theorem heatTrace_eq_int_sum (x : ℝ) :
    heatTrace x = ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2 * x) := by
  unfold heatTrace windingNumber
  exact Equiv.tsum_eq deckEquiv.symm (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * x))

/-- **F — the deck sum is Mathlib's `evenKernel 0`.** -/
theorem heatTrace_eq_evenKernel {x : ℝ} (hx : 0 < x) : heatTrace x = evenKernel 0 x := by
  rw [heatTrace_eq_int_sum]
  have h := (hasSum_int_evenKernel 0 hx).tsum_eq
  simp only [add_zero, QuotientAddGroup.mk_zero] at h
  exact h

/-! ## §2 — the exchange law, from the discrete↔spectral duality -/

/-- **F — THE EXCHANGE LAW.** `heatTrace (1/x) = x^{½} · heatTrace x`: the sum over the deck equals the
sum over the dual deck (Poisson summation), with the scale inverted and weighted by the geometric mean. -/
theorem the_exchange_law {x : ℝ} (hx : 0 < x) :
    heatTrace (1 / x) = x ^ (1 / 2 : ℝ) * heatTrace x := by
  rw [heatTrace_eq_int_sum, heatTrace_eq_int_sum]
  have hp := Real.tsum_exp_neg_mul_int_sq (one_div_pos.mpr hx)
  have e1 : (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * (1 / x)))
      = fun n : ℤ => Real.exp (-π * (1 / x) * (n : ℝ) ^ 2) := by
    funext n; ring_nf
  have e2 : (fun n : ℤ => Real.exp (-π / (1 / x) * (n : ℝ) ^ 2))
      = fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * x) := by
    funext n; congr 1; field_simp
  rw [e1, hp, e2, Real.div_rpow zero_le_one hx.le, Real.one_rpow, one_div_one_div]

/-- **F — Mathlib's kernel satisfies the same law** (its `evenKernel_functional_equation` at `0`),
so the two constructions agree on the exchange as well. -/
theorem the_exchange_law_agrees {x : ℝ} (hx : 0 < x) :
    heatTrace (1 / x) = evenKernel 0 (1 / x) ∧ heatTrace x = evenKernel 0 x :=
  ⟨heatTrace_eq_evenKernel (one_div_pos.mpr hx), heatTrace_eq_evenKernel hx⟩

/-! ## §3 — the two ends' terms, removed -/

/-- The deck sum with the bedrock winding's term removed at each end of the scale: `1` at the sink
end (`x > 1`), and its exchange image `x^{−½}` at the source end (`0 < x < 1`). -/
noncomputable def endsRemoved (x : ℝ) : ℂ :=
  (Set.Ioi 1).indicator (fun x : ℝ => ((heatTrace x : ℝ) : ℂ) - 1) x +
    (Set.Ioo 0 1).indicator (fun x : ℝ => ((heatTrace x : ℝ) : ℂ) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x

/-- **F — `endsRemoved` is Mathlib's modified kernel for the Riemann zeta.** -/
theorem endsRemoved_eq_f_modif : (hurwitzEvenFEPair 0).f_modif = endsRemoved := by
  funext x
  unfold WeakFEPair.f_modif endsRemoved
  simp only [Pi.add_apply]
  congr 1
  · by_cases h : x ∈ Set.Ioi 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      have hx : (0 : ℝ) < x := lt_trans one_pos h
      simp [hurwitzEvenFEPair, heatTrace_eq_evenKernel hx]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  · by_cases h : x ∈ Set.Ioo 0 1
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp [hurwitzEvenFEPair, heatTrace_eq_evenKernel h.1]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-! ## §4 — capstone -/

/-- **F (capstone) — THE LOOP'S DECK SUM.**

(i) The deck sum is the sum over the degree spectrum, and a cascade term's deck point has winding
number its degree.
(ii) It is Mathlib's `evenKernel 0` on `x > 0`.
(iii) It satisfies the exchange law `heatTrace (1/x) = x^{½} · heatTrace x`: the sum over the deck equals
the sum over the dual deck.
(iv) With its two ends' terms removed it is Mathlib's `f_modif` for the Riemann zeta. -/
theorem the_loops_heat_trace_is_the_completed_zeta :
    (∀ x : ℝ, heatTrace x = ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2 * x)) ∧
    (∀ {α : Type} (g : GenC α), windingNumber ⟨winding g, degree g, rfl⟩ = degree g) ∧
    (∀ x : ℝ, 0 < x → heatTrace x = evenKernel 0 x) ∧
    (∀ x : ℝ, 0 < x → heatTrace (1 / x) = x ^ (1 / 2 : ℝ) * heatTrace x) ∧
    (hurwitzEvenFEPair 0).f_modif = endsRemoved :=
  ⟨heatTrace_eq_int_sum, fun g => windingNumber_of_winding g,
   fun _ hx => heatTrace_eq_evenKernel hx, fun _ hx => the_exchange_law hx,
   endsRemoved_eq_f_modif⟩

/-! ## Axiom footprint -/

#print axioms windingNumber_of_winding
#print axioms heatTrace_eq_int_sum
#print axioms heatTrace_eq_evenKernel
#print axioms the_exchange_law
#print axioms the_exchange_law_agrees
#print axioms endsRemoved_eq_f_modif
#print axioms the_loops_heat_trace_is_the_completed_zeta

end RET.Convergence.TheLoopsHeatTraceIsTheCompletedZeta
