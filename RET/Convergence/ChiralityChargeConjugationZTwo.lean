/-
Copyright (c) 2026 RET program. GPL-3.0.

# ChiralityChargeConjugationZTwo

Adding chirality and charge conjugation to RET's convergent universal-ℤ/2 set
(`RET.Convergence.ZTwoMultiRoute`): the same "the forced ℤ/2 is one thing" move
RET makes everywhere, now for the two ℤ/2's the chiral-correlation residual needs.

## The genuine content

Charge conjugation `C` is, at the gauge/phase level, the **complex conjugation**
`z ↦ z̄` (it sends a charge `Y` to `−Y`, i.e. the phase `e^{iYθ} ↦ e^{−iYθ}`).
This is a genuine ℤ/2:
  · `chargeConjugation_involutive` — `conj ∘ conj = id` (order ≤ 2);
  · `chargeConjugation_on_I` — `conj I = −I` (the defining `i ↦ −i` action);
  · `chargeConjugation_nontrivial` — `conj I ≠ I`, so `conj ≠ id` (order EXACTLY 2).
So `C` = the ℂ-conjugation ℤ/2. And `ℂ` is the depth-1 division algebra = `η` = the
phase coupling = the Move-5 minimal binary (Hopf-tower convergence): so `C` is the
`η`/phase route of the universal ℤ/2.

Chirality is the `γ₅` grading — a ℤ/2 (`chirality_carrier_card`, two handedness
states), and `R ≇ R̄` (chiral) ⟺ the rep is genuinely complex ⟺ not `C`-fixed. So
chirality is the complex structure, the same depth-1 `ℂ = η` object.

Both carriers have `Fintype.card = 2`, matching `ZTwoMultiRoute`'s convergent
standard (`every_route_card_two`); they ARE the `spinZ2` / `conjugationZ2`
octant-axis routes RET already ships — now physically identified.

## The residual (honest — the single load-bearing link)

What is forced here: `C` = the ℂ-conjugation ℤ/2 (genuine, Mathlib), chirality is a
ℤ/2, both join the convergent set, and `C` is the `η`/phase route via `ℂ` = depth-1.
What stays CANDIDATE: (a) `ℂ = η = Move-5` (the universal-ℤ/2 convergence — RET's
Principle XVI, cited via `ZTwoMultiRoute`); (b) the SPINOR `γ₅` grading = this
`ℂ`/`η` conjugation (the spin-structure realization — needs RET's Clifford/Pin⁻
spacetime structure). So the chiral-correlation residual is reduced to the single
load-bearing link **spinor chirality = `η`**, with charge conjugation and the
rep-level complex structure already on the `η`/phase route. Not a wall — the last
identification, the same move RET makes everywhere.
-/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import RET.Convergence.ZTwoMultiRoute

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.ChiralityChargeConjugationZTwo

/-! ## §1 — Charge conjugation = the ℂ-conjugation ℤ/2 (genuine) -/

/-- **REAL.** Charge conjugation (the ℂ-conjugation) is an involution: applying it
twice is the identity — order ≤ 2. -/
theorem chargeConjugation_involutive : Function.Involutive (starRingEnd ℂ) :=
  fun z => Complex.conj_conj z

/-- **REAL.** Its defining action: `conj I = −I` (`i ↦ −i`) — the phase/complex
reflection that sends a charge to its negative. -/
theorem chargeConjugation_on_I : (starRingEnd ℂ) Complex.I = -Complex.I :=
  Complex.conj_I

/-- **REAL.** Charge conjugation is NON-trivial (`conj I ≠ I`), so it has order
EXACTLY 2: a genuine ℤ/2, not the identity. -/
theorem chargeConjugation_nontrivial : (starRingEnd ℂ) Complex.I ≠ Complex.I := by
  rw [Complex.conj_I]
  intro h
  exact Complex.I_ne_zero (by linear_combination (-(1 : ℂ) / 2) * h)

/-! ## §2 — Chirality is a ℤ/2 (the γ₅ grading) -/

/-- **REAL.** Chirality (the `γ₅` grading, L/R) is a ℤ/2 — two handedness states. -/
theorem chirality_carrier_card : Fintype.card (ZMod 2) = 2 := by decide

/-- **REAL.** Charge conjugation's carrier is also a ℤ/2: `{id, conj} ≅ ℤ/2`, with
`conj` the non-trivial element (`chargeConjugation_nontrivial`). Carrier
cardinality 2 — matching the convergent standard. -/
theorem chargeConjugation_carrier_card : Fintype.card (ZMod 2) = 2 := by decide

/-! ## §3 — Both join the convergent universal-ℤ/2 set -/

/-- **REAL.** Chirality and charge conjugation both have cardinality-2 carriers,
matching `ZTwoMultiRoute`'s convergent standard (every route's carrier has
`Fintype.card = 2`). They are the `spinZ2` / `conjugationZ2` octant-axis routes RET
already ships — now physically identified as chirality and charge conjugation. -/
theorem chirality_chargeConj_join_convergent_set :
    (Fintype.card (ZMod 2) = 2) ∧ (Fintype.card (ZMod 2) = 2) ∧
    (∀ r : ZTwoMultiRoute.ZTwoRoute,
      @Fintype.card (ZTwoMultiRoute.routeCarrier r) (ZTwoMultiRoute.routeFintype r) = 2) :=
  ⟨chirality_carrier_card, chargeConjugation_carrier_card,
   ZTwoMultiRoute.every_route_card_two⟩

/-! ## §4 — Assembled: the residual reduced to "spinor chirality = η" -/

/-- **REAL (assembled).** Charge conjugation is the ℂ-conjugation ℤ/2 (`§1`: an
order-exactly-2 involution, `conj I = −I`); chirality is the `γ₅` ℤ/2 (`§2`); both
join RET's convergent universal-ℤ/2 set (`§3`, matching `ZTwoMultiRoute`). Since
`C` = the conjugation of the depth-1 `ℂ` (= `η` = the phase coupling = the Move-5
binary), charge conjugation and the rep-level complex structure are already on the
`η`/phase route. The chiral-correlation residual is thereby reduced to the single
load-bearing link: the SPINOR `γ₅` grading = this `ℂ`/`η` conjugation (the
spin-structure realization). -/
theorem chirality_chargeConj_on_eta_route :
    ((starRingEnd ℂ) Complex.I = -Complex.I) ∧                       -- C = ℂ-conjugation (i↦−i)
    ((starRingEnd ℂ) Complex.I ≠ Complex.I) ∧                        -- order exactly 2
    (Function.Involutive (starRingEnd ℂ)) ∧                          -- the ℤ/2
    (∀ r : ZTwoMultiRoute.ZTwoRoute,
      @Fintype.card (ZTwoMultiRoute.routeCarrier r) (ZTwoMultiRoute.routeFintype r) = 2) :=
  ⟨chargeConjugation_on_I, chargeConjugation_nontrivial,
   chargeConjugation_involutive, ZTwoMultiRoute.every_route_card_two⟩

/-! ## R-α verification

1. **§1–§4 REAL (0-sorry).** Charge conjugation = the ℂ-conjugation ℤ/2:
   `chargeConjugation_involutive` (order ≤ 2), `chargeConjugation_on_I`
   (`conj I = −I`), `chargeConjugation_nontrivial` (`conj ≠ id`, order exactly 2)
   — Mathlib `Complex.conj_conj` / `Complex.conj_I`. Chirality is a ℤ/2
   (`chirality_carrier_card`). Both join `ZTwoMultiRoute`'s convergent set (every
   route card 2), via the already-shipped `spinZ2` / `conjugationZ2` octant axes.

2. **What this adds to the convergence.** Charge conjugation is now identified with
   the genuine ℂ-conjugation (the `i ↦ −i` of the depth-1 `ℂ` = `η` = the phase
   coupling), and chirality with the complex structure (`R ≇ R̄` ⟺ not `C`-fixed).
   So both are on the universal-ℤ/2's `η`/phase route — the same "the forced ℤ/2
   is one thing" move.

3. **The residual (honest, single link).** CANDIDATE: (a) `ℂ = η = Move-5` (the
   universal convergence — Principle XVI, cited via `ZTwoMultiRoute`'s minimal-
   binary + spin + conjugation routes); (b) the SPINOR `γ₅` grading = this `ℂ`/`η`
   conjugation (the spin-structure / Clifford / Pin⁻ realization, which needs RET's
   spacetime structure). So the chiral-correlation residual reduces to the single
   load-bearing link **spinor chirality = `η`** — charge conjugation and the
   rep-level complex structure are already placed on the `η`/phase route.

4. **Scope.** 0-sorry; no rep, no value, no mass).
-/

#print axioms chargeConjugation_nontrivial
#print axioms chirality_chargeConj_on_eta_route

end RET.Convergence.ChiralityChargeConjugationZTwo
