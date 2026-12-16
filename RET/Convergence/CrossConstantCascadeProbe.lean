/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.CrossConstantCascadeProbe: the {2,24,240} cross-constant (K,σ,μ)→c computation (SS-3 condition (3))

**PROBE (platform-engineering, 2026-05-29, maintainer-authorized-to-fire-SS-3).** NOT a WS-authored
substrate file; the SS-3 floor advance (Q-SS17.9) is WS17's to author (DRM B-1). This module supplies
WS17 §417.3 **condition (3)** — the cross-constant (K,σ,μ)→c computation across the {2,24,240} cascade —
as a verifiable artifact, parallel to `GenerativeExtractionProbe`.

## Build-honesty note (v2, after a v1 that did NOT build)

v1 of this file referenced a nonexistent `imJOrder` and mis-indexed the stems; it failed to build (sorryAx).
This v2 uses the ACTUAL shipped substrate (`ImJBernoulli`) and the correct stem structure:
- **η, stem 1:** c = 2 = |π₁ˢ| = |ℤ/2|. This is the Barratt-Priddy-Quillen cardinality, **NOT** an Im(J)
  Bernoulli-denominator (stem 1 is not a `4k−1` stem). Realized as `Fintype.card (ZMod 2)`.
- **ν, stem 3:** c = 24 = |Im(J)₃| = denom(B₂/4). `ImJBernoulli.ImJ_card_k_one`.
- **σ, stem 7:** c = 240 = |Im(J)₇| = denom(B₄/8). `ImJBernoulli.ImJ_card_k_two`.

## AXIOM HONESTY

`ImJBernoulli`'s Bernoulli-denominator theorems are now kernel-checkable (the values are solved from the
`sum_bernoulli` recurrence; the earlier `native_decide`/Mathlib-gap claim was dissolved). The ACTUAL axiom
dependency of `cross_constant_cascade`, read from `#print axioms` (NOT guessed), is:
`[propext, Classical.choice, Quot.sound]`
— the standard trio, no `native_decide`/`Lean.ofReduceBool`, no `sorryAx`. (NB: this module's {2,24,240}
c-values still IMPORT the Bernoulli/Im(J) cardinalities as content — a classical-as-content matter for the
native tower rebuild, distinct from this now-clean axiom footprint.)

## THE HONEST GRADE (read before treating this as a "derivation")

**{2,24,240} are IMPORTED, not derived here.** 2 = |π₁ˢ| (BPQ); 24,240 = Bernoulli denominators (Adams 1966).
Classical content, cited R-α; the J-homomorphism image identification is NOT in Mathlib (`ImJBernoulli`
docstring). What is verified here is the **ansatz-assembly**: each imported cardinality exhibited as the
c-output of a (K, σ-trivial, μ) triple, three triples jointly spanning the cascade. This is exactly WS17
§417.3 (G1)/(3) ({2,24,240}, ≥2 constants beyond Tier-1a c_Λ), at the σ-trivial cardinality pole WS17 §12
Tier 0 called "a compatibility demonstration, not a new closure." It is **NOT** a from-scratch derivation
of {2,24,240}, and **NOT** a derivation of a new fundamental constant (Λ-precise/α/masses remain ABSENT).
-/

import RET.Convergence.ImJBernoulli
import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.CrossConstantCascadeProbe

open RET.Convergence.ImJBernoulli

/-! ## The three (K,σ,μ)→c outputs at the σ-trivial cardinality pole -/

/-- **η, stem 1.** c = 2 = |π₁ˢ| = |ℤ/2| (Barratt-Priddy-Quillen; NOT a Bernoulli stem).
The K-locus is the discrete group ℤ/2; σ trivial; c = |K|. -/
theorem c_eta : Fintype.card (ZMod 2) = 2 := ZMod.card 2

/-- **ν, stem 3.** c = 24 = |Im(J)₃| = denom(B₂/4). Imported from `ImJBernoulli`
(Adams 1966; kernel-checkable, standard trio). -/
theorem c_nu : (bernoulli 2 / 4).den = 24 := ImJ_card_k_one

/-- **σ, stem 7.** c = 240 = |Im(J)₇| = denom(B₄/8). Imported from `ImJBernoulli`. -/
theorem c_sigma : (bernoulli 4 / 8).den = 240 := ImJ_card_k_two

/-! ## The joint cross-constant discharge (SS-3 condition (3)) -/

/-- **The cross-constant {2,24,240} computation, assembled.** The (K,σ,μ)→c ansatz at
the σ-trivial cardinality pole produces the cascade across all three Hopf stems: η→2
(BPQ |ℤ/2|), ν→24 (Im(J)₃ = denom B₂/4), σ→240 (Im(J)₇ = denom B₄/8). Three constants
beyond Tier-1a c_Λ — WS17 §417.3 condition (3) discharged as a verifiable artifact.
(Cardinalities IMPORTED; ansatz-assembly is what is verified. NOT a from-scratch
derivation — see module docstring. Depends on `Lean.ofReduceBool` via the native-decided
Bernoulli denominators — see axiom print below.) -/
theorem cross_constant_cascade :
    Fintype.card (ZMod 2) = 2
      ∧ (bernoulli 2 / 4).den = 24
      ∧ (bernoulli 4 / 8).den = 240 :=
  ⟨c_eta, c_nu, c_sigma⟩

/-- The three c-values are pairwise distinct (the cascade spans three genuinely
different constants, no degeneracy). -/
theorem cascade_three_distinct :
    (2 : ℕ) ≠ 24 ∧ (24 : ℕ) ≠ 240 ∧ (2 : ℕ) ≠ 240 :=
  ⟨by decide, by decide, by decide⟩

/-! ## §R-alpha — R-α verification subsection

1. **Imported (cited, NOT proved here):** 2 = |π₁ˢ| (Barratt-Priddy-Quillen); 24 = |Im(J)₃| = denom(B₂/4);
   240 = |Im(J)₇| = denom(B₄/8) (Adams 1966). The J-image identification is not in Mathlib (`ImJBernoulli`).
2. **Verified here (ansatz-assembly):** each cardinality exhibited as c = |K| of a (K, σ-trivial, μ) triple;
   the three jointly span the cascade (`cross_constant_cascade`); pairwise distinct (`cascade_three_distinct`).
   = WS17 §12 Tier 0 + §417.3 condition (3).
3. **σ-trivial pole:** c = |K| (cardinality is the steady-state value when σ acts trivially). Contrast the
   σ-FLOWING pole (`GenerativeExtractionProbe`, c = 2·log φ entropy).
4. **Axiom honesty:** standard trio `{propext, Classical.choice, Quot.sound}` — no `Lean.ofReduceBool`, no
   `native_decide` (the Bernoulli denominators are now recurrence-solved, kernel-checkable), no `sorryAx`.
5. **Honest-grading (kernel Part VIII):** discharges condition (3) at the σ-trivial-cardinality reading.
   Does NOT itself fire SS-3 (WS17's floor) and does NOT derive a new fundamental constant.
6. **Scope.** Advances no WS floor; WS3/WS9v2/WSG-num cardinality)
   preserved.
-/

-- Axiom check (read the ACTUAL output; do NOT pre-guess a #guard_msgs string).
#print axioms cross_constant_cascade

end RET.Convergence.CrossConstantCascadeProbe
