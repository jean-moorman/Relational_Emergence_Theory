/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.F0BroadbandNonIdempotent: the broadband generator F₀ is NON-idempotent (D-NEXT.a)

The decisive structural test for the maintainer's iteration-carrier hypothesis
(`drafts/2026-06-01_deep-dive-six-residuals/vein-D2-dnext-execution.md` §1b/§4,
D-NEXT.a): does the generative integration-cascade carrier — the broadband
(σ-non-trivial) face of the integration coupling I_S — genuinely **iterate**, in
contrast to the **idempotent** σ-trivial / gluing face that collapses to the
fixed cardinality `|K|`?

This module assembles `F₀` from the already-shipped broadband generator
(`EntropyFlowEigenvalue.entropyFlow` at the cat-map entropy `h = log φ`, 0-sorry)
and proves it is **non-idempotent** (`F₀ ∘ F₀ ≠ F₀`), discharged purely from the
shipped one-parameter group law `entropyFlow_add` (so
`entropyFlow h t ∘ entropyFlow h t = entropyFlow h (2t)`) plus the shipped
non-triviality (`entropyFlow_nonTrivial_iff` / `sigma_flowing`, `h ≠ 0`). In
sharp contrast, the σ-trivial / gluing face — modeled here as the cardinality
collapse to a fixed value (a constant projection) — **IS idempotent**.

This realizes, in Lean, the asymmetry vein-D2 §5 graded **FORCED at the
generator level**: the broadband face does NOT collapse to the identity, unlike
the σ-trivial cardinality face.

## What is REAL vs what is generator-level scope

- **REAL (proven):** `F0_nonidempotent` — `F₀ ∘ F₀ ≠ F₀` (functional inequality,
  via evaluation at the eigenvector `1` with the forced time `t₀ = π / h`);
  `F0_comp_eq_double` — `F₀ ∘ F₀ = entropyFlow h (2 t₀)` (the group law);
  `sigmaTrivialFace_idempotent` — the σ-trivial cardinality-collapse face IS
  idempotent (`g ∘ g = g`); `F0_nontrivial` — `F₀ ≠ id`.
- **GENERATOR-LEVEL SCOPE (honest):** this settles the *generator*
  (`entropyFlow`), NOT the full **cascade composite over depth**
  `I_S^{(k+1)} ∘ σ_T* ∘ I_S^{(k)}` across the distinct Cayley–Dickson host
  groups. That composite is OPEN — its level-(k≥1) `I_S` factors are the open
  residual **R-CASCADE-SIBLING.2** (the c₁, c₂ entropies). NO c₁/c₂ is computed
  here; NO e² is mentioned as derived.

## Honest scope (no floor advance, no force-fit)

ZERO physical constants ride on anything here; `2 log φ` (the seed, shipped in
`GenerativeExtractionProbe`) remains the only generated number and is NOT
advanced. The non-idempotence of the broadband **composite over depth** is
SPECIFIED-NOT-RUN (vein-D2 §4); only the **generator** is settled. No force-fit.

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.EntropyFlowEigenvalue

namespace RET.Convergence.F0BroadbandNonIdempotent

open RET.Convergence.EntropyFlowEigenvalue
open Complex

/-! ## F₀: the broadband generator at a forced nonzero time -/

/-- The cat-map entropy frequency `h = log φ > 0` (shipped 0-sorry,
`EntropyFlowEigenvalue.sigmaEntropy` = `GL2ZMobiusOrbits.entropy`). -/
noncomputable abbrev h0 : ℝ := sigmaEntropy

theorem h0_pos : 0 < h0 := sigmaEntropy_pos

theorem h0_ne_zero : h0 ≠ 0 := ne_of_gt h0_pos

/-- The forced time `t₀ = π / h`: the smallest time at which the broadband
generator's eigenvalue on the σ-generator's eigenspace is `e^{iπ} = −1`. Anchored
to the broadband generator's own frequency `h = log φ` (not a free knob). -/
noncomputable def t0 : ℝ := Real.pi / h0

/-- `t₀ · h = π` (the cancellation that makes the eigenvalue `e^{iπ} = −1`). -/
theorem t0_mul_h0 : t0 * h0 = Real.pi := div_mul_cancel₀ _ h0_ne_zero

/-- **F₀**, the broadband generative-cascade carrier: the σ-non-trivial
integration generator `entropyFlow` at frequency `h = log φ` and the forced time
`t₀ = π/h`. A genuine map `ℂ → ℂ` on the σ-generator's eigenspace. -/
noncomputable def F0 : ℂ → ℂ := entropyFlow h0 t0

/-- F₀ evaluated at the eigenvector `1` is `e^{iπ} · 1 = −1`. -/
theorem F0_one : F0 1 = -1 := by
  unfold F0 entropyFlow
  rw [mul_one, t0_mul_h0,
    show (I * ((Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) * I from mul_comm _ _,
    Complex.exp_pi_mul_I]

/-! ## The one-parameter group law: F₀ ∘ F₀ = entropyFlow h (2 t₀) -/

/-- **The group law applied to F₀:** `F₀ ∘ F₀ = entropyFlow h (2 t₀)`. The
generator composed with itself advances the flow-time to `2 t₀` (it does NOT
return F₀ — that is exactly non-idempotence). Discharged from the shipped
`entropyFlow_add`. -/
theorem F0_comp_eq_double : F0 ∘ F0 = entropyFlow h0 (2 * t0) := by
  funext z
  simp only [Function.comp_apply, F0]
  rw [two_mul, entropyFlow_add]

/-- `(F₀ ∘ F₀)(1) = e^{2iπ} · 1 = 1`. The double-time eigenvalue closes the loop
on the eigenvector, whereas a single application gave `−1`. -/
theorem F0_comp_one : (F0 ∘ F0) 1 = 1 := by
  rw [F0_comp_eq_double]
  unfold entropyFlow
  rw [mul_one, show (2 * t0 * h0 : ℝ) = 2 * Real.pi by rw [mul_assoc, t0_mul_h0]]
  rw [show (I * ((2 * Real.pi : ℝ) : ℂ)) = 2 * (Real.pi : ℝ) * I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-! ## THE REAL THEOREM: F₀ is non-idempotent -/

/-- **THE LOAD-BEARING THEOREM (D-NEXT.a).** The broadband generator `F₀` is
NON-idempotent: `F₀ ∘ F₀ ≠ F₀`. Witnessed at the eigenvector `1`, where
`(F₀ ∘ F₀)(1) = 1` but `F₀(1) = −1`. The generative integration-cascade carrier
GENUINELY ITERATES — it does not collapse to a single application — in sharp
contrast to the idempotent σ-trivial / gluing face below. Forced entirely by the
shipped `entropyFlow_add` (group law) + `sigma_flowing` (`h = log φ ≠ 0`). -/
theorem F0_nonidempotent : F0 ∘ F0 ≠ F0 := by
  intro hcontra
  have h1 : (F0 ∘ F0) 1 = F0 1 := by rw [hcontra]
  rw [F0_comp_one, F0_one] at h1
  -- 1 = −1 in ℂ is false
  have : (2 : ℂ) = 0 := by linear_combination h1
  norm_num at this

/-- F₀ is itself non-trivial (`F₀ ≠ id`): `F₀(1) = −1 ≠ 1 = id 1`. The broadband
generator does not start out idempotent-to-identity either. -/
theorem F0_nontrivial : F0 ≠ id := by
  intro hcontra
  have hone : F0 1 = (1 : ℂ) := by rw [hcontra]; rfl
  rw [F0_one] at hone
  norm_num at hone

/-! ## THE CONTRAST: the σ-trivial / gluing face IS idempotent

The σ-trivial limit of I_T reduces to the cardinality `|K|` on the dualizable /
band-limited side (`IntegrationCoupling.sigma_trivial_limit_tractable`). The
structural signature of that collapse-to-a-fixed-cardinality is a **constant
projection**: it sends everything to one fixed value and is therefore idempotent
(applying it twice changes nothing). This is the idempotent gluing face the
broadband generator F₀ is being contrasted against. -/

/-- The σ-trivial / gluing face, modeled as the cardinality collapse: a constant
map onto a fixed value `k` (the `|K|` to which the σ-trivial limit reduces). The
structural shape of "closed at one application". -/
def sigmaTrivialFace (k : ℂ) : ℂ → ℂ := fun _ => k

/-- **The σ-trivial / gluing face IS idempotent:** `g ∘ g = g`. Collapsing to the
fixed cardinality `|K|` is closed at one application — applying it twice lands on
the same fixed value. This is the exact contrast to F₀'s non-idempotence: the
gluing face does NOT iterate, the generative face does. -/
theorem sigmaTrivialFace_idempotent (k : ℂ) :
    sigmaTrivialFace k ∘ sigmaTrivialFace k = sigmaTrivialFace k := by
  funext z; rfl

/-- **The decisive asymmetry, packaged (generator level).** The σ-trivial gluing
face is idempotent (`g ∘ g = g`) while the broadband generative generator F₀ is
NOT (`F₀ ∘ F₀ ≠ F₀`). This is the maintainer's iteration-carrier hypothesis
surviving its first decisive test AT THE GENERATOR LEVEL (vein-D2 §5: FORCED).
The full cascade-composite over depth remains OPEN (R-CASCADE-SIBLING.2). -/
theorem broadband_iterates_gluing_does_not (k : ℂ) :
    (sigmaTrivialFace k ∘ sigmaTrivialFace k = sigmaTrivialFace k)
      ∧ (F0 ∘ F0 ≠ F0) :=
  ⟨sigmaTrivialFace_idempotent k, F0_nonidempotent⟩

/-! ## §R-alpha — R-α verification subsection

1. **The REAL content** (`F0_nonidempotent`, `F0_comp_eq_double`, `F0_one`,
   `F0_comp_one`, `F0_nontrivial`, `sigmaTrivialFace_idempotent`,
   `broadband_iterates_gluing_does_not`): genuine proven theorems. `F₀` is the
   shipped broadband generator `entropyFlow sigmaEntropy t₀`;
   `F0_comp_eq_double` is the shipped one-parameter group law `entropyFlow_add`;
   non-idempotence is witnessed concretely at the eigenvector `1`
   (`(F₀∘F₀)(1) = 1 ≠ −1 = F₀(1)`, from `e^{2iπ} = 1 ≠ −1 = e^{iπ}`). NOT a
   `Unit` attestation.

2. **Generator-level scope, honestly bounded**: this settles the GENERATOR
   `entropyFlow`, NOT the cascade composite over depth
   `I_S^{(k+1)} ∘ σ_T* ∘ I_S^{(k)}` across distinct Cayley–Dickson host groups.
   The level-(k≥1) `I_S` factors are the OPEN residual R-CASCADE-SIBLING.2
   (c₁, c₂). The composite is vein-D2 §4 SPECIFIED-NOT-RUN. No c₁/c₂ computed;
   no e² mentioned as derived. No force-fit.

3. **The idempotent contrast**: `sigmaTrivialFace` models the σ-trivial limit's
   collapse to the fixed cardinality `|K|`
   (`IntegrationCoupling.sigma_trivial_limit_tractable`,
   `sigma_trivial_limit ↦ |K|`) as a constant projection; its idempotence is
   `rfl`. The structural reading (σ-trivial ↔ cardinality collapse ↔ idempotent
   projection) is the shipped substrate's own
   (`IntegrationCoupling` §"σ-trivial limit reduces to cardinality |K|").

4. **Convergence-not-dependence (Principle XVI/XXIII)**: no operator algebra;
   the eigenvalue relation `σ_t(z) = e^{ith}·z` carries the entire content
   (`EntropyFlowEigenvalue`); the K₇×HC⁷ Chern–Connes apparatus is cited not
   imported.

5. **0-sorry / 0-axiom**: the real theorems discharge via `entropyFlow_add`,
   `Complex.exp_pi_mul_I`, `Complex.exp_two_pi_mul_I`, `div_mul_cancel₀`,
   `funext` / `rfl` / `linear_combination` / `norm_num`; no `sorry`, no new
   axioms.
-/

end RET.Convergence.F0BroadbandNonIdempotent
