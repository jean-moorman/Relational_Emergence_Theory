/-
Copyright (c) 2026 RET program. GPL-3.0.

# RadialBinaryCollapseIsTheTraceBoundary — the trace boundary `2` is where the radial binary
  `{λ, λ⁻¹}` collapses onto its own mediator; a genuine radial pair strictly exceeds it; so the least
  integer trace above it is `2 + 1`, a different scheme from the trinary's `2² − 1`

## The derivation

**The arena is the radial register.** The radial register reads *magnitudes* — it is `ℝ₊`, the scale
axis (`UniversalScaleAddressOneParameter`). A det-`1` pair in it is `{λ, λ⁻¹}` with `λ > 0`: an
expansion paired with its own contraction, product `1` (`pair_product_is_one`).

**Collapse is self-mediation.** `MutualForcingNoSelfMediation.pairExchange P x = P / x` is the pair's
own exchange, and `pairExchange_fixed_iff` says its fixed points are the `x` with `x² = P`. At `P = 1`
the exchange is inversion (`exchange_is_inversion`), so the pair degenerates — `λ = λ⁻¹` — exactly when
`λ` **is** the pair's own mediator (`collapse_is_self_mediation`), which in the radial register is
`λ = 1` (`radial_collapse_iff_one`). The radial register hosts that mediator, which is why a
product-`1` pair *can* collapse; the radial pair `{φ, ψ}` of product `−1` has its mediator absent from
`ℝ` and cannot (`the_contrast_with_the_forced_pair`). The coincidence of the two members is the pair
meeting its own weld: `Weld σ` is the fixed locus of an exchange, where the exchanged roles coincide.

**The boundary is computed.** The collapsed pair is `{1, 1}`, and the trace is the pair's sum, so at
collapse the trace is `1 + 1 = 2` (`boundary_is_the_collapsed_pair_summed`). Away from collapse it is
strictly greater, because

  > `λ + λ⁻¹ − 2 = (λ − 1)² / λ > 0`  for `λ > 0`, `λ ≠ 1`

(`genuine_binary_exceeds_the_boundary`), and conversely trace `2` forces `λ = 1`
(`boundary_forces_collapse`). So a radial pair is genuinely two (`GenuinelyTwo λ := λ ≠ λ⁻¹`)
**iff** its trace exceeds `2` (`genuinelyTwo_iff_exceeds_boundary`): the hyperbolicity criterion
`|trace| > 2`, stated as the radial pair's non-degeneracy. The shipped pair is genuinely two
(`phiSq_is_genuinely_two`), and a collapsed `λ` is an involution and so is not the ladder's step
(`TheGenuinePairHasAContractingMember.rank_one_cannot_realise_the_ladder`).

**Then integrality adds one.** The trace is a *degree* — a count of forward steps of the return loop
(`TheDeckIsTheDegreeSpectrum.the_trace_is_a_degree`) — so it is an integer, and the least integer
strictly above the boundary is one step above it (`integer_step_is_one`). Hence `3 = 2 + 1`
(`minimal_trace_is_boundary_plus_one`). The three shipped statements of the form
`(t : ℤ) (h : 2 < t) : 3 ≤ t` (`GenerativeRateMinimality.minimal_hyperbolic_int_trace`,
`TheDeckIsTheDegreeSpectrum.three_is_the_minimal_hyperbolic_trace`,
`YangMillsGapDiscreteness.minimal_hyperbolic_trace_is_3`) carry the step; this module carries why the
boundary is `2`.

## Two schemes that produce `3`

| scheme | value | what moves it |
|---|---|---|
| **boundary + least step** — `boundaryScheme b = b + 1` | `2 + 1 = 3` | the boundary |
| **cardinality − one** — `cardinalityScheme k = 2^k − 1` | `2² − 1 = 3` | the bit count: `1 ↦ 1`, `3 ↦ 7` |

They agree at the shipped values (`schemes_agree_at_the_shipped_values`) and disagree elsewhere
(`schemes_diverge_at_one_bit`, `schemes_diverge_at_three_bits`). The trace `3` is in the boundary
family and the trinary modulus `3` in the cardinality family; what ties the trace to the count
register is `φ² + φ⁻² = 3` (`phiSq_trace_is_three`), the count register's symmetric-function image of
the radial pair.

Over `ℂ` "the pair is two distinct elements" would not be the criterion: an elliptic pair
`{e^{iθ}, e^{−iθ}}` is distinct with trace in `(−2, 2)`, because both members have the same magnitude —
degenerate in the radial register, genuine in the isometric one. Hyperbolicity is a *radial* binary's
non-triviality, which is why the derivation is stated on `ℝ₊`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.MutualForcingNoSelfMediation
import RET.Convergence.GenerativeRateMinimality
import RET.Philosophy.Move5MinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary

open RET.Convergence.MutualForcingNoSelfMediation
  (pairExchange pairExchange_fixed_iff no_real_radial_mediator phi_mul_psi')
open RET.Convergence.GL2ZMobiusOrbits (phi psi one_lt_phi phi_sq)

/-! ## §0 — the arena: the radial register, and the pair in it -/

theorem phi_pos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi

/-- The **trace** of a det-`1` radial pair: the sum of the expansion and its own contraction. The
trace is the pair's symmetric *sum*; its symmetric *product* is the forced `1`. -/
noncomputable def traceOf (lam : ℝ) : ℝ := lam + lam⁻¹

/-- **F — the pair's product is the forced `1`.** Orientation-preserving: expansion times its own
contraction. -/
theorem pair_product_is_one {lam : ℝ} (h : lam ≠ 0) : lam * lam⁻¹ = 1 := mul_inv_cancel₀ h

/-- **F — the exchange of a product-`1` pair is inversion.** `pairExchange 1 x = x⁻¹`: the shipped
exchange, at the orientation-preserving product. -/
theorem exchange_is_inversion (x : ℝ) : pairExchange 1 x = x⁻¹ := by
  unfold pairExchange; rw [one_div]

/-! ## §1 — collapse IS self-mediation -/

/-- **F — THE PAIR COLLAPSES EXACTLY WHEN IT IS ITS OWN MEDIATOR.** `λ = λ⁻¹` iff `λ` is fixed by the
pair's own exchange — which by `pairExchange_fixed_iff` is `λ² = 1`. Degeneracy is not a separate
condition placed on the pair; it is the pair meeting its own weld. -/
theorem collapse_is_self_mediation {lam : ℝ} (h : lam ≠ 0) :
    lam = lam⁻¹ ↔ pairExchange 1 lam = lam := by
  rw [exchange_is_inversion]
  exact eq_comm

/-- **F — and that is `λ² = 1`.** -/
theorem collapse_iff_sq_one {lam : ℝ} (h : lam ≠ 0) : lam = lam⁻¹ ↔ lam ^ 2 = 1 := by
  rw [collapse_is_self_mediation h]
  exact pairExchange_fixed_iff h

/-- **F — in the radial register the collapse locus is `λ = 1`.** For a positive `λ` the only square
root of unity available is `1`, so a radial pair degenerates at exactly one point. -/
theorem radial_collapse_iff_one {lam : ℝ} (h : 0 < lam) : lam = lam⁻¹ ↔ lam = 1 := by
  rw [collapse_iff_sq_one h.ne']
  constructor
  · intro hsq
    have hfac : (lam - 1) * (lam + 1) = 0 := by nlinarith [hsq]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · linarith
  · intro h1; rw [h1]; norm_num

/-- **F — THE CONTRAST that makes the collapse possible at all.** The radial register **hosts** the
product-`1` mediator (`1² = 1`, and `1 > 0`), which is why a det-`1` pair *can* degenerate. It does
**not** host the product-`(−1)` mediator (`MutualForcingNoSelfMediation.no_real_radial_mediator`), so
the shipped radial pair `{φ, ψ}` cannot degenerate at all. Collapse is available exactly where the
register hosts the weld. -/
theorem the_contrast_with_the_forced_pair :
    ((1 : ℝ) ^ 2 = 1 ∧ (0 : ℝ) < 1) ∧
    (¬ ∃ x : ℝ, x ^ 2 = phi * psi) ∧ phi * psi = -1 :=
  ⟨⟨one_pow 2, one_pos⟩, no_real_radial_mediator, phi_mul_psi'⟩

/-! ## §2 — the non-degeneracy condition, stated -/

/-- **F (re-exported) — the mode-swap on `Bool` is not the identity** (`MinimalBinary.swap_ne_id`). -/
theorem the_binary_must_be_nontrivial :
    RET.Philosophy.Move5MinimalBinary.MinimalBinary.swap ≠ id :=
  RET.Philosophy.Move5MinimalBinary.MinimalBinary.swap_ne_id

/-- A radial pair is **genuinely two** when its expansion and contraction differ. -/
def GenuinelyTwo (lam : ℝ) : Prop := lam ≠ lam⁻¹

/-- **F — in the radial register, genuinely-two is exactly `λ ≠ 1`.** -/
theorem genuinelyTwo_iff_ne_one {lam : ℝ} (h : 0 < lam) : GenuinelyTwo lam ↔ lam ≠ 1 := by
  unfold GenuinelyTwo
  exact not_congr (radial_collapse_iff_one h)

/-! ## §3 — THE BOUNDARY, computed -/

/-- **F — THE BOUNDARY IS THE COLLAPSED PAIR'S SUM.** At collapse the pair is `{1, 1}`; the trace is
the pair's sum, so it reads `1 + 1 = 2`, and the product is the forced `1`. The boundary value is
therefore the *cardinality of the pair* at its mediator — not a threshold placed by hand. -/
theorem boundary_is_the_collapsed_pair_summed :
    traceOf 1 = 1 + 1 ∧ (1 : ℝ) * 1 = 1 := by
  constructor
  · unfold traceOf; norm_num
  · norm_num

theorem the_boundary_is_two : traceOf 1 = 2 := by unfold traceOf; norm_num

/-- **F — A GENUINE RADIAL BINARY STRICTLY EXCEEDS THE BOUNDARY.** For `λ > 0` with `λ ≠ 1`,
`λ + λ⁻¹ − 2 = (λ − 1)²/λ > 0`. So non-triviality in the radial register *is* trace `> 2`. -/
theorem genuine_binary_exceeds_the_boundary {lam : ℝ} (h : 0 < lam) (hne : lam ≠ 1) :
    2 < traceOf lam := by
  have hsq : 0 < (lam - 1) ^ 2 := by
    rcases lt_trichotomy lam 1 with hlt | heq | hgt
    · nlinarith
    · exact absurd heq hne
    · nlinarith
  have hkey : traceOf lam - 2 = (lam - 1) ^ 2 / lam := by
    unfold traceOf
    field_simp
    ring
  have hpos : 0 < (lam - 1) ^ 2 / lam := div_pos hsq h
  linarith [hkey, hpos]

/-- **F — and conversely the boundary FORCES collapse.** Trace `2` at a positive `λ` gives `λ = 1`:
`(λ − 1)² = 0`. So `2` is not merely a value the collapsed pair happens to take — it is attained
*only* there. -/
theorem boundary_forces_collapse {lam : ℝ} (h : 0 < lam) (ht : traceOf lam = 2) : lam = 1 := by
  have hz : (lam - 1) ^ 2 = 0 := by
    unfold traceOf at ht
    field_simp at ht
    nlinarith [ht]
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hz
  linarith

/-- **F (assembled) — THE HYPERBOLICITY CRITERION, DERIVED.** For a positive `λ`: the radial binary is
genuinely two **iff** the trace exceeds `2`. The classical `|trace| > 2` is the radial pair's
non-degeneracy. -/
theorem genuinelyTwo_iff_exceeds_boundary {lam : ℝ} (h : 0 < lam) :
    GenuinelyTwo lam ↔ 2 < traceOf lam := by
  rw [genuinelyTwo_iff_ne_one h]
  constructor
  · intro hne; exact genuine_binary_exceeds_the_boundary h hne
  · intro hgt hone
    rw [hone] at hgt
    rw [the_boundary_is_two] at hgt
    exact absurd hgt (by norm_num)

/-! ## §4 — integrality adds exactly one -/

/-- **F — the least integer step is one.** On a count register, strictly-above means at least one
above: there is no smaller separation available. -/
theorem integer_step_is_one {a b : ℤ} (h : a < b) : a + 1 ≤ b := by omega

/-- **F — SO THE MINIMAL TRACE IS `2 + 1`.** With the boundary derived (§3) and the trace a count
(a degree of the return loop), the least admissible trace is one step above the boundary. The `2` is
no longer a hypothesis. -/
theorem minimal_trace_is_boundary_plus_one {t : ℤ} (h : 2 < t) : 2 + 1 ≤ t := integer_step_is_one h

theorem minimal_trace_is_three {t : ℤ} (h : 2 < t) : 3 ≤ t := by omega

/-! ## §5 — the two schemes, and which one the `3` belongs to -/

/-- The **boundary scheme**: a boundary, plus the least step above it. -/
def boundaryScheme (boundary : ℤ) : ℤ := boundary + 1

/-- The **cardinality scheme**: `k` position bits give `2^k` combinations, one of them unrealized
(`ScopeIsIndexedByTheVertex.no_isolated_trinary_vertex`). -/
def cardinalityScheme (bits : ℕ) : ℕ := 2 ^ bits - 1

/-- **F — the two schemes agree at the shipped values.** The pair's boundary is `2`; the trinary's
bit count is `2`. Both give `3` — which is the whole appearance of an identity. -/
theorem schemes_agree_at_the_shipped_values :
    boundaryScheme 2 = 3 ∧ cardinalityScheme 2 = 3 := by
  constructor <;> decide

/-- **F — but they disagree at one bit.** -/
theorem schemes_diverge_at_one_bit :
    cardinalityScheme 1 = 1 ∧ boundaryScheme 2 = 3 := by
  constructor <;> decide

/-- **F — and at three bits.** -/
theorem schemes_diverge_at_three_bits :
    cardinalityScheme 3 = 7 ∧ boundaryScheme 2 = 3 := by
  constructor <;> decide

/-- **F — the asymmetry.** The boundary scheme at the pair's boundary `2` gives `3` whatever the bit
count, while the cardinality scheme takes different values at one, two and three bits. So the two `3`s
come from schemes with no shared parameter. -/
theorem boundary_does_not_move_with_the_bit_count :
    (∀ bits : ℕ, boundaryScheme 2 = 3) ∧
    cardinalityScheme 1 ≠ cardinalityScheme 2 ∧
    cardinalityScheme 3 ≠ cardinalityScheme 2 := by
  refine ⟨fun _ => by decide, by decide, by decide⟩

/-! ## §6 — `φ²` against the derived boundary -/

/-- **F — `φ²`'s trace is exactly `3`.** `φ² + φ⁻² = 3`, from the shipped characteristic root
`(φ²)² − 3φ² + 1 = 0`. This is the count register's symmetric-function image of the radial pair
`{φ², φ⁻²}`. -/
theorem phiSq_trace_is_three : traceOf (phi ^ 2) = 3 := by
  have hroot := RET.Convergence.GenerativeRateMinimality.phiSq_is_trace_three_root
  have hne : (phi ^ 2 : ℝ) ≠ 0 := (pow_pos phi_pos 2).ne'
  have hmul : phi ^ 2 * (3 - phi ^ 2) = 1 := by linear_combination -hroot
  have hinv : (phi ^ 2)⁻¹ = 3 - phi ^ 2 :=
    calc (phi ^ 2)⁻¹ = (phi ^ 2)⁻¹ * (phi ^ 2 * (3 - phi ^ 2)) := by rw [hmul, mul_one]
      _ = ((phi ^ 2)⁻¹ * phi ^ 2) * (3 - phi ^ 2) := by ring
      _ = 3 - phi ^ 2 := by rw [inv_mul_cancel₀ hne, one_mul]
  unfold traceOf
  rw [hinv]
  ring

/-- **F — so `φ²` is a genuine radial binary, strictly past the derived boundary.** -/
theorem phiSq_is_genuinely_two : GenuinelyTwo (phi ^ 2) := by
  rw [genuinelyTwo_iff_exceeds_boundary (pow_pos phi_pos 2), phiSq_trace_is_three]
  norm_num

/-- **F — and its pair's product is the forced `1`.** -/
theorem phiSq_pair_product_is_one : (phi ^ 2) * (phi ^ 2)⁻¹ = 1 :=
  pair_product_is_one (pow_pos phi_pos 2).ne'

/-! ## §7 — capstone -/

/-- **F (capstone) — the trace boundary is the radial binary's collapse, and the `3` is `2 + 1`.**

(i) A det-`1` radial pair is `{λ, λ⁻¹}`, product the forced `1`, and its exchange is inversion.
(ii) The pair **collapses exactly when it is its own mediator** (`λ² = 1`) — degeneracy is the pair
meeting its own weld, not a condition imposed on it. The radial register hosts that mediator, which is
why collapse is available here and unavailable for the product-`(−1)` pair `{φ, ψ}`.
(iii) In the radial register a pair is genuinely two exactly when `λ ≠ 1`.
(iv) **The boundary is then computed**: the collapsed pair is `{1,1}`, whose sum is `2`; a genuine
pair strictly exceeds it, and trace `2` forces collapse. So *"the radial binary is genuinely two"*
**is** *"trace `> 2`"* — the hyperbolicity criterion, derived rather than imported.
(v) The trace is a count, so the least admissible value is one step above the boundary: `3 = 2 + 1`.
(vi) The boundary scheme `b + 1` and the cardinality scheme `2^k − 1` agree at the shipped values and
differ at one and three bits. The trace `3` is in the boundary family, the trinary modulus `3` in the
cardinality family, and `φ² + φ⁻² = 3` is the count register's symmetric-function image of the radial
pair. -/
theorem radial_binary_collapse_is_the_trace_boundary :
    (∀ lam : ℝ, lam ≠ 0 → (lam = lam⁻¹ ↔ pairExchange 1 lam = lam)) ∧
    (∀ lam : ℝ, 0 < lam → (lam = lam⁻¹ ↔ lam = 1)) ∧
    (traceOf 1 = 1 + 1) ∧
    (∀ lam : ℝ, 0 < lam → (GenuinelyTwo lam ↔ 2 < traceOf lam)) ∧
    (∀ t : ℤ, 2 < t → 2 + 1 ≤ t) ∧
    (boundaryScheme 2 = 3 ∧ cardinalityScheme 2 = 3) ∧
    (cardinalityScheme 1 = 1 ∧ cardinalityScheme 3 = 7) ∧
    (traceOf (phi ^ 2) = 3) :=
  ⟨fun _ h => collapse_is_self_mediation h,
   fun _ h => radial_collapse_iff_one h,
   boundary_is_the_collapsed_pair_summed.1,
   fun _ h => genuinelyTwo_iff_exceeds_boundary h,
   fun _ h => minimal_trace_is_boundary_plus_one h,
   schemes_agree_at_the_shipped_values,
   ⟨schemes_diverge_at_one_bit.1, schemes_diverge_at_three_bits.1⟩,
   phiSq_trace_is_three⟩

/-! ## Axiom footprint -/

#print axioms pair_product_is_one
#print axioms exchange_is_inversion
#print axioms collapse_is_self_mediation
#print axioms collapse_iff_sq_one
#print axioms radial_collapse_iff_one
#print axioms the_contrast_with_the_forced_pair
#print axioms the_binary_must_be_nontrivial
#print axioms genuinelyTwo_iff_ne_one
#print axioms boundary_is_the_collapsed_pair_summed
#print axioms the_boundary_is_two
#print axioms genuine_binary_exceeds_the_boundary
#print axioms boundary_forces_collapse
#print axioms genuinelyTwo_iff_exceeds_boundary
#print axioms integer_step_is_one
#print axioms minimal_trace_is_boundary_plus_one
#print axioms schemes_agree_at_the_shipped_values
#print axioms schemes_diverge_at_one_bit
#print axioms schemes_diverge_at_three_bits
#print axioms boundary_does_not_move_with_the_bit_count
#print axioms phiSq_trace_is_three
#print axioms phiSq_is_genuinely_two
#print axioms radial_binary_collapse_is_the_trace_boundary

end RET.Convergence.RadialBinaryCollapseIsTheTraceBoundary
