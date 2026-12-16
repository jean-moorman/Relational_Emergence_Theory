/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoRhythmFamilies — there are exactly two families of period ratio, one of which can
  lock and one of which provably cannot, and the split is the two registers again

A rhythm is a repeatable return. The substrate generates return-periods in exactly two places, and
they are the two registers of the closure coordinate:

  * the **isometric** register is a lattice (`TwoSpikeKindsForced.isometric_values_are_separated`),
    and its periods are counts: the order of a modulation within a level
    (`TwoTGateWidths.order_mem`, the admissible orders `{1,2,3,4,6}`) and the carry quantum across
    levels (`WaveCycleClosure.the_modulus_closures_carry_once`, `m` closures per carry at modulus `m`);
  * the **radial** register is dense (`TwoSpikeKindsForced.radial_values_are_dense`), and its
    periods are scales: a half-rung step multiplies the scale address by `φ`
    (`UniversalScaleAddressOneParameter.group_law` with `GenerationWeldReflection.scaleAddress_half`).
    **[X] `systoleTime ∝ φ^d` was cited here and is retired** — `PeriodIsSpectral` proves the
    winding is invariant at every depth (`spectral_invariant_in_depth`) while the radial coordinate
    carries `φsq^d` (`radial_scales_in_depth`), and refutes the swap outright
    (`spectral_does_not_scale`). Nothing below changes: every theorem here is about `φ^k` as a
    **ratio** between two rhythms, never about a period being scaled by depth.

Two rhythms lock when some whole number of cycles of one is a whole number of cycles of the other —
commensurability, which is exactly rationality of their ratio. The two families fall on opposite
sides of that line, and neither side is a modelling choice:

  > **every isometric ratio is commensurable** (`isometric_ratios_commensurate`), and moreover every
  > admissible order is `2^a·3^b` (`order_is_smooth3`) with **no factor of 5 and none of 7**
  > (`five_not_smooth3`, `seven_not_smooth3`, on top of `no_order_five` / `no_order_seven`), and the
  > carry quantum `3` is smooth too — so the whole locking family is `3`-smooth;

  > **no radial ratio is commensurable** (`golden_power_never_commensurate`): for every depth
  > separation `k > 0` and every pair of whole cycle-counts, `m · φ^k ≠ n`. Not "does not in this
  > model" — cannot, because `φ^k` is irrational for every `k > 0` (`goldenPow_irrational`).

The dynamical consequence is already shipped and is imported rather than rebuilt. A rational
rotation number gives a closed orbit (`RotationNumberInvariant.rotateR_rational_periodic`: the flow
is literally `q`-periodic); an irrational one has no periodic orbit at all
(`RHEInvariantComparisonMap.free_no_periodicOrbit`, `irrational_free`). Instantiating those two at
the two families is the content of §4:

  > **isometric rhythms return** (`isometric_rhythm_returns`) and **radial rhythms never return**
  > (`radial_rhythm_never_returns`, `radial_no_finite_period`).

## The convergence (Principle 4), from a subtree that knows nothing about this one

The gauge stratum shipped the same dichotomy independently, and in the sharpest possible form. Its
two *primitive* orbit lengths are `L3 = systole` and `L4 = log(2+√3)`, and their ratio is proved to
sit strictly inside `(4/3, 7/5)` (`YangMillsMassRatioSpacing.mass_ratio_in_bounds`) — so it is
neither `1` nor `2`: **two genuinely distinct primitive orbits are not harmonically related**
(`distinct_primitive_orbits_not_harmonic`). The integer ratios in that subtree arise only from
traversing *one* orbit several times. That is exactly the split here: the locking family is one
orbit counted repeatedly, and the non-locking family is distinct primitive orbits.

## What is proved (0-sorry, no `native_decide`)

  * `order_is_smooth3`, `five_not_smooth3`, `seven_not_smooth3`, `base_is_smooth3` — the locking
    family is `3`-smooth, and `5` and `7` are excluded twice over;
  * `isometric_ratios_commensurate` — a whole number of cycles of each meets;
  * `goldenPow_linear_form`, `goldenPow_irrational` — `φ^k = a·φ + b` with `a > 0`, hence irrational;
  * `golden_power_never_commensurate` — `m·φ^k ≠ n` for all whole `m > 0`, `n`, `k > 0`;
  * `isometric_rhythm_returns` / `radial_rhythm_never_returns` / `radial_no_finite_period` — the
    dynamical form, on the shipped phase circle;
  * `families_are_disjoint` — no radial ratio is an isometric one;
  * `distinct_primitive_orbits_not_harmonic` — the convergent gauge-stratum leg.

No domain reading is asserted: every statement is about the admissible orders of `2T`, about `φ`,
and about the shipped phase circle.

**The modulus.** Statements here are at the modulus `base` (or its powers), the per-rung count of
non-reinforcing cells. Among moduli that count closures, the carry whose firing on the rungs is derived
is the one-rung carry (`TheCarryBetweenLevelsHasModulusOneRung.derivedOnRungs_carryFires_iff`).
-/

import RET.Neuro.TwoTGateWidths
import RET.Neuro.WeldIsCarryNotErasure
import RET.Convergence.RotationNumberInvariant
import RET.Convergence.RHEInvariantComparisonMap
import RET.Convergence.YangMillsMassRatioSpacing
import Mathlib.Tactic

namespace RET.Neuro.TwoRhythmFamilies

open RET.Neuro.BinaryTetrahedralUnits RET.Neuro.TwoTGateWidths
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle rotateR)

/-! ## §1 — the locking family is `3`-smooth -/

/-- A period is **`3`-smooth** when it factors as `2^a · 3^b`. -/
def Smooth3 (n : ℕ) : Prop := ∃ a b : ℕ, n = 2 ^ a * 3 ^ b

/-- **REAL — every admissible order is `3`-smooth.** The orders realised in the modulation group are
`{1,2,3,4,6}` (`order_mem`), and each is `2^a·3^b`: `1 = 2⁰3⁰`, `2 = 2¹3⁰`, `3 = 2⁰3¹`, `4 = 2²3⁰`,
`6 = 2¹3¹`. So every within-level period ratio is a ratio of `3`-smooth numbers. -/
theorem order_is_smooth3 : ∀ q ∈ units, Smooth3 (order q) := by
  intro q hq
  have h := order_mem q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h <;> rw [h]
  · exact ⟨0, 0, by norm_num⟩
  · exact ⟨1, 0, by norm_num⟩
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨2, 0, by norm_num⟩
  · exact ⟨1, 1, by norm_num⟩

/-- **REAL — the carry quantum is `3`-smooth.** The across-level period, `WeldIsCarryNotErasure.base`,
is `3` itself, so the tower contributes nothing outside the family. -/
theorem base_is_smooth3 : Smooth3 RET.Neuro.WeldIsCarryNotErasure.base :=
  ⟨0, 1, by rw [RET.Neuro.WeldIsCarryNotErasure.base_eq_three]; norm_num⟩

/-- **REAL — `5` is not `3`-smooth.** -/
theorem five_not_smooth3 : ¬ Smooth3 5 := by
  rintro ⟨a, b, h⟩
  have h5 : (5 : ℕ).Prime := by norm_num
  have hdvd : (5 : ℕ) ∣ 2 ^ a * 3 ^ b := ⟨1, by rw [← h]⟩
  rcases (Nat.Prime.dvd_mul h5).mp hdvd with hc | hc
  · have := Nat.Prime.dvd_of_dvd_pow h5 hc; omega
  · have := Nat.Prime.dvd_of_dvd_pow h5 hc; omega

/-- **REAL — `7` is not `3`-smooth.** -/
theorem seven_not_smooth3 : ¬ Smooth3 7 := by
  rintro ⟨a, b, h⟩
  have h7 : (7 : ℕ).Prime := by norm_num
  have hdvd : (7 : ℕ) ∣ 2 ^ a * 3 ^ b := ⟨1, by rw [← h]⟩
  rcases (Nat.Prime.dvd_mul h7).mp hdvd with hc | hc
  · have := Nat.Prime.dvd_of_dvd_pow h7 hc; omega
  · have := Nat.Prime.dvd_of_dvd_pow h7 hc; omega

/-- **REAL — so `5` and `7` are excluded twice over.** They are absent from the group's orders
(`no_order_five`, `no_order_seven`) and they are absent from the smooth family the orders generate.
Two independent exclusions of the same two primes. -/
theorem five_and_seven_excluded_twice :
    (∀ q ∈ units, order q ≠ 5) ∧ (∀ q ∈ units, order q ≠ 7) ∧
    (¬ Smooth3 5) ∧ (¬ Smooth3 7) :=
  ⟨no_order_five, no_order_seven, five_not_smooth3, seven_not_smooth3⟩

/-! ## §2 — the locking family is commensurable -/

/-- **REAL — two isometric periods always meet.** For whole periods `p, q` with `q > 0`, running the
ratio `p/q` for `q` cycles gives exactly `p` — a whole number of cycles of each. This is
commensurability, and it holds for *every* pair of counts, so nothing in the isometric register can
fail to lock. -/
theorem isometric_ratios_commensurate (p q : ℕ) (hq : 0 < q) :
    ∃ m n : ℕ, 0 < m ∧ (m : ℝ) * ((p : ℝ) / (q : ℝ)) = (n : ℝ) := by
  refine ⟨q, p, hq, ?_⟩
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp

/-- **REAL — and the ratio of two admissible orders is rational.** -/
theorem order_ratio_rational (p q : HQ) (_hp : p ∈ units) (_hq : q ∈ units) :
    ∃ r : ℚ, ((order p : ℝ)) / ((order q : ℝ)) = (r : ℝ) :=
  ⟨(order p : ℚ) / (order q : ℚ), by push_cast; ring⟩

/-! ## §3 — the non-locking family: `φ^k` is irrational -/

open Real (goldenRatio)

/-- **REAL — `φ^k` has the linear form `a·φ + b` with `a > 0`.** By induction on `k`, using
`φ² = φ + 1`: the coefficients are the Fibonacci numbers, and the leading one never vanishes. -/
theorem goldenPow_linear_form (k : ℕ) (hk : 0 < k) :
    ∃ a b : ℕ, 0 < a ∧ goldenRatio ^ k = (a : ℝ) * goldenRatio + (b : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact ⟨1, 0, by norm_num, by rw [hm]; norm_num⟩
      · obtain ⟨a, b, ha, hab⟩ := ih hm
        refine ⟨a + b, a, by omega, ?_⟩
        have hsq : goldenRatio ^ 2 = goldenRatio + 1 := Real.goldenRatio_sq
        calc goldenRatio ^ (m + 1)
            = goldenRatio ^ m * goldenRatio := by ring
          _ = ((a : ℝ) * goldenRatio + (b : ℝ)) * goldenRatio := by rw [hab]
          _ = (a : ℝ) * goldenRatio ^ 2 + (b : ℝ) * goldenRatio := by ring
          _ = (a : ℝ) * (goldenRatio + 1) + (b : ℝ) * goldenRatio := by rw [hsq]
          _ = ((a : ℝ) + (b : ℝ)) * goldenRatio + (a : ℝ) := by ring
          _ = (((a + b : ℕ)) : ℝ) * goldenRatio + ((a : ℕ) : ℝ) := by push_cast; ring

/-- **REAL — `φ^k` is irrational for every `k > 0`.** If it were a rational `r`, then from
`φ^k = a·φ + b` with `a > 0` we could solve `φ = (r − b)/a`, contradicting the irrationality of `φ`
(Mathlib's `goldenRatio_irrational`). -/
theorem goldenPow_irrational (k : ℕ) (hk : 0 < k) : Irrational (goldenRatio ^ k) := by
  obtain ⟨a, b, ha, hab⟩ := goldenPow_linear_form k hk
  intro hmem
  obtain ⟨r, hr⟩ := hmem
  have haR : ((a : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  apply Real.goldenRatio_irrational
  refine ⟨(r - (b : ℚ)) / (a : ℚ), ?_⟩
  have hrr : (r : ℝ) = (a : ℝ) * goldenRatio + (b : ℝ) := by rw [hr, hab]
  push_cast
  rw [div_eq_iff haR]
  linarith [hrr]

/-- **REAL — no whole number of cycles of a golden-ratio rhythm ever meets a whole number of cycles
of its partner.** For every depth separation `k > 0`, every cycle count `m > 0` and every `n`,
`m · φ^k ≠ n`. This is exactly the failure of commensurability — and it is not a statement about how
long one would have to wait, but about there being no such pair at all. -/
theorem golden_power_never_commensurate (k : ℕ) (hk : 0 < k) (m n : ℕ) (hm : 0 < m) :
    (m : ℝ) * goldenRatio ^ k ≠ (n : ℝ) := by
  intro h
  have hmR : ((m : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply goldenPow_irrational k hk
  refine ⟨(n : ℚ) / (m : ℚ), ?_⟩
  push_cast
  rw [div_eq_iff hmR]
  linear_combination -h

/-- **REAL — the two families are disjoint.** No radial ratio is an isometric one: a golden power is
never a ratio of whole periods. -/
theorem families_are_disjoint (k : ℕ) (hk : 0 < k) (p q : ℕ) (_hq : 0 < q) :
    goldenRatio ^ k ≠ (p : ℝ) / (q : ℝ) := by
  intro h
  apply goldenPow_irrational k hk
  exact ⟨(p : ℚ) / (q : ℚ), by push_cast; rw [h]⟩

/-! ## §4 — the dynamical form, on the shipped phase circle -/

/-- **REAL (instantiated) — an isometric rhythm returns.** A rational ratio `p/q` gives a genuinely
periodic flow: after `q` cycles every phase is back where it started. This is
`RotationNumberInvariant.rotateR_rational_periodic` at the isometric family. -/
theorem isometric_rhythm_returns (p : ℤ) (q : ℕ) (hq : 0 < q) (x : PhaseCircle) :
    (rotateR ((p : ℝ) / (q : ℝ)))^[q] x = x :=
  RET.Convergence.RotationNumberInvariant.rotateR_rational_periodic p q hq x

/-- **REAL (instantiated) — a radial rhythm never returns.** For a golden-power ratio the flow has
no periodic orbit whatsoever: no phase is ever carried back to itself. This is
`RHEInvariantComparisonMap.free_no_periodicOrbit` at the radial family. -/
theorem radial_rhythm_never_returns (k : ℕ) (hk : 0 < k) (θ : PhaseCircle) :
    rotateR (goldenRatio ^ k) θ ≠ θ :=
  RET.Convergence.RHEInvariantComparisonMap.free_no_periodicOrbit (goldenPow_irrational k hk) θ

/-- **REAL (instantiated) — and no iterate of it closes either.** For every positive cycle count the
accumulated phase is nonzero, so a golden-power rhythm has no finite period at any multiple. -/
theorem radial_no_finite_period (k : ℕ) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
    n • ((goldenRatio ^ k : ℝ) : PhaseCircle) ≠ 0 :=
  RET.Convergence.RHEInvariantComparisonMap.irrational_free (goldenPow_irrational k hk) hn

/-! ## §5 — the convergent gauge-stratum leg -/

open RET.Convergence.YangMillsMassRatioSpacing (massRatio mass_ratio_in_bounds)

/-- **REAL (convergent route) — two genuinely distinct primitive orbits are not harmonically
related.** The gauge stratum's two primitive orbit lengths have a ratio proved to lie strictly inside
`(4/3, 7/5)`, so it is neither `1` (the same orbit) nor `2` (an octave of it). That subtree reached
the same split from the mass spectrum and knows nothing about modulation orders or depth steps:
integer ratios come from traversing one orbit repeatedly, and distinct primitive orbits do not lock. -/
theorem distinct_primitive_orbits_not_harmonic : massRatio ≠ 1 ∧ massRatio ≠ 2 := by
  obtain ⟨hlo, hhi⟩ := mass_ratio_in_bounds
  constructor
  · intro h; rw [h] at hlo; norm_num at hlo
  · intro h; rw [h] at hhi; norm_num at hhi

/-! ## §6 — capstone -/

/-- **REAL (assembled) — two rhythm families, one that locks and one that provably cannot.**
(i) Every admissible within-level period is `3`-smooth and so is the across-level carry quantum, and
`5` and `7` are excluded both from the group's orders and from the smooth family.
(ii) Every isometric ratio is commensurable — some whole number of cycles of each meets — and the
flow at a rational ratio is genuinely periodic.
(iii) `φ^k` is irrational for every `k > 0`, so no whole cycle counts ever meet, the flow has no
periodic orbit, and no iterate of it closes.
(iv) The two families are disjoint, and the gauge stratum reaches the same split independently: its
two distinct primitive orbits are neither identical nor an octave apart. -/
theorem two_rhythm_families :
    (∀ q ∈ units, Smooth3 (order q)) ∧
    (Smooth3 RET.Neuro.WeldIsCarryNotErasure.base) ∧
    (¬ Smooth3 5 ∧ ¬ Smooth3 7) ∧
    (∀ p q : ℕ, 0 < q → ∃ m n : ℕ, 0 < m ∧ (m : ℝ) * ((p : ℝ) / (q : ℝ)) = (n : ℝ)) ∧
    (∀ k : ℕ, 0 < k → Irrational (goldenRatio ^ k)) ∧
    (∀ k : ℕ, 0 < k → ∀ m n : ℕ, 0 < m → (m : ℝ) * goldenRatio ^ k ≠ (n : ℝ)) ∧
    (∀ (k : ℕ), 0 < k → ∀ θ : PhaseCircle, rotateR (goldenRatio ^ k) θ ≠ θ) ∧
    (massRatio ≠ 1 ∧ massRatio ≠ 2) :=
  ⟨order_is_smooth3, base_is_smooth3, ⟨five_not_smooth3, seven_not_smooth3⟩,
   isometric_ratios_commensurate, goldenPow_irrational, golden_power_never_commensurate,
   radial_rhythm_never_returns, distinct_primitive_orbits_not_harmonic⟩

/-! ## Axiom footprint -/

#print axioms order_is_smooth3
#print axioms base_is_smooth3
#print axioms five_not_smooth3
#print axioms seven_not_smooth3
#print axioms isometric_ratios_commensurate
#print axioms goldenPow_linear_form
#print axioms goldenPow_irrational
#print axioms golden_power_never_commensurate
#print axioms families_are_disjoint
#print axioms isometric_rhythm_returns
#print axioms radial_rhythm_never_returns
#print axioms radial_no_finite_period
#print axioms distinct_primitive_orbits_not_harmonic
#print axioms two_rhythm_families

end RET.Neuro.TwoRhythmFamilies
