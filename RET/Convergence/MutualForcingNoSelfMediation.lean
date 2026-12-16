/-
Copyright (c) 2026 RET program. GPL-3.0.

# MutualForcingNoSelfMediation — no register hosts the weld of its own binary: the radial pair's
  mediator forces the phase circle, the isometric pair's mediator forces the continuum

## The derivation (maintainer thread 2026-07-24; companion to the bridge/weld articulation)

Each dimension of the self-relation's closure carries a forced minimal binary, stated in its own
register:

  · the **radial (measured) register** carries the two return branches `{φ, ψ}` — expansion and
    contraction, the eigenvalue pair of the return `Mφ` (`GL2ZMobiusOrbits`,
    `OrientationBinaryAndSystoleDoubling`);
  · the **isometric (counted) register** carries the two antipodal weld presentations `{1, φ}` —
    the ambient and generation centerings' lift values (`GenerationWeldReflection`).

A multiplicative pair `{a, b}` has its own exchange — `x ↦ (a·b)/x`, the involution swapping the
two (`pairExchange_swaps`, `pairExchange_involutive`) — and the **weld of that exchange** (its
fixed point) is exactly the mediator `x` with `x² = a·b` (`pairExchange_fixed_iff`): the
geometric-mean self-dual point, the same structure the substrate already uses as THE mediating
value (`MacroMicroProjectionOffset.geometric_mean_is_self_dual`,
`GenerationWeldReflection.generation_weld_geometric_mean`). This module proves that **neither
register can host the weld of its own binary's exchange**:

  · **radial**: `x² = φ·ψ = −1` has NO solution in ℝ (`no_real_radial_mediator`) — the measured
    register cannot mediate expansion↔contraction. The mediator exists one register over: `i` with
    `i² = φ·ψ` (`radial_mediator_in_phase`), and `i = e^{iπ/2}` is the QUARTER-TURN
    (`radial_mediator_is_quarter_turn`), whose square is the half-turn `e^{iπ}`
    (`quarter_sq_is_half_turn`). **Mediating the radial binary forces the phase circle.**
  · **isometric**: `q² = 1·φ = φ` has NO solution in ℚ (`no_rational_isometric_mediator`, via
    `phi_irrational` / `sqrt_phi_irrational`) — the counted register cannot mediate its antipodal
    pair. The mediator exists in the continuum: `√φ = scaleAddress(¼)`, the QUARTER-SYSTOLE
    (`isometric_mediator_is_quarter_systole`), and it sits OFF the presentation lattice
    (`quarter_off_presentation_lattice`: `¼ ∉ ½ℤ`). **Mediating the isometric binary forces the
    continuum.**

So no register self-mediates, and the 2D spiral — both registers, welded by the conjugacy
`gapScale·systole = 2π` — is forced from either register's incompleteness alone. This is a
convergent route (Principle XVI over-determination) to the phase circle (second route: the 7→1
return closing the isometric register into `ℝ ⧸ pitch·ℤ`, `TheReturnClosesTheIsometricRegister`) and
to the continuum (existing route: the universal cover of the phase circle).

*(Corrected 2026-09-12: the second route cited here was `ClosedScaleGroundIsometry`, which took the
circle as given and derived no closure. The route is now real and is the module named above.)* It is also the native form of the Gödel shape: a register
attempting full self-relation alone generates content it provably cannot host — incompleteness as
the ENGINE of the next register, not a wall (see
`drafts/2026-07-24_bridge-weld-articulation/BRIDGE_WELD_ARTICULATION.md`).

## The dual-Euler ladder (the symmetric functions land in the DUAL register's closure quanta)

  | pair | sum → full quantum | product → half quantum | mediator → quarter quantum |
  |---|---|---|---|
  | radial `{φ, ψ}` | `φ+ψ = 1` (full turn; Euler `trace+det=0`) | `φ·ψ = −1 = e^{iπ}` | `i = e^{iπ/2}` |
  | isometric `{1, φ}` | `1+φ = φ²` (full systole — the GOLDEN EQUATION) | `1·φ = φ` (half-systole) | `√φ = scaleAddress(¼)` |

The defining equation of the golden ratio (`dual_euler_sum`: `1 + φ = φ²`) IS the isometric-pair
dual of Euler's identity (`euler_sum`/`euler_product`: `φ+ψ = 1`, `φ·ψ = −1`): each dimension's
binary generates the OTHER dimension's closure quanta as its symmetric functions.

## Honest scope

F (0-sorry): everything stated — the exchange machinery, both nonexistence theorems, both
hosted mediators (quarter-turn / quarter-systole), the off-lattice statement, the irrationality
chain (√5 → φ → √φ), and the dual-Euler ladder. Axioms `{propext, Classical.choice, Quot.sound}`,
no `native_decide`.

**The two readings this block used to carry are closed** (2026-09-09,
`RegisterArithmeticIsDerivedNotRead`; cited by name, since that module imports this one).

* *That `ℝ` is the measured/radial register and the `ℚ`-points the counted/isometric one.* **Not
  load-bearing.** `no_real_radial_mediator` is stated at `ℝ` but uses nothing about `ℝ`: the radial
  pair's product is `−1` and in **any** ordered field a square is non-negative, so no element squares
  to it. What the obstruction needs is that the register is *ordered*, which is what measuring a
  magnitude is. On the other side the counted register is the **derived** `ℤ`
  (`GPNStrongIntegerBase`, `TheDeckIsTheDegreeSpectrum`), so a mediator there is a *ratio of counts*
  and the obstruction is statable without naming `ℚ` at all: `a² ≠ φ·b²` for integers `b ≠ 0`.
  Naming the registers was never doing the work, which closes the reading better than defending it
  would.
* *The forcing reading, "hosted only in the extension ⟹ the extension is forced".* **A shipped
  theorem.** A pair's mediator is its exchange's fixed point (`pairExchange_fixed_iff`), and
  `ReturnFaceIsTheSymmetrization.no_returnFace_of_fixedPointFree` says an involution fixing nothing
  admits **no return face** on an inhabited carrier — the pair provably cannot be reconciled where it
  acts. With `weld_nonempty_of_returnFace` as the converse half, hosting the reconciliation and
  hosting the mediator are one condition. The forcing is that law applied, not a reading of
  Principle XI.
-/

import RET.Convergence.GL2ZMobiusOrbits
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.MutualForcingNoSelfMediation

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole scaleAddress group_law scaleAddress_pos)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half phi_pos)
open RET.Convergence.GL2ZMobiusOrbits (psi)

/-! ## §0 — register coherence: the two shipped `φ`'s are one -/

/-- The scale-axis `φ` (`UniversalScaleAddressOneParameter`) and the return-eigenvalue `φ`
(`GL2ZMobiusOrbits`) are the same real number, definitionally. -/
theorem registers_share_phi : phi = RET.Convergence.GL2ZMobiusOrbits.phi := rfl

theorem phi_mul_psi' : phi * psi = -1 :=
  RET.Convergence.GL2ZMobiusOrbits.phi_mul_psi

theorem phi_add_psi' : phi + psi = 1 :=
  RET.Convergence.GL2ZMobiusOrbits.phi_add_psi

theorem phi_sq' : phi ^ 2 = phi + 1 :=
  RET.Convergence.GL2ZMobiusOrbits.phi_sq

/-! ## §1 — the exchange of a multiplicative pair, and its weld -/

/-- The **exchange of a multiplicative pair** with product `P`: the involution `x ↦ P/x`. For any
pair `{a, b}` with `a·b = P` it swaps the two poles — the pair's own forced ℤ/2. -/
noncomputable def pairExchange (P x : ℝ) : ℝ := P / x

/-- **F — the exchange swaps the pair.** -/
theorem pairExchange_swaps {a b : ℝ} (ha : a ≠ 0) : pairExchange (a * b) a = b := by
  unfold pairExchange
  field_simp

/-- **F — the exchange is an involution** (away from `0`, for `P ≠ 0`). -/
theorem pairExchange_involutive {P x : ℝ} (hP : P ≠ 0) (hx : x ≠ 0) :
    pairExchange P (pairExchange P x) = x := by
  unfold pairExchange
  field_simp

/-- **F — the weld of the exchange is the mediator**: `x` is fixed by the pair's exchange iff
`x² = P` — the geometric-mean self-dual point. So "the register hosts the mediator of its binary"
= "the register contains the weld of the binary's own exchange". -/
theorem pairExchange_fixed_iff {P x : ℝ} (hx : x ≠ 0) :
    pairExchange P x = x ↔ x ^ 2 = P := by
  unfold pairExchange
  rw [div_eq_iff hx]
  constructor
  · intro h; rw [sq]; exact h.symm
  · intro h; rw [sq] at h; exact h.symm

/-! ## §2 — the radial binary cannot self-mediate: the phase circle is forced -/

/-- **F — the radial exchange swaps expansion and contraction**: `x ↦ (φψ)/x` carries `φ` to `ψ`. -/
theorem radial_exchange_swaps : pairExchange (phi * psi) phi = psi :=
  pairExchange_swaps (ne_of_gt phi_pos)

/-- **F — NO REAL MEDIATOR: the measured register cannot host the weld of its own binary.**
`x² = φ·ψ = −1` has no solution in ℝ. -/
theorem no_real_radial_mediator : ¬ ∃ x : ℝ, x ^ 2 = phi * psi := by
  rintro ⟨x, hx⟩
  rw [phi_mul_psi'] at hx
  nlinarith [sq_nonneg x]

/-- **F — equivalently: the radial pair's exchange has no fixed point in ℝ** (no nonzero real is
its own image under the expansion↔contraction swap). -/
theorem no_radial_self_weld : ¬ ∃ x : ℝ, x ≠ 0 ∧ pairExchange (phi * psi) x = x := by
  rintro ⟨x, hx, hfix⟩
  exact no_real_radial_mediator ⟨x, (pairExchange_fixed_iff hx).mp hfix⟩

/-- **F — the mediator lives one register over: `i² = φ·ψ`.** The phase register hosts the radial
binary's weld. -/
theorem radial_mediator_in_phase : Complex.I ^ 2 = ((phi * psi : ℝ) : ℂ) := by
  rw [phi_mul_psi']
  push_cast
  exact Complex.I_sq

/-- **F — the hosted mediator is the QUARTER-TURN**: `i = e^{iπ/2}`. -/
theorem radial_mediator_is_quarter_turn :
    Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **F — the quarter-turn squares to the half-turn**: `i² = e^{iπ}` — the mediator's square is
the radial pair's product, which is the isometric half-turn (`OrientationBinaryAndSystoleDoubling`:
`φ·ψ = −1 = det Mφ`, Euler). -/
theorem quarter_sq_is_half_turn : Complex.I ^ 2 = Complex.exp ((Real.pi : ℝ) * Complex.I) := by
  rw [Complex.exp_pi_mul_I, Complex.I_sq]

/-! ## §3 — the isometric binary cannot self-mediate: the continuum is forced -/

/-- **F — the isometric pair's values**: the two antipodal weld presentations' lifts, `1` (ambient)
and `φ` (generation) — `GenerationWeldReflection`'s two centerings. -/
theorem isometric_pair_values : scaleAddress 0 = 1 ∧ scaleAddress (1 / 2) = phi :=
  ⟨scaleAddress_zero', scaleAddress_half⟩

/-- **F — the isometric pair's product is `φ`** (the half-systole value — by the group law it is
`scaleAddress(0 + ½)`). -/
theorem isometric_product : scaleAddress 0 * scaleAddress (1 / 2) = phi := by
  rw [scaleAddress_zero', one_mul, scaleAddress_half]

/-- **F — the isometric exchange swaps the presentations**: `x ↦ (1·φ)/x` carries the ambient
value to the generation value. -/
theorem isometric_exchange_swaps :
    pairExchange (scaleAddress 0 * scaleAddress (1 / 2)) (scaleAddress 0)
      = scaleAddress (1 / 2) :=
  pairExchange_swaps (ne_of_gt (scaleAddress_pos 0))

/-- **F — `√5` is irrational** (5 is prime). -/
theorem sqrt5_irrational : Irrational (Real.sqrt 5) := by
  simpa using (by norm_num : Nat.Prime 5).irrational_sqrt

/-- **F — `φ` is irrational.** -/
theorem phi_irrational : Irrational phi := by
  intro h
  obtain ⟨q, hq⟩ := h
  apply sqrt5_irrational
  refine ⟨2 * q - 1, ?_⟩
  push_cast
  rw [hq]
  show (2 : ℝ) * ((1 + Real.sqrt 5) / 2) - 1 = Real.sqrt 5
  ring

/-- **F — `√φ` is irrational.** -/
theorem sqrt_phi_irrational : Irrational (Real.sqrt phi) := by
  intro h
  obtain ⟨q, hq⟩ := h
  apply phi_irrational
  refine ⟨q ^ 2, ?_⟩
  push_cast
  rw [hq]
  exact Real.sq_sqrt phi_pos.le

/-- **F — NO RATIONAL MEDIATOR: the counted register cannot host the weld of its own binary.**
`q² = 1·φ = φ` has no solution in ℚ. -/
theorem no_rational_isometric_mediator :
    ¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) := by
  rintro ⟨q, hq⟩
  rw [isometric_product] at hq
  exact phi_irrational ⟨q ^ 2, by push_cast; exact hq⟩

/-- **F — the mediator lives in the continuum: `(√φ)² = 1·φ`.** -/
theorem isometric_mediator_in_continuum :
    Real.sqrt phi ^ 2 = scaleAddress 0 * scaleAddress (1 / 2) := by
  rw [isometric_product]
  exact Real.sq_sqrt phi_pos.le

/-- **F — the hosted mediator is the QUARTER-SYSTOLE**: `√φ = scaleAddress(¼)` — the same
geometric-mean self-dual structure, one quarter-winding up. -/
theorem isometric_mediator_is_quarter_systole : Real.sqrt phi = scaleAddress (1 / 4) := by
  have hsq : scaleAddress (1 / 4) * scaleAddress (1 / 4) = phi := by
    rw [← group_law, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, scaleAddress_half]
  rw [← hsq, Real.sqrt_mul_self (scaleAddress_pos _).le]

/-- **F — the quarter-address is OFF the presentation lattice**: `¼ ∉ ½ℤ` — the mediator cannot
sit at any weld presentation; it is genuinely between the counted points. -/
theorem quarter_off_presentation_lattice : ¬ ∃ n : ℤ, (1 / 4 : ℝ) = (n : ℝ) / 2 := by
  rintro ⟨n, hn⟩
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

/-! ## §4 — the dual-Euler ladder -/

/-- **F — Euler face (the radial pair's symmetric functions are the ISOMETRIC closure quanta)**:
`φ + ψ = 1` (the full-turn character) and `φ·ψ = −1` (the half-turn character). -/
theorem euler_sum_product : phi + psi = 1 ∧ phi * psi = -1 :=
  ⟨phi_add_psi', phi_mul_psi'⟩

/-- **F — dual-Euler (the isometric pair's symmetric functions are the RADIAL closure quanta)**:
`1 + φ = φ²` — the golden defining equation as the sum of the two weld presentations reaching the
full systole — and `1·φ = φ`, the half-systole. -/
theorem dual_euler_sum : scaleAddress 0 + scaleAddress (1 / 2) = phi ^ 2 := by
  rw [scaleAddress_zero', scaleAddress_half, phi_sq']
  ring

/-! ## §5 — capstone -/

/-- **F (capstone) — mutual forcing / no self-mediation.**
(i) The radial binary `{φ, ψ}` has no mediator in ℝ; its mediator is `i`, the quarter-turn, whose
square is the half-turn — the phase circle is forced. (ii) The isometric binary `{1, φ}` has no
mediator in ℚ; its mediator is `√φ = scaleAddress(¼)`, the quarter-systole, off the presentation
lattice — the continuum is forced. (iii) Each pair's symmetric functions are the dual register's
closure quanta (Euler / the golden equation). No register self-mediates; the 2D spiral is forced
from either register's incompleteness alone. -/
theorem mutual_forcing_no_self_mediation :
    (¬ ∃ x : ℝ, x ^ 2 = phi * psi) ∧
    (Complex.I ^ 2 = ((phi * psi : ℝ) : ℂ) ∧
      Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I) ∧
    (¬ ∃ q : ℚ, (q : ℝ) ^ 2 = scaleAddress 0 * scaleAddress (1 / 2)) ∧
    (Real.sqrt phi = scaleAddress (1 / 4) ∧ Irrational (Real.sqrt phi)) ∧
    (phi + psi = 1 ∧ phi * psi = -1) ∧
    (scaleAddress 0 + scaleAddress (1 / 2) = phi ^ 2 ∧
      scaleAddress 0 * scaleAddress (1 / 2) = phi) :=
  ⟨no_real_radial_mediator,
   ⟨radial_mediator_in_phase, radial_mediator_is_quarter_turn⟩,
   no_rational_isometric_mediator,
   ⟨isometric_mediator_is_quarter_systole, sqrt_phi_irrational⟩,
   euler_sum_product,
   ⟨dual_euler_sum, isometric_product⟩⟩

/-! ## Axiom footprint -/

#print axioms pairExchange_fixed_iff
#print axioms no_real_radial_mediator
#print axioms no_radial_self_weld
#print axioms radial_mediator_in_phase
#print axioms radial_mediator_is_quarter_turn
#print axioms phi_irrational
#print axioms sqrt_phi_irrational
#print axioms no_rational_isometric_mediator
#print axioms isometric_mediator_is_quarter_systole
#print axioms quarter_off_presentation_lattice
#print axioms dual_euler_sum
#print axioms mutual_forcing_no_self_mediation

end RET.Convergence.MutualForcingNoSelfMediation
