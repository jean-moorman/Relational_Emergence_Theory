/-
Copyright (c) 2026 RET program. GPL-3.0.

# OrientationBinaryAndSystoleDoubling — the minimal binary IS the orientation character,
  and the systole's factor of 2 is that character's order

Two linked results on the self-relation's return, built entirely on shipped substrate.

**(1) The minimal binary carries a sign, not just a cardinality.** `Move5MinimalBinary`
realizes Move 5 as `Bool` with `Bool.not` — an involution on a two-element type, with the
reinforcing / non-reinforcing reading carried in prose. The six routes of `ZTwoMultiRoute`
are likewise cardinality-2 witnesses. Here the binary is *constructed* with its sign: the
return generator is the Fibonacci matrix `Mφ = [[1,1],[1,0]]` (`GL2ZMobiusOrbits`), whose
determinant is `−1` (`det_Mφ`), so the `k`-fold return has orientation character

  `orient k = det (Mφ^k) = (−1)^k`

taking exactly two values. Its two modes are not interchangeable labels:

  * `orient k = +1` — **orientation-preserving**: the return lands on itself. Reinforcing.
  * `orient k = −1` — **orientation-reversing**: the return lands on its *mirror*. A mirrored
    landing is not a completed return — source ≠ sink, the loop has not closed. The mirror is
    the derived non-reinforcing pole of Move 5's binary: internal, forced, occupiable
    mid-winding (credit's rung, the deck's order-2 point) — a standing non-closure, not an
    excluded state. Non-reinforcing.

**(2) The Euler bridge: the orientation character IS the half-turn character.**
`(−1)^k = e^{iπk}` (`halfTurn_eq_orient`), so `det` on the return tower and the phase
circle's half-turn are one character. At `k = 1` this is `e^{iπ} = −1 = det Mφ = φ·ψ`
(`phi_mul_psi`), and with `trace Mφ = 1` (`trace_Mφ`) the ambient closes:

  `trace Mφ + det Mφ = 1 + (−1) = 0`   (`trace_add_det_ambient`)

— Euler's identity, read on the half-return. At `k = 2` it is `e^{2πi} = +1`, the full return.

**(3) The systole's factor of 2 is forced.** `GL2ZMobiusOrbits.geodesicLength_eq_two_mul_entropy`
(`ℓ = 2·h`) is, by that module's own honest-scope note, Bowen/Selberg bookkeeping — the `2`
imported, not derived. It is derived here. The half-return `Mφ` has multiplier `φ`
(length `log φ = entropy`) but `det = −1`: it does not return, it returns mirrored. The
minimal `k > 0` with `orient k = +1` is `k = 2` (`minimal_closing_return`), so the minimal
genuine return is `Mφ²`, with multiplier `φ²` and length `2 log φ = systole`. The `2` is the
order of the orientation character — the deck of the orientation double cover — i.e. exactly
the number of half-turns needed to carry `e^{iπ}` to `e^{2πi} = 1`.

**One discriminant, two orientation sectors.** The general GL₂ return eigenvalue is
`(t + √(t² − 4d))/2`. At `(t,d) = (1,−1)` it is `φ`; at `(t,d) = (3,+1)` it is `φ²`. Both have
discriminant `5` (`shared_discriminant`): the half-return and the full return are the two
orientation sectors of one real-quadratic content, not two objects. The trace-3 minimality
used by `YangMillsGapDiscreteness.minimal_hyperbolic_trace_is_3` is minimality *within the
orientation-preserving sector* — `Mφ` is hyperbolic at trace 1 — so that restriction to
`SL₂` is the closure condition, here made explicit.

## Verification

0-sorry, standard trio (`propext, Classical.choice, Quot.sound`), no `native_decide`.

The two-valued character is Move 5's reinforcing / non-reinforcing binary. A return is `x(x) = x`,
source = sink; an orientation-reversing landing lands on the mirror — the loop has not closed, so
it is not yet a return (a determinant fact, `det = −1 ≠ +1`, not an exclusion: the mirror is the
derived non-reinforcing pole, occupied mid-winding). Closure — source = sink — is restored only at
even depth, the same self-coincidence that puts RET's self-relational content at `Re = ½`; that is
what makes the `2` in the systole the order of the orientation character.
-/

import RET.Convergence.GL2ZMobiusOrbits
import RET.Convergence.GPNStrongNativePrimes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

namespace RET.Convergence.OrientationBinaryAndSystoleDoubling

open RET.Convergence.GL2ZMobiusOrbits

/-! ## §1 — The orientation character of the `k`-fold return -/

/-- The **orientation character** of the `k`-fold return: the determinant of `Mφ^k`.
`+1` is orientation-preserving (the return lands on itself), `−1` orientation-reversing
(it lands on its mirror). -/
def orient (k : ℕ) : ℤ := Matrix.det (Mφ ^ k)

/-- **the orientation character is `(−1)^k`.** Determinant is multiplicative and
`det Mφ = −1` (`det_Mφ`), so the return tower carries the alternating sign. -/
theorem orient_eq_neg_one_pow (k : ℕ) : orient k = (-1) ^ k := by
  unfold orient
  rw [Matrix.det_pow, det_Mφ]

/-- **the half-return is orientation-REVERSING**: `orient 1 = −1`. -/
theorem orient_half : orient 1 = -1 := by
  rw [orient_eq_neg_one_pow]; ring

/-- **the full return is orientation-PRESERVING**: `orient 2 = +1`. -/
theorem orient_full : orient 2 = 1 := by
  rw [orient_eq_neg_one_pow]; ring

/-! ## §2 — The binary: two modes, with their sign content -/

/-- **Reinforcing** at step `k`: the return is orientation-preserving — it lands on itself.
The complement (`orient k = −1`) is the **non-reinforcing** mode: the return lands on its
mirror — the derived non-reinforcing pole of Move 5's binary, a standing non-closure occupied
mid-winding (the loop closes only at even `k`). -/
def Reinforcing (k : ℕ) : Prop := orient k = 1

instance (k : ℕ) : Decidable (Reinforcing k) := by
  unfold Reinforcing; infer_instance

/-- **the character takes exactly two values.** -/
theorem orient_two_valued (k : ℕ) : orient k = 1 ∨ orient k = -1 := by
  rw [orient_eq_neg_one_pow]
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

/-- **the two modes are genuinely distinct** (the binary is non-trivial). -/
theorem orient_modes_distinct : (1 : ℤ) ≠ -1 := by decide

/-- **the half-return does NOT close.** It is the non-reinforcing mode. -/
theorem not_reinforcing_one : ¬ Reinforcing 1 := by
  unfold Reinforcing; rw [orient_half]; decide

/-- **reinforcing exactly at even depth.** The orientation character has order 2:
the return closes precisely on the even half-turns. -/
theorem reinforcing_iff_even (k : ℕ) : Reinforcing k ↔ Even k := by
  unfold Reinforcing
  rw [orient_eq_neg_one_pow]
  constructor
  · intro h
    rcases Nat.even_or_odd k with hk | hk
    · exact hk
    · rw [hk.neg_one_pow] at h; exact absurd h (by decide)
  · intro h; exact h.neg_one_pow

/-- The **ℤ/2 label** of the return depth — the orientation character read as the minimal
binary. -/
def orientMode (k : ℕ) : ZMod 2 := (k : ZMod 2)

/-- **the ℤ/2 label is trivial exactly when the return is reinforcing.** This is the
minimal binary carrying its sign: `0 ↦ +1` (closes), `1 ↦ −1` (mirrors). -/
theorem orientMode_zero_iff_reinforcing (k : ℕ) : orientMode k = 0 ↔ Reinforcing k := by
  unfold orientMode
  rw [reinforcing_iff_even]
  exact ZMod.natCast_eq_zero_iff_even

/-! ## §3 — The Euler bridge: the orientation character IS the half-turn character -/

/-- The **half-turn character** on the phase circle: `k` successive half-turns. -/
noncomputable def halfTurn (k : ℕ) : ℂ := Complex.exp ((k : ℂ) * (Real.pi * Complex.I))

/-- **the half-turn character IS the orientation character**: `e^{iπk} = (−1)^k`.
The determinant on the return tower and the phase circle's half-turn are one character —
the arithmetic (discrete) and spectral faces of the same binary. -/
theorem halfTurn_eq_orient (k : ℕ) : halfTurn k = ((orient k : ℤ) : ℂ) := by
  unfold halfTurn
  rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I, orient_eq_neg_one_pow]
  push_cast
  ring

/-- **`e^{iπ} = −1 = det Mφ`.** The spectral half-turn and the return's orientation
reversal are the same value. -/
theorem euler_half_return : halfTurn 1 = ((Matrix.det Mφ : ℤ) : ℂ) := by
  rw [halfTurn_eq_orient, orient]
  norm_num

/-- **`e^{2πi} = +1 = det (Mφ²)`.** The full return is the trivial orientation. -/
theorem euler_full_return : halfTurn 2 = 1 := by
  rw [halfTurn_eq_orient, orient_full]
  norm_num

/-- **Euler's identity, on the half-return**: `e^{iπ} + 1 = 0`. -/
theorem euler_identity_native : halfTurn 1 + 1 = 0 := by
  rw [halfTurn_eq_orient, orient_half]
  norm_num

/-- **the ambient closes: `trace Mφ + det Mφ = 0`.** The half-return's trace is the
identity (`1`, the terminal / reinforcing end) and its determinant is the half-turn (`−1`,
the non-reinforcing mode); their sum is the ambient. Equivalently `φ + ψ = 1` and
`φ · ψ = −1` (`phi_add_psi`, `phi_mul_psi`): the two radial branches sum to the identity
and multiply to the spectral half-turn. -/
theorem trace_add_det_ambient : Matrix.trace Mφ + Matrix.det Mφ = 0 := by
  rw [trace_Mφ, det_Mφ]; ring

/-- **the branch form of the same statement**, on the real spectrum. -/
theorem branches_sum_and_product : phi + psi = 1 ∧ phi * psi = -1 :=
  ⟨phi_add_psi, phi_mul_psi⟩

/-! ## §4 — One discriminant, two orientation sectors -/

/-- The **return eigenvalue** at trace `t` and determinant `d`: the larger root of
`λ² − tλ + d`. -/
noncomputable def returnEigen (t d : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 - 4 * d)) / 2

/-- **the half-return and the full return share the discriminant `5`.** They are the
two orientation sectors of one real-quadratic content, not two objects. -/
theorem shared_discriminant :
    (1 : ℝ) ^ 2 - 4 * (-1) = 5 ∧ (3 : ℝ) ^ 2 - 4 * 1 = 5 := by
  constructor <;> norm_num

/-- **the half-return's eigenvalue is `φ`** (trace 1, det −1). -/
theorem halfReturn_eigen : returnEigen 1 (-1) = phi := by
  unfold returnEigen phi
  norm_num

/-- **the full return's eigenvalue is `φ²`** (trace 3, det +1) — the systolic
eigenvalue, the return flow's radial out-scaling. -/
theorem fullReturn_eigen : returnEigen 3 1 = phi ^ 2 := by
  unfold returnEigen
  rw [phi_sq]
  unfold phi
  norm_num
  ring

/-- **the full return really is trace 3, det 1.** `Mφ² = [[2,1],[1,1]]`, so the
`(t,d) = (3,+1)` sector above is `Mφ²` itself, not a stipulation. -/
theorem fullReturn_trace_det : Matrix.trace (Mφ ^ 2) = 3 ∧ Matrix.det (Mφ ^ 2) = 1 := by
  constructor
  · rw [pow_two, Mφ_sq_explicit]; simp [Matrix.trace_fin_two]
  · rw [pow_two, Mφ_sq_explicit, Matrix.det_fin_two_of]; norm_num

/-- **the full return's eigenvalue IS the shipped systolic eigenvalue** `φsq`
(`GPNStrongNativePrimes.systolic_eigenvalue`): the return flow's radial out-scaling. -/
theorem fullReturn_eigen_is_systolic :
    returnEigen 3 1 = RET.Convergence.GPNStrongSpectralReturnRealization.φsq := by
  rw [← RET.Convergence.GPNStrongNativePrimes.systolic_eigenvalue]
  unfold returnEigen
  norm_num

/-! ## §5 — The systole's factor of 2 is the orientation character's order -/

/-- The **length of the `k`-fold return**: `log` of its multiplier `φ^k`. -/
noncomputable def returnLength (k : ℕ) : ℝ := (k : ℝ) * Real.log phi

/-- **`φ` is Mathlib's `goldenRatio`** (both are `(1+√5)/2`). Stated explicitly so the
identification with `GPNStrongNativePrimes.systole` below is visible rather than hidden in a `rfl`. -/
theorem phi_eq_goldenRatio : phi = Real.goldenRatio := rfl

/-- **the length convention holds on the HALF-return**: its length is the log of its
own multiplier `φ` (the `(t,d) = (1,−1)` eigenvalue). -/
theorem returnLength_one_is_log_multiplier :
    returnLength 1 = Real.log (returnEigen 1 (-1)) := by
  rw [halfReturn_eigen]; unfold returnLength; push_cast; ring

/-- **the same convention on the FULL return**: its length is the log of its own
multiplier `φ²` (the `(t,d) = (3,+1)` eigenvalue). So the two lengths are read off one rule,
and their ratio is `2` solely because the orientation character has order `2`. -/
theorem returnLength_two_is_log_multiplier :
    returnLength 2 = Real.log (returnEigen 3 1) := by
  rw [fullReturn_eigen, Real.log_pow]
  unfold returnLength; push_cast; ring

/-- **the half-return's length is the entropy** `log φ`. -/
theorem returnLength_one : returnLength 1 = entropy := by
  unfold returnLength entropy; ring

/-- **the full return's length is twice the entropy.** -/
theorem returnLength_two : returnLength 2 = 2 * entropy := by
  unfold returnLength entropy; push_cast; ring

/-- **the minimal orientation-closing return is the SQUARE.** No positive depth below
`2` is reinforcing: the half-return reverses orientation, so a single traversal is not a
return at all. -/
theorem minimal_closing_return (k : ℕ) (hk : 0 < k) (h : Reinforcing k) : 2 ≤ k := by
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · interval_cases k
    · exact absurd h not_reinforcing_one
  · exact hge

/-- **the factor of 2 in the systole is the orientation character's order.**
The minimal genuine (orientation-closing) return is `Mφ²`, and its length is `2 log φ` — the
systole. The `2` is not Bowen/Selberg bookkeeping; it is the number of half-turns carrying
`e^{iπ}` to `e^{2πi} = 1`. -/
theorem systole_from_orientation_order :
    (∀ k : ℕ, 0 < k → Reinforcing k → 2 ≤ k) ∧ Reinforcing 2 ∧
      returnLength 2 = RET.Convergence.GPNStrongNativePrimes.systole := by
  refine ⟨minimal_closing_return, orient_full, ?_⟩
  rw [RET.Convergence.GPNStrongNativePrimes.systole_eq]
  unfold returnLength
  push_cast
  rfl

/-- **`geodesicLength = 2·entropy`, derived.** `GL2ZMobiusOrbits` ships this as
imported Bowen/Selberg bookkeeping; here it is the orientation character's order. -/
theorem geodesicLength_derived : geodesicLength = returnLength 2 := by
  unfold geodesicLength returnLength
  push_cast; ring

/-! ## §6 — Capstone -/

/-- **The minimal binary is the orientation character, and the systole's `2` is its order.**

* the return tower's orientation character is `(−1)^k`, two-valued, reinforcing exactly at
  even depth (the minimal binary, *with* its sign);
* that character IS the phase circle's half-turn `e^{iπk}` — at `k = 1`, Euler's identity
  `e^{iπ} + 1 = 0`, equal to `det Mφ = φ·ψ`;
* the half-return reverses orientation, so the minimal genuine return is the square, whose
  length is the systole `2 log φ`. -/
theorem orientation_binary_and_systole_doubling :
    (∀ k : ℕ, orient k = (-1) ^ k) ∧
    (∀ k : ℕ, Reinforcing k ↔ Even k) ∧
    (∀ k : ℕ, halfTurn k = ((orient k : ℤ) : ℂ)) ∧
    (halfTurn 1 + 1 = 0) ∧
    (Matrix.trace Mφ + Matrix.det Mφ = 0) ∧
    (¬ Reinforcing 1 ∧ Reinforcing 2) ∧
    (returnLength 1 = Real.log (returnEigen 1 (-1)) ∧
       returnLength 2 = Real.log (returnEigen 3 1)) ∧
    (returnLength 2 = RET.Convergence.GPNStrongNativePrimes.systole) :=
  ⟨orient_eq_neg_one_pow, reinforcing_iff_even, halfTurn_eq_orient, euler_identity_native,
   trace_add_det_ambient, ⟨not_reinforcing_one, orient_full⟩,
   ⟨returnLength_one_is_log_multiplier, returnLength_two_is_log_multiplier⟩,
   systole_from_orientation_order.2.2⟩

/-! ## Axiom footprint -/

#print axioms orientation_binary_and_systole_doubling
#print axioms euler_identity_native
#print axioms halfTurn_eq_orient
#print axioms trace_add_det_ambient
#print axioms systole_from_orientation_order
#print axioms geodesicLength_derived
#print axioms minimal_closing_return
#print axioms reinforcing_iff_even
#print axioms fullReturn_eigen
#print axioms fullReturn_eigen_is_systolic
#print axioms returnLength_two_is_log_multiplier
#print axioms orientMode_zero_iff_reinforcing

end RET.Convergence.OrientationBinaryAndSystoleDoubling
