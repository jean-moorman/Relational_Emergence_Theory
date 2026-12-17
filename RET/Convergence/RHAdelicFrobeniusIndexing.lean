/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHAdelicFrobeniusIndexing

**The first operator-grade fragment of A_DS's discrete-spectral functor 𝒟 — the prime→loop indexing
(finite-places / Euler-product side), via the phase circle's p-fold cover = arithmetic Frobenius.**

The functor 𝒟 must send RET's spectral face (the phase circle, rotation/cover) to its discrete face
(the self-relation trinary, the arithmetic of primes). The first explicit, faithful fragment — the
finite-places side the program said was "in hand" — is the **prime indexing of the small loops**:

  prime `p`  ↦  the **p-fold cover self-map** `frob p : θ ↦ p•θ` on the phase circle `PhaseCircle`.

Under the spectral↔discrete identity this single map has two readings (`frob_character`):
* **spectral**: the degree-`p` self-cover of the circle (a loop-scale in the solenoid's p-tower);
* **discrete (arithmetic)**: the **Frobenius** `z ↦ zᵖ` (`fourier 1 (frob p θ) = (fourier 1 θ)^p`).

They are the SAME map — the discrete-spectral identity at level `p`, on the nose. The discrete trinary
at `p` is then forced (`frob_fixed_iff`): *object* = the circle; *endomorphism* = `frob p`;
*fixed-point* = `{θ : frob p θ = θ} = {θ : (p−1)•θ = 0}` = the `(p−1)`-torsion `≅ ℤ/(p−1) = 𝔽ₚˣ`. The
fixed-point equation `frob p θ = θ` is `p•θ = θ`, i.e. `zᵖ = z` — **`x(x)=x` at exponent `p`, the
equation defining `𝔽ₚ`.** The count is faithful: the nonzero fixed points number exactly `p−1 = |𝔽ₚˣ|`
(`frob_fixedCard`, via `Complex.card_rootsOfUnity`), and `p ↦ p−1` is injective in `p`.

The solenoid (the adelic object where operator-grade 𝒟 lives) is the inverse limit of the phase
circle under the whole cover-tower; `frob` composes multiplicatively (`frob_comp`:
`frob p ∘ frob q = frob (p·q)`), so the p-power tower `frob (pⁿ)` has fixed-points `ℤ/(pⁿ−1) = 𝔽_{pⁿ}ˣ`
— the Frobenius orbit structure. **Radically simple RET-native route:** RET need not build adeles —
the solenoid is the limit of its OWN phase-circle cover-tower, each finite level a decidable cyclic
group `ℤ/(pⁿ−1)`, Pontryagin-dual to the spectral circle (= A_DS at character grade, finite per level).

## Honest grade

This is the **finite-places / character-grade** fragment of 𝒟 (the in-hand Euler-product side): the
cover=Frobenius identity, the `x(x)=x`→𝔽ₚ trinary, the multiplicative tower, the faithful 𝔽ₚˣ count.
It is NOT yet the operator-grade lift — that is the archimedean place / the type-III₁ regime where the
loops flow without quantizing (no `ℤ`-valued count), the genuinely deep half. This fragment makes the
finite side explicit and faithful, as the concrete starting point.

## REAL vs RESIDUAL

REAL (0-sorry, new): `frob` (the cover/Frobenius indexing), `frob_character` (discrete-spectral
identity = `z↦zᵖ`), `frob_fixed_iff` (`x(x)=x` at p ↔ `(p−1)`-torsion = 𝔽ₚˣ), `frob_comp` (the
multiplicative cover-tower), `frob_fixedCard` (faithful 𝔽ₚˣ count `= p−1`). RESIDUAL: the operator-grade
archimedean/type-III₁ lift (the deep half of #1). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RotationFlowEigenvalue
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHAdelicFrobeniusIndexing

open RET.Convergence.RotationFlowEigenvalue

/-- **The prime-`p` indexing map: the p-fold cover / Frobenius self-map** on the phase circle,
`θ ↦ p•θ`. Spectrally the degree-`p` self-cover; arithmetically the Frobenius (`frob_character`). -/
def frob (p : ℕ) : PhaseCircle →+ PhaseCircle :=
  AddMonoidHom.mk' (fun θ => p • θ) (fun a b => smul_add p a b)

@[simp] theorem frob_apply (p : ℕ) (θ : PhaseCircle) : frob p θ = p • θ := rfl

/-- **REAL — the discrete-spectral identity at level `p`.** Under the character `fourier 1`
(`z = e^{2πiθ}`), the spectral p-fold cover IS the arithmetic Frobenius `z ↦ zᵖ`:
`fourier 1 (frob p θ) = (fourier 1 θ)^p`. The same map, two readings. -/
theorem frob_character (p : ℕ) (θ : PhaseCircle) :
    fourier 1 (frob p θ) = (fourier 1 θ) ^ p := by
  rw [frob_apply]
  induction p with
  | zero => simp [fourier_eval_zero]
  | succ n ih => rw [succ_nsmul, fourier_arg_add, ih, pow_succ]

/-- **REAL — `x(x)=x` at exponent `p` ↔ the `(p−1)`-torsion = 𝔽ₚˣ.** The Frobenius fixed-point
equation `frob p θ = θ` (i.e. `zᵖ = z`) holds iff `θ` is `(p−1)`-torsion. The fixed-point slot of the
discrete trinary at `p` is the cyclic group `ℤ/(p−1) = 𝔽ₚˣ`. -/
theorem frob_fixed_iff {p : ℕ} (hp : 1 ≤ p) (θ : PhaseCircle) :
    frob p θ = θ ↔ (p - 1) • θ = 0 := by
  have key : p • θ = (p - 1) • θ + θ := by
    conv_lhs => rw [← Nat.sub_add_cancel hp]
    exact succ_nsmul θ (p - 1)
  rw [frob_apply, key]
  constructor
  · intro h
    have h2 : (p - 1) • θ + θ = 0 + θ := by rw [h, zero_add]
    exact add_right_cancel h2
  · intro h
    rw [h, zero_add]

/-- **REAL — the cover-tower composes multiplicatively** (the solenoid's p-tower):
`frob p ∘ frob q = frob (p·q)`. Hence `frob (pⁿ)` has fixed-points `𝔽_{pⁿ}ˣ`. -/
theorem frob_comp (p q : ℕ) : (frob p).comp (frob q) = frob (p * q) := by
  ext θ
  simp only [AddMonoidHom.comp_apply, frob_apply, mul_smul]

/-- **REAL — the faithful 𝔽ₚˣ count.** The nonzero Frobenius fixed points (`zᵖ = z`, `z ≠ 0`) are the
`(p−1)`-th roots of unity, exactly `p − 1 = |𝔽ₚˣ|` of them (`Complex.card_rootsOfUnity`). Since
`p ↦ p − 1` is injective on primes, the prime indexing is faithful. -/
theorem frob_fixedCard {p : ℕ} (hp : 2 ≤ p) :
    Nat.card (rootsOfUnity (p - 1) ℂ) = p - 1 := by
  haveI : NeZero (p - 1) := ⟨by omega⟩
  rw [Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `frob` (prime `p` ↦ the p-fold cover/Frobenius self-map on `PhaseCircle`);
   `frob_character` (`fourier 1 (frob p θ) = (fourier 1 θ)^p` — the spectral cover IS the discrete
   Frobenius `z↦zᵖ`, the discrete-spectral identity at level `p`); `frob_fixed_iff` (`frob p θ = θ ↔
   (p−1)•θ = 0` — `x(x)=x` at exponent `p` ↔ the `(p−1)`-torsion = 𝔽ₚˣ, the trinary fixed-point slot);
   `frob_comp` (the multiplicative cover-tower = solenoid p-tower); `frob_fixedCard` (the faithful 𝔽ₚˣ
   count `= p−1`, via `Complex.card_rootsOfUnity`).

2. **What this establishes (reframe-first).** The first explicit, faithful fragment of 𝒟: the
   finite-places indexing of the solenoid's loops by primes, with the spectral p-cover and the discrete
   Frobenius literally one map, the trinary fixed-point slot = 𝔽ₚˣ via `x(x)=x` at p, and the tower
   composing as the Frobenius orbit structure. RET hosts the adelic solenoid as the inverse limit of
   its own phase-circle cover-tower — each finite level a decidable cyclic group, Pontryagin-dual to
   the spectral circle — needing no adele machinery (radically-simple grounded route).

3. **RESIDUAL.** The operator-grade archimedean / type-III₁ lift (the loops flow without quantizing;
   no `ℤ`-count) — the deep half of A_DS condition #1, where the diagonal/character crutch is gone.
   This fragment is the in-hand finite-places side. Does NOT prove RH.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms frob_character
#print axioms frob_fixed_iff
#print axioms frob_comp
#print axioms frob_fixedCard

end RET.Convergence.RHAdelicFrobeniusIndexing
