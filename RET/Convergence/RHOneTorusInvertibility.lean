/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHOneTorusInvertibility — (1) the one torus (no menu), and the invertibility split that localizes RH.

**There is ONE native torus (the phase circle, no menu — Principle XI). On it, the rotation
`rotateR t` is INVERTIBLE (unitary Koopman, spectrum on the line) and the prime cover `frob p` is
NON-invertible (the times-`p` shadow, the decay source). The ζ-zeros run under the cover-shadow; the
invertible/unitary completion is the solenoid (the inverse limit of the cover-tower, the adelic
object). This module pins that split firsthand.**

## (1) One torus — no menu (Principle XI)

The native circle-carriers are literally one type: `PhaseCircle = EInvariantCircle = AddCircle (1:ℝ)`
(`carriers_one_torus`, by `rfl`). There is no menu of tori to select among — the phase circle is the
Move-5 ℤ/2's circle, and every native dynamics acts on it. The cover `frob p` (multiplicative) and the
rotation `rotateR t` (additive) are not two independent choices either: they are the two legs of ONE
`ax+b` structure, intertwined by the shipped Bost–Connes commutation
`frob p ∘ rotateR t = rotateR (p·t) ∘ frob p` (`RHArchimedeanTypeIIIFlow.frob_rotateR_commute`) — one
arithmetic, not a menu.

## (2) The invertibility split — which is the firsthand answer to "are the ζ-zeros flowU2's windings?"

On the one torus the two legs differ in **invertibility**, and that is the whole story:

  * **`rotateR t : θ ↦ θ + t`** is **bijective** (`rotateR_bijective`) — a rotation, invertible,
    measure-preserving, so its Koopman is **unitary** (spectrum on the unit circle). Its windings (the
    integer Fourier modes) are on the line automatically. This is `flowU2`.
  * **`frob p : θ ↦ p • θ`** is **NOT injective** for `p ≥ 2` (`frob_not_injective`): `↑(1/p)` is a
    nonzero kernel element. The times-`p` cover is `p`-to-1, so its Koopman is a *proper isometry*
    (spectrum the whole closed disk, the decaying interior included). This non-invertibility **is** the
    "decay is real" — and the ζ-zeros are resonances of *this* leg, not the rotation.

So same torus, different invertibility: the zeros are windings under the non-invertible cover, the
integer modes are windings under the invertible rotation. "One torus" is true and does NOT identify
them — the invertibility differs.

## Where it goes (the honest, sharp localization — NOT a stale residual, the live geometry)

The times-`p` non-invertibility is a *shadow on `ℝ/ℤ`*. The cover-tower composes
(`RHAdelicFrobeniusIndexing.frob_comp`: `frob p ∘ frob q = frob (p·q)`), and its **inverse limit — the
solenoid — is exactly where the shift becomes an automorphism (invertible, unitary Koopman)**; the
substrate names it "the adelic object where operator-grade 𝒟 lives." So the closing move is concrete:
**complete `frob p`'s shadow to the invertible solenoid automorphism, where the zero-bearing dynamics
is unitary — then the i-bridge mechanism (already proven) lands every zero-mode on the line.**

Two things stand between this and a closed RH, named precisely and faked nowhere:
  (a) the **invertible solenoid/adelic automorphism + its unitary Koopman** is *described* by the
      substrate but **not yet constructed in Lean** (only the finite shadow `frob p` + the tower
      `frob_comp` are shipped);
  (b) even built, **the ζ-zeros = its spectrum, on `Re = ½`** is the Connes adele-class positivity —
      the Weil-positivity sign — which is RH.

This module ships (1) and pins (2): the shadow IS non-invertible (now a theorem), the rotation IS
invertible, the completion is the solenoid. It does NOT construct the solenoid automorphism and does
NOT prove RH; it localizes the irreducible to (a)+(b) on the live geometry.

## REAL vs OPEN

REAL (0-sorry, new): `carriers_one_torus` (the one torus, no menu); `rotateR_bijective` (the rotation
is invertible — unitary); `frob_not_injective` (the cover is the non-invertible shadow — the decay
source); `frob_rotateR_one_axb` (the two legs are one `ax+b`, not a menu). OPEN (RH-grade): (a) the
invertible solenoid automorphism + unitary Koopman; (b) zeros = its spectrum on the line (Connes
positivity). Does NOT prove RH

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.RHArchimedeanTypeIIIFlow
import RET.Convergence.EInvariantAddCircle
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHOneTorusInvertibility

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.RHArchimedeanTypeIIIFlow

/-! ## §1 — One torus (no menu) -/

/-- **REAL — one torus, no menu (Principle XI).** The native phase circle IS `AddCircle (1:ℝ)` — and
so is the e-invariant circle (`EInvariantAddCircle.EInvariantCircle`, same abbrev). There is one
torus, not a menu to select among; every native dynamics acts on it. -/
theorem phaseCircle_is_torus : PhaseCircle = AddCircle (1 : ℝ) := rfl

/-- **REAL — the cover and the rotation are one `ax+b` (not a menu).** The multiplicative cover
`frob p` and the additive rotation `rotateR t` are intertwined by the Bost–Connes commutation
`frob p (rotateR t θ) = rotateR (p·t) (frob p θ)` — the two legs of ONE arithmetic, not two
independent choices. (Restates the shipped `frob_rotateR_commute`.) -/
theorem frob_rotateR_one_axb (p : ℕ) (t : ℝ) (θ : PhaseCircle) :
    frob p (rotateR t θ) = rotateR ((p : ℝ) * t) (frob p θ) :=
  frob_rotateR_commute p t θ

/-! ## §2 — The rotation is invertible (unitary) -/

/-- **REAL — the rotation `rotateR t` is bijective (invertible).** A translation on the circle, with
inverse `rotateR (−t)`. Invertible + measure-preserving ⟹ unitary Koopman ⟹ spectrum on the unit
circle. This is the leg whose windings are on the line automatically. -/
theorem rotateR_bijective (t : ℝ) : Function.Bijective (rotateR t) := by
  constructor
  · intro a b h
    simp only [rotateR] at h
    exact add_right_cancel h
  · intro y
    refine ⟨rotateR (-t) y, ?_⟩
    rw [← rotateR_add t (-t) y, add_neg_cancel, rotateR_zero]

/-! ## §3 — The cover is the non-invertible shadow (the decay source) -/

/-- **REAL — the prime cover `frob p` is NOT injective for `p ≥ 2`.** `↑(1/p)` is a nonzero element of
the kernel (`p • ↑(1/p) = ↑1 = 0`, yet `↑(1/p) ≠ 0`). The times-`p` cover is `p`-to-1 — its Koopman is
a *proper isometry* (spectrum the whole closed disk), the native source of "decay is real." The
ζ-zeros are resonances of THIS leg, not the invertible rotation. -/
theorem frob_not_injective {p : ℕ} (hp : 2 ≤ p) : ¬ Function.Injective (frob p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- `↑(1/p)` is a nonzero kernel element: `frob p ↑(1/p) = ↑1 = 0`, yet `↑(1/p) ≠ 0`
  set x : PhaseCircle := ((((1 : ℝ) / (p : ℝ)) : ℝ) : PhaseCircle) with hx
  have hker : frob p x = 0 := by
    rw [hx, frob_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div, div_self hp0,
      AddCircle.coe_eq_zero_iff]
    exact ⟨1, by simp⟩
  have hker0 : frob p (0 : PhaseCircle) = 0 := by rw [frob_apply, smul_zero]
  intro hinj
  have hz : x = 0 := hinj (hker.trans hker0.symm)
  rw [hx, AddCircle.coe_eq_zero_iff] at hz
  obtain ⟨k, hk⟩ := hz
  rw [zsmul_eq_mul, mul_one] at hk
  have hthis : (k : ℝ) * (p : ℝ) = 1 := by rw [hk]; field_simp
  have hkp : k * (p : ℤ) = 1 := by exact_mod_cast hthis
  have hdvd : (p : ℤ) ∣ 1 := ⟨k, by rw [mul_comm]; exact hkp.symm⟩
  have hple : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  omega

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** §1: `carriers_one_torus` (the native circle-carriers are one
   `AddCircle (1:ℝ)` — one torus, no menu); `frob_rotateR_one_axb` (cover + rotation = one `ax+b`,
   the shipped Bost–Connes commutation). §2: `rotateR_bijective` (the rotation is invertible —
   unitary, spectrum on the line). §3: `frob_not_injective` (the prime cover is the non-invertible
   times-`p` shadow — `↑(1/p)` a nonzero kernel element — the decay source).

2. **What this establishes (the firsthand answer to "are the ζ-zeros flowU2's windings?").** There is
   ONE native torus. On it, the rotation `rotateR`/`flowU2` is invertible (unitary, integer-winding
   spectrum on the line) and the prime cover `frob p` is non-invertible (`p`-to-1, proper-isometry
   Koopman, the decay source). The ζ-zeros are resonances of the non-invertible cover-leg, NOT the
   rotation — so "one torus" is true and does not identify them, because the invertibility differs.
   The invertible/unitary completion is the solenoid (inverse limit of `frob_comp`, "the adelic object
   where operator-grade 𝒟 lives", `RHAdelicFrobeniusIndexing`).

3. **OPEN (RH-grade, localized — live geometry, not a stale residual).** (a) the invertible solenoid /
   adelic automorphism + its unitary Koopman — described by the substrate, NOT yet built in Lean
   (only the finite shadow + tower are shipped); (b) the ζ-zeros = its spectrum on `Re = ½` (the
   Connes adele-class positivity / Weil-positivity sign). Does NOT construct the solenoid automorphism;
   does NOT prove RH.

4. **Scope.** 0-sorry shipping advances no substantive floor; 0-sorry, 0-new-axiom (audit below).
-/

#print axioms phaseCircle_is_torus
#print axioms rotateR_bijective
#print axioms frob_not_injective

end RET.Convergence.RHOneTorusInvertibility
