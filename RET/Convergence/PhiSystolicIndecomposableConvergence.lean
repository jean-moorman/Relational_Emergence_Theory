/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.PhiSystolicIndecomposableConvergence — M1 geometric-face
  corroboration: φ (the systole `2 log φ`) is the minimal indecomposable orbit, the
  geometric face of the same indecomposability that `frob`/primes give arithmetically.

Principle XVI completion of M1 (`SelfCoverPrimeIndecomposable`): a single route is an
incomplete derivation awaiting convergence. M1 derived, ARITHMETICALLY, that the
indecomposable self-covers are the primes. Here is the GEOMETRIC face: the closed
self-relational orbits are geodesics, the *minimal* one (the systole) is `2 log φ`
(shipped `GeodesicC2Wedge.c0` / `GL2ZMobiusOrbits.geodesicLength`), and minimality forces
primitivity (indecomposability). One principle — **the minimal closed orbit is primitive** —
instantiated on both faces of `𝒟`.

## The shared abstract principle (REAL, 0-sorry)

`min_is_primitive`: in any length spectrum `S ⊆ ℝ`, the least positive element is
**`Primitive`** — not a proper integer multiple `k•y` (`k ≥ 2`) of another spectrum element
(geometrically: not the k-fold repetition of a shorter closed orbit). Minimality ⟹
primitivity. This is the one indecomposability both faces instantiate.

## The two faces (and the honest seam)

* **Arithmetic (Riemann / `frob`):** the least indecomposable self-cover is `frob 2` (the
  smallest prime), its period `log 2` is the least orbit-period, hence primitive. REAL.
* **Geometric (Selberg / φ):** the systole `2 log φ` (the shortest closed geodesic length —
  an R-α-IMPORTED interpretation, `GL2ZMobiusOrbits:152`), as a least length, is primitive.
  REAL given the imported systole hypothesis.

**The seam (do NOT conflate):** the two minima are `log 2` and `2 log φ` — DISTINCT reals on
DISTINCT faces (arithmetic prime-number flow vs geometric prime-geodesic flow). They share
only the ROLE (least ⟹ primitive). Their being faces of ONE self-relational flow is `𝒟` / the
explicit-formula convergence = M5 — the **no-other** (Q3/GPN-strong) / ζ-shadow, which is RH-grade and
open (the weld theorem `selfRelation_on_weld` is ζ-free and does not supply it). This module ships the shared
*skeleton* (the principle + both instantiations), isolating exactly what is generic (the
principle) from the single-flow identification (no-other / the ζ-shadow).

## R-α verification: see §R-alpha subsection at module bottom
-/

import RET.Convergence.SelfCoverPrimeIndecomposable
import RET.Convergence.GL2ZMobiusOrbits
import RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.PhiSystolicIndecomposableConvergence

open RET.Convergence.SelfCoverPrimeIndecomposable

/-- A length `x` is **primitive** in a spectrum `S` if it is not a proper integer-multiple
`k•y` (`k ≥ 2`) of another spectrum element — geometrically, not the k-fold repetition of a
shorter closed orbit. -/
def Primitive (S : Set ℝ) (x : ℝ) : Prop :=
  ∀ (k : ℕ) (y : ℝ), 2 ≤ k → y ∈ S → x = (k : ℝ) * y → False

/-- **The shared principle (REAL): the least positive length is primitive.** Minimality ⟹
indecomposability of a closed self-relational orbit. -/
theorem min_is_primitive {S : Set ℝ} {x : ℝ} (hx : IsLeast S x) (hpos : 0 < x) :
    Primitive S x := by
  rintro k y hk hyS hxy
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hy0 : 0 < y := by
    by_contra h
    push_neg at h
    have : x ≤ 0 := by rw [hxy]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hk0) h
    linarith
  have hyx : y < x := by
    have h1 : (0 : ℝ) ≤ ((k : ℝ) - 2) * y := mul_nonneg (by linarith) (le_of_lt hy0)
    nlinarith [hxy, hy0, h1]
  have hle : x ≤ y := hx.2 hyS
  linarith

/-! ## §1 — Arithmetic face (Riemann / frob): least indecomposable = prime 2 -/

/-- The least indecomposable self-cover is `frob 2` — the smallest prime. -/
theorem arithmetic_least_indecomposable : IsLeast {n : ℕ | Indecomposable n} 2 := by
  constructor
  · exact (indecomposable_iff_prime 2).mpr Nat.prime_two
  · intro n hn; exact hn.1

/-- The arithmetic orbit-period spectrum: `log n` over indecomposable self-covers. -/
def arithPeriods : Set ℝ := {ℓ : ℝ | ∃ n : ℕ, Indecomposable n ∧ ℓ = Real.log n}

/-- `log 2` is the least arithmetic orbit-period (the systole of the prime-number flow). -/
theorem arith_systole : IsLeast arithPeriods (Real.log 2) := by
  constructor
  · exact ⟨2, (indecomposable_iff_prime 2).mpr Nat.prime_two, by norm_num⟩
  · rintro ℓ ⟨n, hn, rfl⟩
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    exact Real.log_le_log (by norm_num) h2n

/-- **Arithmetic face: the minimal orbit-period `log 2` is primitive** — the smallest prime's
period is not a repetition. REAL. -/
theorem arith_systole_primitive : Primitive arithPeriods (Real.log 2) :=
  min_is_primitive arith_systole (Real.log_pos (by norm_num))

/-! ## §2 — Geometric face (Selberg / φ): the systole 2 log φ -/

/-- The geometric systole — the shortest closed-geodesic length — wired to the shipped
`2 log φ` (`GL2ZMobiusOrbits.geodesicLength`). -/
noncomputable def geoSystole : ℝ := GL2ZMobiusOrbits.geodesicLength

/-- The systole IS `2 log φ`. -/
theorem geoSystole_eq_two_log_phi : geoSystole = 2 * Real.log GL2ZMobiusOrbits.phi := rfl

/-- The systole is the shipped level-0 cascade contraction rate `c₀` (the φ generative rate). -/
theorem geoSystole_eq_c0 :
    geoSystole = RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge.c0 :=
  (RET.Foundations.GroundedRoutes.Correspondences.GeodesicC2Wedge.c0_is_geodesic_length).symm

/-- The systole is a positive length. -/
theorem geoSystole_pos : 0 < geoSystole := by
  rw [geoSystole_eq_two_log_phi]
  have h := Real.log_pos GL2ZMobiusOrbits.one_lt_phi
  linarith

/-- **Geometric face: the systole, as a least length, is primitive.** Given the imported
systole interpretation (`2 log φ` IS the shortest geodesic length, i.e. least in its spectrum
`S`), it is not a k-fold repetition of a shorter orbit. REAL given the import. -/
theorem geo_systole_primitive (S : Set ℝ) (hsys : IsLeast S geoSystole) :
    Primitive S geoSystole :=
  min_is_primitive hsys geoSystole_pos

/-! ## §3 — Convergence: two faces, one indecomposability -/

/-- **M1 geometric-face corroboration (assembled): two faces, one indecomposability.** The
principle `min_is_primitive` instantiated on both faces of `𝒟`:
- arithmetic: the least indecomposable self-cover is the smallest prime, period `log 2`
  primitive;
- geometric: the systole `2 log φ`, as a least length, is primitive.
The two minima are distinct (`log 2 ≠ 2 log φ`); they share only the role. The single-flow
identification (`log 2`'s flow = `2 log φ`'s flow) is `𝒟` / M5 — OPEN, not asserted. -/
theorem two_faces_one_indecomposability :
    (IsLeast {n : ℕ | Indecomposable n} 2 ∧ Primitive arithPeriods (Real.log 2)) ∧
      (∀ S : Set ℝ, IsLeast S geoSystole → Primitive S geoSystole) :=
  ⟨⟨arithmetic_least_indecomposable, arith_systole_primitive⟩, geo_systole_primitive⟩

#print axioms two_faces_one_indecomposability

/-!
## §R-alpha verification

**REAL (0-sorry, 0-new-axiom; expect only `propext, Classical.choice, Quot.sound`):**
`min_is_primitive` (minimal ⟹ primitive, general), `arithmetic_least_indecomposable`,
`arith_systole`, `arith_systole_primitive` (arithmetic face fully proven, tied to M1's
`Indecomposable`), `geoSystole_eq_two_log_phi`, `geoSystole_eq_c0` (wired to shipped `c0`),
`geoSystole_pos`, `geo_systole_primitive`, `two_faces_one_indecomposability`.

**IMPORTED (R-α, cited, NOT proved):** that `2 log φ` IS the systole — the shortest closed
geodesic length — is the R-α-imported dynamical interpretation flagged in
`GL2ZMobiusOrbits:152` (the cat-map / Selberg content is substrate-of-origin WSF/WS17). Here it
enters honestly as the hypothesis `IsLeast S geoSystole` in `geo_systole_primitive`; the module
does NOT prove `2 log φ` minimal in a constructed geodesic spectrum.

**OPEN (NOT claimed):** that the arithmetic flow (`log 2` least, prime-number) and the geometric
flow (`2 log φ` systole, prime-geodesic) are the SAME self-relational flow — i.e. `log 2` and
`2 log φ` are two faces of one spectrum. That is `𝒟` / the explicit-formula convergence = M5,
RH-grade. The two minima are DISTINCT reals; this module asserts only the shared *role*
(least ⟹ primitive), never their equality or same-flow identity.

**What this corroborates:** M1's "indecomposable atoms" notion is not frob-specific — it is the
geometric primitivity of the systole as well (Principle XVI: two routes, one content). The
genuine open is sharpened to exactly the single-flow identification (M5), with everything
generic (the minimal-is-primitive skeleton) discharged and the import (the systole) named.
-/

end RET.Convergence.PhiSystolicIndecomposableConvergence
