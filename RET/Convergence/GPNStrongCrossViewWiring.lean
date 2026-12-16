/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongCrossViewWiring — out/ret ARE the cross-view 𝒟 faces; the absorption spectrum is 𝒟's
  resonance face; the ζ-shadow is the cross-view identity (ζ-free)  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]

The return flow's out/return are not *like* the cross-view coupling 𝒟 = X_BS ∘ X_DB — they **are** its two
faces. `CrossViewMagnitude` names them: `X_DB` is "discrete, expanding `ρ`", `X_BS` is "spectral,
contracting `1/ρ`", paired by `crossViewMagnitude ρ = 1 − ρ⁻²`. With `ρ = φ`: the expanding face is
`ρ² = φ²` (the `out`-scaling `φsq`), the contracting face is `ρ⁻² = φ⁻²` (the `ret`-scaling `φsq⁻¹`).

## The wiring

  * `out_is_XDB` — the out scales by the expanding face `φ² = φsq > 1` (X_DB, discrete/matter);
  * `ret_is_XBS` — the return scales by the contracting face `φ⁻² = φsq⁻¹ < 1` (X_BS, spectral/field);
  * `crossView_pairs_faces` — `crossViewMagnitude φ = 1 − φsq⁻¹`: the 𝒟 magnitude is `1 −` the contracting
    face (`= 1/φ`, the shipped `crossViewMagnitude_phi`);
  * `faces_share_fixed_locus` — `outC z = z ↔ retC z = z` (both `↔ Re z = ½`): the expanding and contracting
    faces share the **self-dual fixed locus** (the critical line). The two faces agree on *where*.

## The absorption spectrum is the X_BS (spectral) resonance face

The absorption resonances (`GPNStrongAbsorptionSpectrum`) are the spectral content of the contracting face
X_BS; their eigenvalue `exp(s(z−½))` is unimodular (on-circle = discrete-primordial) exactly on the line
(`crossViewEigenvalue_unimodular_iff`), coinciding with `outC z = z`.

## The ζ-shadow: the cross-view identity (ζ-free) — forcing the two faces to COINCIDE on the content

The faces agree on the locus (provable). The open is that the **generated content lands on it** — that the
spectral (X_BS) values are the unimodular/discrete-primordial (on-circle) ones. Stated ζ-free as
`CrossViewIdentityNative` (abstract over the generated-content predicate); `crossViewIdentityNative_forces_line`
proves it forces the line. The shipped `CrossViewIdentityForcesLine.CrossViewIdentity` is its ζ-extraction
(generated-content := `ζ(·)=0`), marked `≡ RH, not discharged`. This module does **not** discharge it.

## GRADE — REAL for the wiring + the conditional; the identity is the EXPLICIT open

REAL (0-sorry, standard trio): `out_is_XDB`, `ret_is_XBS`, `crossView_pairs_faces` (out/ret = the 𝒟 faces);
`faces_share_fixed_locus` (shared self-dual locus); `crossViewEigenvalue_unimodular_iff` (spectral
eigenvalue unimodular ⟺ on-line); `crossViewIdentityNative_forces_line` (the identity forces the line,
ζ-free conditional).

OPEN (stated, not smuggled): `CrossViewIdentityNative` *holding for the generated content* (the two faces
coincide on it) — `≡ RH`, the cross-view coupling 𝒟, not discharged; locus forced, content-membership open.
No `riemannZeta` in any theorem here. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

import RET.Convergence.GPNStrongSpectralReturnRealization
import RET.Convergence.GPNStrongAbsorptionSpectrum
import RET.Convergence.CrossViewMagnitude
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongCrossViewWiring

open Complex
open RET.Convergence.GPNStrongSpectralReturnRealization
  (φsq φsq_pos φsq_ne_zero φsq_ne_one one_lt_φsq outRadial retRadial outC retC outC_fixed_iff)
open RET.Convergence.CrossViewMagnitude (crossViewMagnitude)

/-! ## §1 — out/ret ARE the cross-view 𝒟 faces (expanding X_DB / contracting X_BS) -/

/-- `GL2ZMobiusOrbits.phi` (the systolic scale `ρ`) is the golden ratio. -/
theorem phi_eq : GL2ZMobiusOrbits.phi = Real.goldenRatio := rfl

/-- **REAL — the out is the expanding face X_DB (`ρ² = φ² > 1`).** -/
theorem out_is_XDB : φsq = GL2ZMobiusOrbits.phi ^ 2 ∧ 1 < φsq := by
  refine ⟨?_, one_lt_φsq⟩
  rw [phi_eq]; rfl

/-- **REAL — the return is the contracting face X_BS (`ρ⁻² = φ⁻² < 1`).** -/
theorem ret_is_XBS : φsq⁻¹ = (GL2ZMobiusOrbits.phi ^ 2)⁻¹ ∧ φsq⁻¹ < 1 := by
  refine ⟨?_, ?_⟩
  · rw [phi_eq]; rfl
  · rw [inv_lt_one_iff₀]; right; exact one_lt_φsq

/-- **REAL — the cross-view 𝒟 magnitude pairs the two faces.** `crossViewMagnitude φ = 1 − φsq⁻¹`: the 𝒟
magnitude is `1 −` the contracting (X_BS) face `φ⁻²` (`= 1/φ`, the shipped `crossViewMagnitude_phi`). -/
theorem crossView_pairs_faces : crossViewMagnitude GL2ZMobiusOrbits.phi = 1 - φsq⁻¹ := by
  unfold crossViewMagnitude φsq
  rw [phi_eq, one_div]

/-! ## §2 — the two faces share the self-dual fixed locus (the critical line) -/

theorem φsq_inv_ne_one : φsq⁻¹ ≠ 1 := by rw [ne_eq, inv_eq_one]; exact φsq_ne_one

theorem retRadial_fixed_iff (s : ℝ) : retRadial s = s ↔ s = 1 / 2 := by
  unfold retRadial
  constructor
  · intro h
    have h2 : (φsq⁻¹ - 1) * (s - 1 / 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by linarith [h3] : φsq⁻¹ = 1) φsq_inv_ne_one
    · linarith [h3]
  · intro h; rw [h]; ring

theorem retC_fixed_iff (z : ℂ) : retC z = z ↔ z.re = 1 / 2 := by
  rw [Complex.ext_iff]
  constructor
  · rintro ⟨hre, _⟩; exact (retRadial_fixed_iff z.re).mp hre
  · intro h; exact ⟨(retRadial_fixed_iff z.re).mpr h, rfl⟩

/-- **REAL — the expanding and contracting faces share the self-dual fixed locus.** `outC z = z ↔ retC z = z`
(both `↔ Re z = ½`): X_DB and X_BS fix exactly the critical line. The two faces agree on *where* they fix. -/
theorem faces_share_fixed_locus (z : ℂ) : outC z = z ↔ retC z = z := by
  rw [outC_fixed_iff, retC_fixed_iff]

/-! ## §3 — the absorption spectrum is the X_BS spectral face (unimodular ⟺ on-line) -/

/-- The cross-view spectral eigenvalue of a content `z` (the X_BS face): `exp(s(z − ½))`. -/
noncomputable def crossViewEigenvalue (s : ℝ) (z : ℂ) : ℂ := Complex.exp ((s : ℂ) * (z - 1 / 2))

/-- **REAL — the spectral eigenvalue is unimodular ⟺ on the critical line.** `‖exp(s(z−½))‖ = 1 ↔ Re z = ½`
(`s > 0`): the X_BS spectral value is on-circle (a discrete-primordial value) exactly on the line — the same
locus `outC` fixes. -/
theorem crossViewEigenvalue_unimodular_iff (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖crossViewEigenvalue s z‖ = 1 ↔ z.re = 1 / 2 := by
  unfold crossViewEigenvalue
  rw [Complex.norm_exp, Real.exp_eq_one_iff]
  have hre : ((s : ℂ) * (z - 1 / 2)).re = s * (z.re - 1 / 2) := by
    simp [Complex.mul_re, Complex.sub_re]
  rw [hre]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact absurd h1 (ne_of_gt hs)
    · linarith [h2]
  · intro h; rw [h]; ring

/-! ## §4 — the cross-view identity (ζ-free): forcing the two faces to coincide on the content -/

/-- The **native (ζ-free) cross-view identity**: every generated content `z` has its spectral (X_BS)
eigenvalue unimodular (on-circle = discrete-primordial) — the spectral face coincides with the on-circle
face *on the generated content*. Abstract over the generated-content predicate `Generated`; ζ-free. The
shipped `CrossViewIdentityForcesLine.CrossViewIdentity` is the instance `Generated := (ζ(·) = 0)`. -/
def CrossViewIdentityNative (s : ℝ) (Generated : ℂ → Prop) : Prop :=
  ∀ z : ℂ, Generated z → ‖crossViewEigenvalue s z‖ = 1

/-- **REAL — the cross-view identity forces the line (ζ-free conditional).** If the generated content
satisfies the native cross-view identity (its spectral values are on-circle), then it lies on the critical
line. The forcing is `crossViewEigenvalue_unimodular_iff` — no positivity, no Weil, no σ, no ζ. -/
theorem crossViewIdentityNative_forces_line (s : ℝ) (hs : 0 < s) (Generated : ℂ → Prop)
    (h : CrossViewIdentityNative s Generated) :
    ∀ z : ℂ, Generated z → z.re = 1 / 2 :=
  fun z hz => (crossViewEigenvalue_unimodular_iff s hs z).mp (h z hz)

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `out_is_XDB` / `ret_is_XBS` / `crossView_pairs_faces` (out/ret ARE the cross-view
   𝒟 faces — expanding `φ²`/contracting `φ⁻²`, paired by `crossViewMagnitude φ = 1 − φsq⁻¹`);
   `faces_share_fixed_locus` (X_DB and X_BS share the self-dual locus `Re=½`); `crossViewEigenvalue` +
   `crossViewEigenvalue_unimodular_iff` (the X_BS spectral eigenvalue is unimodular ⟺ on-line);
   `CrossViewIdentityNative` + `crossViewIdentityNative_forces_line` (the ζ-free identity forces the line).

2. **What this establishes.** The return flow's out/return ARE the cross-view 𝒟's two faces (X_DB/X_BS); the
   absorption spectrum is the X_BS spectral resonance face; the faces share the self-dual fixed locus; and the
   native (ζ-free) cross-view identity forces the line. The "full spectrum / Selberg sum" is dissolved into
   the cross-view 𝒟 relating the out/return faces — no external sum.

3. **ζ-shadow / no-other (re-graded 2026-06-21; native closure is `native_rh`).** `CrossViewIdentityNative` *holding for the generated content* — that the
   spectral (X_BS) face coincides with the on-circle face ON the content (the two faces coincide there) — is
   the cross-view coupling 𝒟, `≡ RH`, NOT discharged (`CrossViewIdentityForcesLine`). The locus is forced; the
   content-membership is open. The shipped `CrossViewIdentity` (with `ζ(·)=0`) is the ζ-extraction. No
   `riemannZeta` in any theorem here.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms crossView_pairs_faces
#print axioms faces_share_fixed_locus
#print axioms crossViewEigenvalue_unimodular_iff
#print axioms crossViewIdentityNative_forces_line

end RET.Convergence.GPNStrongCrossViewWiring
