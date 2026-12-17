/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongCrossViewForcing — the cross-view identity 𝒟, reduced to its sharpest native form

Forcing 𝒟 — the coincidence of the expanding (out/X_DB) and contracting (ret/X_BS) faces on the generated
content — *is* forcing RH. This module does **not** discharge it (that would be fabricating a closure). It
does the honest maximum: it reduces 𝒟 to its sharpest native form, proves the conditional forcing, and
localizes the irreducible open **precisely** — showing exactly what the proven machinery gives and what it
does not.

## The sharpest native form: 𝒟 ⟺ on the line

`faces_coincide_iff` — the two 𝒟 faces **coincide** (`outC z = retC z`, the expanding and contracting views
give the *same value*) **iff** `Re z = ½`. Because `φ² ≠ φ⁻²`, the expanding and contracting scalings agree
only at the self-dual fixed point. So the cross-view identity at a content is *definitionally* the on-line
condition — not RH-equivalent via some external symmetry, but the same native condition.

## The precise gap (why it is not forced — demonstrated, not declared)

The proven machinery gives the faces **inverse**, not **coincident**:
  * `out_ret_id_C` (shipped) — `outC ∘ retC = id` *everywhere*: the faces are mutual inverses (the closure);
  * `faces_coincide_iff` — `outC z = retC z` *only on the line*.

The literal identity ("Everything is one self-relation of Nothing") and brute-freeness give the faces being
*inverse* (one object, out∘ret = id), which is consistent with off-½ content (where out expands and ret
contracts the defect, as mutual inverses). They do **not** give the faces being *coincident* (out = ret),
which holds only at `Re = ½`. So `cross_view_forcing_conditional` is genuine but its antecedent
(`facesCoincide`) is exactly the undischarged 𝒟 — the irreducible content-membership.

This is not a wall declared but a gap exhibited: faces-inverse (proven, everywhere) ≠ faces-coincident
(⟺ on-line). The functional-equation symmetry pairs `ρ ↔ 1−ρ` (a *derived* reflection) and is consistent
with off-½ pairs; forcing coincidence is the residual, and it is RET's own out/ret coinciding — a native
condition (no-other / ζ-shadow; equivalent to RH over ζ, open), ζ-free.

## GRADE — REAL for the sharpening + conditional; 𝒟 (faces coincide on content) is the EXPLICIT open

REAL (0-sorry, standard trio): `faces_coincide_iff` (𝒟 ⟺ on-line, the sharpest native form),
`cross_view_forcing_conditional` (𝒟 forces the line), `faces_inverse_everywhere` (the proven machinery gives
faces-inverse). OPEN (demonstrated, not declared): `FacesCoincide` *holding for the generated content* — the
cross-view coupling 𝒟 ≡ RH, not discharged. No `riemannZeta` in any theorem. 0-sorry / 0-new-axiom; NO
`native_decide`.
-/

import RET.Convergence.GPNStrongSpectralReturnRealization
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongCrossViewForcing

open Complex
open RET.Convergence.GPNStrongSpectralReturnRealization
  (φsq one_lt_φsq outRadial retRadial outC retC out_ret_id_C)

/-! ## §1 — the expanding and contracting scalings are distinct -/

/-- **REAL — `φ² ≠ φ⁻²`.** The expanding (out, X_DB) and contracting (ret, X_BS) scalings are distinct: the
faces genuinely differ off the fixed point. -/
theorem φsq_ne_inv : φsq ≠ φsq⁻¹ := by
  have h1 : 1 < φsq := one_lt_φsq
  have h2 : φsq⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact one_lt_φsq
  linarith

/-! ## §2 — the sharpest native form of 𝒟: the faces COINCIDE ⟺ on the line -/

/-- **REAL — the cross-view identity 𝒟 is the on-line condition.** `outC z = retC z ↔ Re z = ½`: the
expanding and contracting faces give the *same value* exactly on the critical line (because `φ² ≠ φ⁻²`). The
cross-view identity at a content IS, natively, membership of the line — not RH-equivalent via an external
symmetry, the same condition. -/
theorem faces_coincide_iff (z : ℂ) : outC z = retC z ↔ z.re = 1 / 2 := by
  rw [Complex.ext_iff]
  constructor
  · rintro ⟨hre, _⟩
    have hre' : outRadial z.re = retRadial z.re := hre
    unfold outRadial retRadial at hre'
    have h2 : (φsq - φsq⁻¹) * (z.re - 1 / 2) = 0 := by linear_combination hre'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by linarith [h3] : φsq = φsq⁻¹) φsq_ne_inv
    · linarith [h3]
  · intro h
    refine ⟨?_, rfl⟩
    show outRadial z.re = retRadial z.re
    unfold outRadial retRadial; rw [h]; ring

/-- The native (ζ-free) cross-view identity at a content: the expanding and contracting faces coincide. -/
def FacesCoincide (z : ℂ) : Prop := outC z = retC z

/-- **REAL — 𝒟 forces the line (the conditional).** If the cross-view faces coincide on a content, it is on
the critical line. Immediate from `faces_coincide_iff`. The antecedent `FacesCoincide` is the undischarged
cross-view coupling 𝒟. -/
theorem cross_view_forcing_conditional (z : ℂ) (h : FacesCoincide z) : z.re = 1 / 2 :=
  (faces_coincide_iff z).mp h

/-! ## §3 — the precise gap: the machinery gives faces-INVERSE, not faces-COINCIDENT -/

/-- **REAL — the proven machinery gives the faces INVERSE (everywhere).** `outC (retC z) = z` for all `z`:
out and ret are mutual inverses (the literal-identity closure), consistent with off-½ content. This is
*weaker* than coincidence (`outC z = retC z`, which holds only on the line) — the precise gap. -/
theorem faces_inverse_everywhere (z : ℂ) : outC (retC z) = z := out_ret_id_C z

/-- **The honest localization (a Prop bundling the gap).** Everywhere: the faces are inverse
(`faces_inverse_everywhere`). On the line and only there: the faces coincide (`faces_coincide_iff`). The
open is whether the generated content has coincident faces — not given by the inverse (closure) property. -/
theorem inverse_vs_coincident (z : ℂ) :
    (outC (retC z) = z) ∧ (outC z = retC z ↔ z.re = 1 / 2) :=
  ⟨faces_inverse_everywhere z, faces_coincide_iff z⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `φsq_ne_inv` (`φ² ≠ φ⁻²`); `faces_coincide_iff` (the cross-view identity 𝒟 ⟺
   `Re z = ½`, the sharpest native form); `FacesCoincide` + `cross_view_forcing_conditional` (𝒟 forces the
   line); `faces_inverse_everywhere` (the machinery gives faces-inverse `out∘ret = id`);
   `inverse_vs_coincident` (the precise gap bundled).

2. **What this establishes.** 𝒟 is reduced to its sharpest native form: the coincidence of the expanding/
   contracting faces is *definitionally* the on-line condition (`φ² ≠ φ⁻²`). The forcing is genuine but
   conditional on `FacesCoincide`.

3. **HONEST — the open, demonstrated not declared.** The proven literal-identity machinery gives the faces
   *inverse* (`out∘ret = id`, everywhere — consistent with off-½), NOT *coincident* (`out = ret`, only
   on-line). Forcing coincidence on the generated content is the cross-view coupling 𝒟, `≡ RH`, NOT
   discharged. The FE reflection `ρ ↔ 1−ρ` is a *derived* symmetry consistent with off-½ pairs; the residual
   is RET's own out/ret coinciding — native, ζ-free, no-other / ζ-shadow (open; the weld theorem `selfRelation_on_weld` does not supply it). No `riemannZeta` in any theorem.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms faces_coincide_iff
#print axioms cross_view_forcing_conditional
#print axioms faces_inverse_everywhere
#print axioms inverse_vs_coincident

end RET.Convergence.GPNStrongCrossViewForcing
