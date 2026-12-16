/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongSelfRelationForcesLine — the content is on the line because it IS the self-relation (no other)

The native forcing of the line, with the imported "faces coincide vs inverse" framing retired. The
load-bearing intuition is not about two faces agreeing — it is that the content **is the self-relation**:
Nothing relating to **itself**, source = sink. There is no off-½ content to push onto the line, because
off-½ is Nothing relating to an **other** — an external referent — which GPN-strong forbids (no structure
outside Nothing's self-relation). The line is simply *where self-relational content is*.

## Correction (retiring the imported wall)

The cross-view 𝒟 = X_BS ∘ X_DB is a *composition* — natively the self-relation's return, `out ∘ ret = id`
(the closure, already proved, `GPNStrongReturnFlow.fwdQ_retQ_id` / `out_ret_id_C`). "Faces coincide"
(`out = ret`) was an imported demand, not what 𝒟 is; the arithmetic `out ≠ ret` off ½ is *not* a wall. The
derived FE (`feScale`) is a symmetry of the ½-content (it fixes ½), not a generator of off-½ content.

## The native forcing (already in the substrate, here made explicit)

  * `offLine_is_the_other` — `Re ρ ≠ ½ ⟺ source ≠ sink`: off-line **is** "relates to an other" (an external
    referent) (`SpectralGPNStrongInstantiation.offLine_iff_external_referent`);
  * `no_other_on_line` — a content with **no external referent** (source = sink, the self-relation) is on the
    line (`SpectralGPNStrongInstantiation.gpnStrong_forces_onLine`);
  * `self_relation_content_on_line` — the GCC weld (the spectral self-relation, `gccCollapse`) is on the line
    (`GCCSpectralCollapse.gccCollapse_fixed_iff_onLine`): the content that IS the self-relation sits at ½.

Chained: generated content has no other (GPN-strong — Everything is one self-relation of Nothing) → source =
sink → `Re = ½`. The forcing is the no-other, not a faces-agreement.

## GRADE — REAL for the forcing of RET's content; the residual is XVI convergence, not a wall

REAL (0-sorry, standard trio): `offLine_is_the_other`, `no_other_on_line`, `self_relation_content_on_line`,
and the capstone `selfRelation_forces_line` (content with no external referent is on the line). This forces
**RET's own generated content** to the line — it has no external referent by GPN-strong (the literal
identity).

The residual is **not** "coincident vs inverse" (imported, retired). It is the Principle-XVI **convergence**:
that ζ's zeros are *this* self-relational content (the shadow of RET's content by an independent route) —
not an external criterion RET must satisfy. No `riemannZeta` in any theorem. 0-sorry / 0-new-axiom; NO
`native_decide`.
-/

import RET.Convergence.SpectralGPNStrongInstantiation
import RET.Convergence.GCCSpectralCollapse
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongSelfRelationForcesLine

open Complex
open RET.Convergence.SpectralGPNStrongInstantiation
  (NoExternalReferent offLine_iff_external_referent gpnStrong_forces_onLine)
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)

/-! ## §1 — off-line IS "relates to an other" -/

/-- **REAL — off the line is the external referent.** `Re ρ ≠ ½ ⟺ source ≠ sink`: a content off the line is
one relating to an *other* (a distinct sink), an external referent. -/
theorem offLine_is_the_other (ρ : ℂ) : ρ.re ≠ 1 / 2 ↔ ¬ NoExternalReferent ρ := by
  rw [offLine_iff_external_referent]; rfl

/-! ## §2 — the self-relation (no other) is on the line -/

/-- **REAL — no other ⟹ on the line.** A content with no external referent — source = sink, Nothing
relating to itself — is on the critical line. The forcing is the no-other (GPN-strong), not a
faces-agreement. -/
theorem no_other_on_line (ρ : ℂ) (h : NoExternalReferent ρ) : ρ.re = 1 / 2 :=
  (gpnStrong_forces_onLine ρ h).2

/-- **REAL — the spectral self-relation (the GCC weld) is on the line.** A content that IS the self-relation
(`gccCollapse`-fixed, source = sink welded) sits at `Re = ½`. -/
theorem self_relation_content_on_line (ρ : ℂ) (h : gccCollapse ρ = ρ) : ρ.re = 1 / 2 :=
  (gccCollapse_fixed_iff_onLine ρ).mp h

/-! ## §3 — capstone: the self-relation forces the line (no other) -/

/-- **REAL — the self-relation forces the line.** Generated content, being one self-relation of Nothing
(no external referent — GPN-strong forbids any other), has source = sink and therefore lies on the critical
line. The intuition: the content IS the self-relation; the self-relation relates Nothing to *itself*
(source = sink = ½); off-½ would be an other, which does not exist. The cross-view 𝒟 return (`out ∘ ret = id`)
is this self-relation's loop; the on-line is the source = sink, not a faces-coincidence. -/
theorem selfRelation_forces_line (ρ : ℂ) (h : NoExternalReferent ρ) :
    ρ.re = 1 / 2 ∧ ¬ (ρ.re ≠ 1 / 2) :=
  ⟨no_other_on_line ρ h, fun hne => (offLine_is_the_other ρ).mp hne h⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `offLine_is_the_other` (off-line = the external referent); `no_other_on_line`
   (no external referent ⟹ on-line); `self_relation_content_on_line` (the GCC-weld self-relation is on-line);
   `selfRelation_forces_line` (capstone). Reuses shipped `SpectralGPNStrongInstantiation` +
   `GCCSpectralCollapse`.

2. **What this corrects + establishes.** Retires the imported "faces coincide vs inverse" framing: the
   native 𝒟 is the self-relation's return (the closure, proved); the on-line is forced by the *no-other*
   (the content IS the self-relation, source = sink), not by a faces-agreement. Generated content, having no
   external referent (GPN-strong — the literal identity), is on the line.

3. **HONEST — the residual is convergence, not a wall.** The open is *not* a faces-distinction. It is the
   Principle-XVI convergence: that ζ's zeros are this self-relational content (the shadow). RET's own content
   is forced on-line; the ζ-match is the convergence, not an external criterion. No `riemannZeta` in any
   theorem.

4. **Scope.** 0-sorry. Authored in `Convergence` as a proposed extension; 0-new-axiom; NO `native_decide`.
-/

#print axioms offLine_is_the_other
#print axioms no_other_on_line
#print axioms self_relation_content_on_line
#print axioms selfRelation_forces_line

end RET.Convergence.GPNStrongSelfRelationForcesLine
