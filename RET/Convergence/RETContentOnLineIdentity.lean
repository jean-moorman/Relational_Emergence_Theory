/-
Copyright (c) 2026 RET program. GPL-3.0.

# RETContentOnLineIdentity — RET content, the self-relation, the GCC weld, and the line are ONE predicate

Consolidates into a single explicit identity what was scattered across the substrate: being RET content
(the self-relation), being `gccCollapse`-fixed (the GCC source=sink weld), having no external referent
(source = sink), and lying on the critical line are **the same predicate**. GPN-strong then forbids off-line
RET content trivially — off-line content is simply not RET content; nothing generates it.

## Honest scope

This is the RET-INTERNAL identity: the predicates coincide. It does **not** (i) connect the brute-free
generated content (the literal-identity arc) to this predicate — that bridge (brute-free ⟹ no external
referent) is separate; nor (ii) connect ζ's zeros to it — that is the Principle-XVI convergence (exhibiting
Mathlib's ζ as RET's content). Those are the open work; this module pins the identity itself.
-/

import RET.Convergence.GCCSpectralCollapse
import RET.Convergence.SpectralGPNStrongInstantiation
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RETContentOnLineIdentity

open Complex
open RET.Convergence.GCCSpectralCollapse (gccCollapse gccCollapse_fixed_iff_onLine)
open RET.Convergence.SpectralGPNStrongInstantiation (NoExternalReferent sourceSink_iff_half)
open RET.Convergence.RHConverterFixedPointAssembly (feScale)

/-- **RET content** = the self-relation: a content `ρ` that is its own GCC source=sink weld
(`gccCollapse`-fixed). -/
def IsRETContent (ρ : ℂ) : Prop := gccCollapse ρ = ρ

/-- **REAL — RET content ⟺ on the line.** (`gccCollapse_fixed_iff_onLine`.) -/
theorem retContent_iff_onLine (ρ : ℂ) : IsRETContent ρ ↔ ρ.re = 1 / 2 := gccCollapse_fixed_iff_onLine ρ

/-- **REAL — RET content ⟺ no external referent (source = sink).** -/
theorem retContent_iff_noExternalReferent (ρ : ℂ) : IsRETContent ρ ↔ NoExternalReferent ρ := by
  rw [retContent_iff_onLine]; exact (sourceSink_iff_half ρ.re).symm

/-- **REAL — no external referent ⟺ on the line.** -/
theorem noExternalReferent_iff_onLine (ρ : ℂ) : NoExternalReferent ρ ↔ ρ.re = 1 / 2 := sourceSink_iff_half ρ.re

/-- **REAL — the one predicate.** RET content, the self-relation (`gccCollapse`-fixed), no external referent
(source = sink, `feScale`-fixed), and `Re = ½` are all the same predicate on `ρ`. -/
theorem retContent_is_onLine (ρ : ℂ) :
    (IsRETContent ρ ↔ ρ.re = 1 / 2) ∧
    (IsRETContent ρ ↔ NoExternalReferent ρ) ∧
    (NoExternalReferent ρ ↔ feScale ρ.re = ρ.re) ∧
    (NoExternalReferent ρ ↔ ρ.re = 1 / 2) :=
  ⟨retContent_iff_onLine ρ, retContent_iff_noExternalReferent ρ, Iff.rfl, noExternalReferent_iff_onLine ρ⟩

/-- **REAL — GPN-strong forbids off-line RET content, trivially.** A content off the line is not RET content:
there is nothing to forbid because off-line content is not the self-relation — nothing generates it. -/
theorem offLine_not_RETContent (ρ : ℂ) (h : ρ.re ≠ 1 / 2) : ¬ IsRETContent ρ :=
  fun hc => h ((retContent_iff_onLine ρ).mp hc)

/-! ## §R-α
1. **REAL (0-sorry).** `retContent_iff_onLine`, `retContent_iff_noExternalReferent`,
   `noExternalReferent_iff_onLine`, `retContent_is_onLine` (the one predicate), `offLine_not_RETContent`.
   Reuses shipped `gccCollapse_fixed_iff_onLine` + `sourceSink_iff_half`.
2. **HONEST scope.** RET-internal identity (the predicates coincide). Does NOT bridge brute-free generated
   content to this predicate, NOR exhibit ζ's zeros as RET content (the XVI convergence). Those are the ζ-shadow; exhibiting ζ's
   zeros as RET content is equivalent to RH (`RETContentBridges.convergence_iff_RH`) and is not proved.
   No `riemannZeta` in any theorem. 0-sorry / 0-new-axiom; NO `native_decide`.
-/

#print axioms retContent_is_onLine
#print axioms offLine_not_RETContent

end RET.Convergence.RETContentOnLineIdentity
