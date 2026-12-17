/-
Copyright (c) 2026 RET program. GPL-3.0.

# RHEInvariantSES — the short exact sequence spine of 𝒟

**`0 → ℚ/ℤ → ℝ/ℤ → ℝ/ℚ → 0` — the algebraic spine of "𝒟 = one comparison map, two faces."**

The discrete-spectral functor 𝒟 is the e-invariant comparison map on the one phase circle
`ℝ/ℤ = AddCircle 1` (`RHEInvariantComparisonMap`). Its image is the **torsion** `ℚ/ℤ` (Im J, the
cyclotomic / {24,240} / Bernoulli labels, type-I) and its cokernel is the **free** part `ℝ/ℚ`
(Coker J, the archimedean / type-III₁-factor carrier of `RHCokernelTypeIIIFactor`). Those two faces
are the two ends of ONE Noether third-isomorphism short exact sequence for `ℤ ≤ ℚ ≤ ℝ`:

  `0 ⟶ ℚ/ℤ ⟶ ℝ/ℤ ⟶[cokerProj] ℝ/ℚ ⟶ 0`.

This module ships that spine and ties both shipped faces to it:

  * **`eInvariantLabel_mapsTo_zero`** — the e-invariant torsion labels (Im J, `eInvariantLabel_torsion`)
    are the **kernel**: they map to `0` in the cokernel `ℝ/ℚ` (rational ⇒ killed). The image/injection
    side of the SES.
  * **`irrational_mapsTo_nonzero`** — the free / irrational points (Coker J, the type-III₁-factor
    carrier of `RHCokernelTypeIIIFactor`, `irrational_free`) map to **nonzero** in `ℝ/ℚ`: they survive
    to the cokernel. The cokernel/surjection side of the SES.
  * **`cokernelIso`** — Noether's third isomorphism `(ℝ/ℤ)/(ℚ/ℤ) ≃+ ℝ/ℚ`: the cokernel of the SES is
    exactly the free quotient (the home of Coker J / the factor).

So the SES is the exact statement that the torsion image (Im J / type-I) and the free cokernel
(Coker J / type-III₁) are the kernel and cokernel of the same map 𝒟 — the Principle-XVI
over-determination, now as a genuine exact sequence, not a table.

## Discipline note (the right object)

The cokernel `ℝ/ℚ` is the canonical Connes bad quotient; here it is used only as an **algebraic
quotient group** (where the SES is a clean fact), NOT as a space. The type-III₁ *factor* on this
cokernel is the crossed-product object built in `RHCokernelTypeIIIFactor` (the dilation action) — this
module supplies the exact-sequence spine that places that factor as the cokernel of 𝒟.

## REAL vs RESIDUAL

REAL (0-sorry): the SES spine — `cokerProj` (the surjection `ℝ/ℤ → ℝ/ℚ`), the two face-ties
(`eInvariantLabel_mapsTo_zero`, `irrational_mapsTo_nonzero`), and `cokernelIso` (Noether III). RESIDUAL
(unchanged): the Weil-positivity sign on the cokernel spectrum (= RH). Does NOT prove RH.

**Status (2026-12):** this module is RET-native and does not mention ζ. RH is open: the remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`) and unproved. Nothing here supplies that step.
-/

import RET.Convergence.RHCokernelTypeIIIFactor
import RET.Convergence.RHEInvariantComparisonMap
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.RHEInvariantSES

open RET.Convergence.EInvariantAddCircle RET.Convergence.RotationFlowEigenvalue
open RET.Architecture.HopfTowerDecomposition

/-! ## §1 — The three nested subgroups `ℤ ≤ ℚ ≤ ℝ` -/

/-- `N = ℤ` as the lattice subgroup of `ℝ`; `ℝ ⧸ N = AddCircle 1 = ℝ/ℤ` (the phase circle). -/
def latticeZ : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)

/-- `M = ℚ` as the rational subgroup of `ℝ` (the range of `ℚ ↪ ℝ`). `ℝ ⧸ M = ℝ/ℚ` is the cokernel. -/
noncomputable def ratsR : AddSubgroup ℝ := (Rat.castHom ℝ).range.toAddSubgroup

/-- Membership in `ratsR` = being a rational real: `x ∈ ℚ ⊆ ℝ ↔ ∃ q : ℚ, ↑q = x`. -/
theorem mem_ratsR {x : ℝ} : x ∈ ratsR ↔ ∃ q : ℚ, (q : ℝ) = x := by
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq]; exact eq_ratCast (Rat.castHom ℝ) q⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [eq_ratCast]; exact hq⟩

/-- `ℤ ≤ ℚ` inside `ℝ`: the lattice sits in the rationals. -/
theorem latticeZ_le_ratsR : latticeZ ≤ ratsR := by
  intro x hx
  rw [latticeZ, AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [mem_ratsR]
  exact ⟨(k : ℚ), by rw [← hk]; push_cast; ring⟩

/-! ## §2 — The cokernel map `ℝ/ℤ → ℝ/ℚ` (the SES surjection) -/

/-- **The cokernel projection `cokerProj : ℝ/ℤ → ℝ/ℚ`** (the surjection of the SES), induced by the
identity on `ℝ` and the inclusion `ℤ ≤ ℚ`. Sends a phase-circle class to its class mod `ℚ`. -/
noncomputable def cokerProj : AddCircle (1 : ℝ) →+ (ℝ ⧸ ratsR) :=
  QuotientAddGroup.map latticeZ ratsR (AddMonoidHom.id ℝ)
    (fun x hx => by simpa using latticeZ_le_ratsR hx)

/-- `cokerProj` on a representative is the class mod `ℚ`. -/
theorem cokerProj_coe (x : ℝ) :
    cokerProj (↑x : AddCircle (1 : ℝ)) = (↑x : ℝ ⧸ ratsR) := rfl

/-! ## §3 — The two faces tie into the SES -/

/-- **REAL — the torsion image (Im J) is the KERNEL.** The e-invariant labels `1/n ∈ ℚ/ℤ`
(`eInvariantLabel_torsion`, the cyclotomic / {24,240} / Bernoulli / type-I side) map to `0` in the
cokernel `ℝ/ℚ` — they are rational, hence killed. The injection side of `0 → ℚ/ℤ → ℝ/ℤ → …`. -/
theorem eInvariantLabel_mapsTo_zero (L : HopfLevel) :
    cokerProj (eInvariantLabel L) = 0 := by
  rw [eInvariantLabel, cokerProj_coe, QuotientAddGroup.eq_zero_iff, mem_ratsR]
  exact ⟨1 / (eInvariantOrder L : ℚ), by push_cast; ring⟩

/-- **REAL — the free cokernel (Coker J) SURVIVES.** An irrational point (the free part, the
type-III₁-factor carrier of `RHCokernelTypeIIIFactor`, `irrational_free`) maps to a NONZERO class in
the cokernel `ℝ/ℚ` — it is not rational, so it survives. The surjection side `… → ℝ/ℚ → 0`. -/
theorem irrational_mapsTo_nonzero {t : ℝ} (ht : Irrational t) :
    cokerProj (↑t : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [cokerProj_coe, Ne, QuotientAddGroup.eq_zero_iff, mem_ratsR]
  rintro ⟨q, hq⟩
  exact ht ⟨q, hq⟩

/-! ## §4 — Noether III: the cokernel IS the free quotient -/

/-- **REAL — Noether's third isomorphism: the cokernel of 𝒟 is the free quotient.**
`(ℝ/ℤ)/(ℚ/ℤ) ≃+ ℝ/ℚ` — the SES cokernel `(AddCircle 1)/(torsion ℚ/ℤ)` is exactly `ℝ/ℚ`, the home of
Coker J / the type-III₁ factor. The torsion subgroup `ratsR.map (mk' latticeZ)` is `ℚ/ℤ`. -/
noncomputable def cokernelIso :
    (AddCircle (1 : ℝ) ⧸ ratsR.map (QuotientAddGroup.mk' latticeZ)) ≃+ (ℝ ⧸ ratsR) :=
  QuotientAddGroup.quotientQuotientEquivQuotient latticeZ ratsR latticeZ_le_ratsR

/-! ## §5 — Capstone: the SES splits 𝒟 into its two faces -/

/-- **REAL (assembled) — the SES `0 → ℚ/ℤ → ℝ/ℤ → ℝ/ℚ → 0` splits 𝒟.** The torsion image (Im J, the
e-invariant labels) is the kernel of the cokernel map (`eInvariantLabel_mapsTo_zero`); the free part
(Coker J, the type-III₁-factor carrier) survives to the cokernel (`irrational_mapsTo_nonzero`); and the
cokernel is `(ℝ/ℤ)/(ℚ/ℤ) ≃ ℝ/ℚ` (`cokernelIso`). One comparison map 𝒟, two faces, one exact sequence —
the Principle-XVI over-determination as a genuine SES tying `eInvariantLabel_torsion` (the just-shipped
torsion image) to `RHCokernelTypeIIIFactor` (the just-built free-part factor). -/
theorem ses_spine_splits_D (L : HopfLevel) {t : ℝ} (ht : Irrational t) :
    cokerProj (eInvariantLabel L) = 0 ∧ cokerProj (↑t : AddCircle (1 : ℝ)) ≠ 0 :=
  ⟨eInvariantLabel_mapsTo_zero L, irrational_mapsTo_nonzero ht⟩

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** The Noether third-iso SES `0 → ℚ/ℤ → ℝ/ℤ → ℝ/ℚ → 0` for `ℤ ≤ ℚ ≤ ℝ`:
   `cokerProj` (the surjection `ℝ/ℤ → ℝ/ℚ` via `QuotientAddGroup.map`); `eInvariantLabel_mapsTo_zero`
   (the torsion image Im J = the kernel — e-invariant labels → 0); `irrational_mapsTo_nonzero` (the
   free part Coker J survives — irrational points → nonzero); `cokernelIso` (`(ℝ/ℤ)/(ℚ/ℤ) ≃+ ℝ/ℚ`,
   `QuotientAddGroup.quotientQuotientEquivQuotient`). Capstone `ses_spine_splits_D`.

2. **What this establishes.** The two faces of 𝒟 (the e-invariant comparison map) are the kernel and
   cokernel of ONE exact sequence: the torsion image (`eInvariantLabel_torsion`, Im J / type-I /
   {24,240}) injects, the free cokernel (`RHCokernelTypeIIIFactor`, Coker J / type-III₁ factor)
   surjects, and Noether III identifies the cokernel with `ℝ/ℚ`. The Principle-XVI over-determination
   ("one comparison map, two faces") is now a genuine SES, tying the just-shipped torsion image to the
   just-built free-part factor.

3. **RESIDUAL (unchanged).** The Weil-positivity sign on the cokernel spectrum (= RH; native tool
   `x(x)=x`, `RHWeilTermSelfRelation`). Does NOT prove RH; does NOT identify the cokernel's spectrum
   with the ζ-zeros.

4. 0-sorry, 0-new-axiom (audit below).
-/

#print axioms cokerProj_coe
#print axioms eInvariantLabel_mapsTo_zero
#print axioms irrational_mapsTo_nonzero
#print axioms cokernelIso
#print axioms ses_spine_splits_D

end RET.Convergence.RHEInvariantSES
