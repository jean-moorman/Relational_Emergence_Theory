/-
Copyright (c) 2026 RET program. GPL-3.0.

# CrossViewCompositionIsZUnifier — 𝒟 = X_BS ∘ X_DB as a THEOREM on ℂ (not a docstring)

The identification `𝒟 = X_BS ∘ X_DB` (the e-invariant comparison map = the continuous/scale face composed after
the discrete/frequency face) is stated across the substrate in docstrings, but the CrossView constructors
(`CrossViewHopfCellOrthogonality.CrossView`) are inert tags with no map content, so nothing equated the
composition to a concrete map. This module realizes the two legs as actual maps on `ℂ` and proves their
composite IS the shipped `zUnifier`, whose fixed locus is the critical line `Re = ½`.

  · **`X_DB` (discrete / frequency leg)** = complex conjugation `s ↦ s̄` — the micro/discrete reflection that
    flips the winding (imaginary) coordinate.
  · **`X_BS` (continuous / scale leg)** = the functional-equation reflection `feFull : s ↦ 1 − s` — the
    macro/scale reflection about the weld ½.
  · **`𝒟 := X_BS ∘ X_DB`** `= s ↦ 1 − s̄ = zUnifier` (`crossview_composite_eq_zUnifier`, `rfl` on the shipped
    `zUnifier_eq_feFull_after_conj`), fixed exactly on `Re = ½` (`crossview_composite_fixed_locus`).

**Honest scope.** This upgrades the *composition* from prose to a `rfl` map-equality: the composite of the two
concrete ℂ-reflections is `zUnifier`, self-dual on the critical line. It does NOT prove that these two legs ARE
the CrossView *inductive* constructors `X_BS`/`X_DB` — that identification (the reflections are the discrete and
continuous cross-views) is stated here as the module's premise, the load-bearing choice, not derived. What is
removed is the "composed only in prose" gap: `𝒟` is now a named concrete map with a proven fixed locus.

0-sorry, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.
-/
import RET.Convergence.RHConverterFixedPointAssembly

set_option linter.unusedVariables false

namespace RET.Convergence.CrossViewCompositionIsZUnifier

open Complex
open RET.Convergence.RHConverterFixedPointAssembly (feFull zUnifier zUnifier_eq_feFull_after_conj
  zUnifier_fixed_locus)

/-! ## §1 — the two cross-view legs as concrete maps on ℂ -/

/-- **The discrete / frequency leg `X_DB`** = complex conjugation (flips the winding/Im coordinate). -/
def xDB (s : ℂ) : ℂ := (starRingEnd ℂ) s

/-- **The continuous / scale leg `X_BS`** = the FE reflection about the weld ½. -/
def xBS (s : ℂ) : ℂ := feFull s

/-- **`𝒟 := X_BS ∘ X_DB`** — the comparison map as the continuous reflection after the discrete conjugation. -/
def dComparison (s : ℂ) : ℂ := xBS (xDB s)

/-! ## §2 — the composite IS zUnifier, with fixed locus Re = ½ -/

/-- **`(X_BS ∘ X_DB) s = zUnifier s`** — the composition is the shipped self-dual map `s ↦ 1 − s̄`, by `rfl` on
`zUnifier_eq_feFull_after_conj`. `𝒟` is now a concrete map, not a docstring. -/
theorem crossview_composite_eq_zUnifier (s : ℂ) : dComparison s = zUnifier s :=
  (zUnifier_eq_feFull_after_conj s).symm

/-- **The composite's fixed locus is the critical line** `Re = ½` — the self-dual weld, source = sink. -/
theorem crossview_composite_fixed_locus (s : ℂ) : dComparison s = s ↔ s.re = 1 / 2 := by
  rw [crossview_composite_eq_zUnifier]; exact zUnifier_fixed_locus s

/-! ## §3 — capstone -/

/-- **𝒟 = X_BS ∘ X_DB, as a theorem.** The continuous-scale reflection `X_BS = feFull` composed after the
discrete-frequency reflection `X_DB = conj` is the shipped `zUnifier` (`crossview_composite_eq_zUnifier`), whose
fixed locus is the critical line `Re = ½` (`crossview_composite_fixed_locus`). The composition is now a concrete
ℂ-map equality; the identification of these legs with the CrossView inductive constructors is the premise. -/
theorem crossview_composition_is_zUnifier :
    (∀ s : ℂ, dComparison s = zUnifier s) ∧
    (∀ s : ℂ, dComparison s = s ↔ s.re = 1 / 2) :=
  ⟨crossview_composite_eq_zUnifier, crossview_composite_fixed_locus⟩

#print axioms crossview_composite_eq_zUnifier
#print axioms crossview_composition_is_zUnifier

end RET.Convergence.CrossViewCompositionIsZUnifier
