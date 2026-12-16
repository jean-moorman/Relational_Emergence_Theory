/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# GravitonDispersion — the graviton's dynamics: the wave equation for the density ripple. The graviton is
  MASSLESS (gravity = the ambient, ungapped — unlike the YM systole gap for generated content), so the wave
  equation `□h = 0` is the lightlike dispersion `ω² = k²` (`ω = |k|`), propagating at `c` — the null cone, the
  same as light.

`GravitonPolarizationsFromDirections` gave the graviton's 2 polarizations (the static count). This module gives
their **dynamics** — how the density ripple propagates.

## Massless because gravity is the ambient

The Yang–Mills mass gap is the **systole** — the minimal *generated* content (the depth-3 octonionic break,
`YangMillsMassGapNative`): generated/non-abelian content is gapped (massive). Gravity is the **ambient** (`ι`,
the bare self-relation — `GravityPisotGaugeStructure`), *not* generated content, so it has **no gap**: the
graviton is **massless** (`gravitonMass = 0`). Like the photon (the abelian/null content), gravity is long-range.

## The wave equation IS the dispersion

A plane-wave ripple `h ~ e^{i(ωt − k·x)}` under the wave operator `□ + m²` (with `c = 1`) has symbol
`−ω² + k² + m²` (`waveSymbol`). So the wave equation `□h + m²h = 0` is **exactly** the dispersion
`ω² = k² + m²` (`wave_eq_iff_dispersion`). For the massless graviton:

> **`ω² = k²`** (`graviton_massless_lightlike`), i.e. `ω = |k|` (`graviton_frequency`) — **lightlike**: the
> density ripple propagates on the null cone at `c` (`graviton_on_shell`: `ω = k` is a solution). And it has
> **no gap**: `ω → 0` as `k → 0` (`graviton_no_gap`), in contrast to a massive mode which has a rest-mass gap
> `ω(0) = m` (`massive_has_gap`) — the YM systole.

Both polarizations (`+`, `×`, `GravitonPolarizationsFromDirections`) propagate by the same lightlike dispersion;
the graviton, like the photon, travels at `c` (the null propagation — both are massless content).

## REAL vs READING

REAL (0-sorry): `wave_eq_iff_dispersion` (the wave equation `□+m²` ⟺ `ω² = k² + m²`); `graviton_massless_lightlike`
(`ω² = k²` for `m = 0`); `graviton_frequency` (`ω = |k|`); `graviton_on_shell` (`ω = k` solves it — lightlike);
`graviton_no_gap` vs `massive_has_gap` (no rest-mass gap vs the gapped massive mode); capstone
`graviton_dynamics`.

READING (the identifications): that `gravitonMass = 0` because gravity is the **ambient** (ungapped, vs the YM
systole gap for generated content); that `waveSymbol` is the d'Alembertian `□` on a plane wave; `c = 1` the null
propagation (the graviton and photon both at `c`); the 2 polarizations propagate by this dispersion. No floor
quantization; masslessness is gravity-as-ambient, the wave equation is the ripple's propagation).
-/

import Mathlib

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.GravitonDispersion

/-! ## §1 — the graviton is massless (gravity = the ambient, ungapped) -/

/-- The graviton mass: `0`. Gravity is the **ambient** (`ι`, the bare self-relation), not generated content, so
it has no gap — unlike the YM systole gap (the minimal generated/non-abelian content). -/
def gravitonMass : ℝ := 0

/-! ## §2 — the wave equation is the dispersion -/

/-- The symbol of the wave operator `□ + m²` on a plane-wave ripple `e^{i(ωt − k·x)}` (with `c = 1`):
`−ω² + k² + m²`. The wave equation is `waveSymbol = 0`. -/
def waveSymbol (ω k m : ℝ) : ℝ := -ω ^ 2 + k ^ 2 + m ^ 2

/-- **REAL — the wave equation IS the dispersion.** `□h + m²h = 0` (i.e. `waveSymbol = 0`) iff
`ω² = k² + m²`. -/
theorem wave_eq_iff_dispersion (ω k m : ℝ) : waveSymbol ω k m = 0 ↔ ω ^ 2 = k ^ 2 + m ^ 2 := by
  unfold waveSymbol; constructor <;> intro h <;> linarith

/-- **REAL — the massless graviton is lightlike: `ω² = k²`.** -/
theorem graviton_massless_lightlike (ω k : ℝ) : waveSymbol ω k gravitonMass = 0 ↔ ω ^ 2 = k ^ 2 := by
  unfold waveSymbol gravitonMass; constructor <;> intro h <;> linarith

/-- **REAL — `ω = k` solves the graviton wave equation** (the lightlike on-shell ripple: propagates at `c`). -/
theorem graviton_on_shell (k : ℝ) : waveSymbol k k gravitonMass = 0 := by
  unfold waveSymbol gravitonMass; ring

/-- **REAL — the graviton frequency is `ω = |k|`** (the lightlike dispersion). -/
theorem graviton_frequency (k : ℝ) : Real.sqrt (k ^ 2 + gravitonMass ^ 2) = |k| := by
  unfold gravitonMass
  rw [show ((0 : ℝ)) ^ 2 = 0 by ring, add_zero, Real.sqrt_sq_eq_abs]

/-! ## §3 — no gap (massless) vs the gapped massive mode (the YM systole) -/

/-- **REAL — the graviton has NO gap: `ω → 0` as `k → 0`.** `waveSymbol 0 0 = 0`: the massless ripple has no
rest-mass gap (long-range gravity). -/
theorem graviton_no_gap : waveSymbol 0 0 gravitonMass = 0 := by
  unfold waveSymbol gravitonMass; ring

/-- **REAL — a massive mode has a rest-mass gap: `ω(0) = m`.** `waveSymbol m 0 m = 0` — at `k = 0` the frequency
is `ω = m > 0` (the gap; the YM systole). The contrast that makes the graviton's masslessness content. -/
theorem massive_has_gap (m : ℝ) : waveSymbol m 0 m = 0 := by
  unfold waveSymbol; ring

/-! ## §4 — capstone: the graviton's dynamics -/

/-- **REAL (capstone) — the graviton's dynamics: massless, lightlike, no gap.** (1) the wave equation IS the
dispersion `ω² = k² + m²` (`wave_eq_iff_dispersion`); (2) the graviton is massless (`gravitonMass = 0`, gravity
= the ambient, ungapped); (3) so it is lightlike `ω = |k|` (`graviton_frequency`, `graviton_on_shell`: `ω = k`
propagates at `c`); (4) with no gap (`graviton_no_gap`), unlike the gapped massive mode (the YM systole). The
density ripple propagates on the null cone, like light — both massless content. -/
theorem graviton_dynamics :
    (∀ ω k m : ℝ, waveSymbol ω k m = 0 ↔ ω ^ 2 = k ^ 2 + m ^ 2) ∧
    gravitonMass = 0 ∧
    (∀ k : ℝ, waveSymbol k k gravitonMass = 0) ∧
    (∀ k : ℝ, Real.sqrt (k ^ 2 + gravitonMass ^ 2) = |k|) :=
  ⟨wave_eq_iff_dispersion, rfl, graviton_on_shell, graviton_frequency⟩

/-! ## R-α verification

1. **REAL (0-sorry).** `wave_eq_iff_dispersion` (the wave equation ⟺ `ω² = k² + m²`); `graviton_massless_lightlike`
   (`ω² = k²`); `graviton_frequency` (`ω = |k|`); `graviton_on_shell` (`ω = k` propagates at `c`);
   `graviton_no_gap` / `massive_has_gap` (no gap vs the gapped massive mode); capstone `graviton_dynamics`.

2. **READING (the identifications).** That `gravitonMass = 0` because gravity is the **ambient** (ungapped, vs
   the YM systole gap for generated content); `waveSymbol` is the d'Alembertian `□` on a plane wave; `c = 1` the
   null propagation (graviton and photon both at `c`); the 2 polarizations (`GravitonPolarizationsFromDirections`)
   propagate by this dispersion. No classical import (no field quantization; the ripple's propagation is native).

3. **Scope.** 0-sorry; 0-new-axiom; no `native_decide`.
-/

#print axioms wave_eq_iff_dispersion
#print axioms graviton_frequency
#print axioms graviton_dynamics

end RET.Foundations.GroundedRoutes.Correspondences.GravitonDispersion
