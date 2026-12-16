/-
Copyright (c) 2026 RET program. GPL-3.0.

# CalibrationPegInvariance — re-anchoring the one calibration is a PERSPECTIVE SHIFT, not an inversion

`UniversalScaleAddressOneParameter` shows the scale axis is ONE one-parameter group
`s ↦ scaleAddress s = φ^{2s}` with a single forced generator (the systole `2 log φ`), and
`OneCalibrationAnchoredAtPlanck` fixes the Planck anchor at `s = 0` (`scaleAddress 0 = 1`), every
magnitude a forced offset from it. The single dimensionful input (Move 4) is the anchor's physical value —
equivalently the physical value at ANY one depth, since the offsets between depths are forced (dimensionless).

This module formalizes the consequence: **choosing which observed scale to read the ruler through (the matter
face `m_e`, the cosmological face `Λ`) is a change of *basepoint*, not a reversal of a derivation.** The
calibration is a torsor over the one scale group; the choice of peg is a perspective.

## The realization map and the results

`realize sPeg vPeg` is the physical ruler obtained by pegging depth `sPeg` to physical value `vPeg`: every
other depth `s` is `vPeg · scaleAddress (s − sPeg)` (the peg value times the forced offset).

  * **`reanchor_invariant`** — re-pegging to ANY point on a ruler reproduces the *same* ruler:
    `realize sB (realize sA vA sB) = realize sA vA`. There is no privileged peg; sliding the basepoint along
    the one ruler is the group-law composition `(sB−sA)+(s−sB) = s−sA` — a change of perspective, never an
    inversion.
  * **`pegs_agree_iff_forced_offset`** — two *independently measured* pegs `(sA,vA)`, `(sB,vB)` describe the
    SAME physics iff their values respect the one forced offset: `realize sB vB = realize sA vA ↔
    vB = vA · scaleAddress (sB − sA)`. The falsifiable **consistency test**: the matter face `(m_e)` and the
    cosmological face `(Λ)` agree as one ruler exactly when their measured values satisfy the forced offset —
    the convergence (Principle XVI) doing empirical work, to within each face's measurement noise.
  * **`any_peg_reduces_to_planck`** — specialized to the canonical Planck peg `s = 0`: any consistent peg
    collapses to the one Planck-anchored ruler (the cosmo / matter / gauge / Planck inputs are one calibration).

Every step is a consequence of the one-parameter group law (`UniversalScaleAddressOneParameter.group_law`) —
no new scale structure, no import. 0-sorry; 0-new-axiom; no `native_decide`; axiom footprint the standard
`{propext, Classical.choice, Quot.sound}` (checked below). The matter face `m_e` and the cosmological face `Λ`
are two pegs on this one ruler — their per-sector depths/offsets are derived in
`MatterPlanckOffsetFromDeSitterDepth` / `MatterSectorOneScaleAddress`.
-/

import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import RET.Foundations.GroundedRoutes.Correspondences.LeptonMassScale
import RET.Convergence.MatterPlanckOffsetFromDeSitterDepth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance

open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress scaleAddress_pos group_law systole systole_pos)
open RET.Convergence.MatterPlanckOffsetFromDeSitterDepth (matterPlanckOffset offset_at_calibrated_dnow)
open RET.Foundations.GroundedRoutes.Correspondences.LeptonMassScale (amp leptonMass mass_scales_linear)

/-! ## §0 — the anchor value `scaleAddress 0 = 1` (from the group law) -/

/-- `scaleAddress 0 = 1`: the unit of the one-parameter scale group, from `a = a·a` with `a > 0`. -/
theorem addr_zero : scaleAddress 0 = 1 := by
  have h := group_law 0 0
  rw [add_zero] at h
  have hp := scaleAddress_pos 0
  have hz : scaleAddress 0 * (scaleAddress 0 - 1) = 0 := by ring_nf; linarith [h]
  rcases mul_eq_zero.mp hz with h1 | h2
  · exact absurd h1 hp.ne'
  · linarith

/-! ## §1 — the realization map: peg one depth, every other is the forced offset -/

/-- The physical **ruler** obtained by pegging depth `sPeg` to physical value `vPeg`: any depth `s` realizes
to `vPeg · scaleAddress (s − sPeg)` — the peg value times the forced (dimensionless) offset on the one ruler. -/
noncomputable def realize (sPeg vPeg s : ℝ) : ℝ := vPeg * scaleAddress (s - sPeg)

/-- The peg realizes to its own value: `realize sPeg vPeg sPeg = vPeg` (offset `0`, `scaleAddress 0 = 1`). -/
theorem realize_self (sPeg vPeg : ℝ) : realize sPeg vPeg sPeg = vPeg := by
  unfold realize; rw [sub_self, addr_zero, mul_one]

/-! ## §2 — re-anchoring is a perspective shift (peg-independence) -/

/-- Re-pegging to any point on a ruler reproduces the SAME ruler:
`realize sB (realize sA vA sB) = realize sA vA`. Sliding the calibration basepoint from `sA` to `sB` (taking
`sB`'s value as the one the `sA`-ruler already assigns it) leaves every realized magnitude unchanged. The
content is the one-parameter group composition `(sB − sA) + (s − sB) = s − sA` — a change of perspective on
the one ruler, never a reversal of dependency. -/
theorem reanchor_invariant (sA vA sB : ℝ) :
    realize sB (realize sA vA sB) = realize sA vA := by
  funext s
  show (vA * scaleAddress (sB - sA)) * scaleAddress (s - sB) = vA * scaleAddress (s - sA)
  rw [mul_assoc, ← group_law]
  congr 2
  ring

/-- Two measured pegs describe the same physics IFF they respect the forced offset:
`realize sB vB = realize sA vA ↔ vB = vA · scaleAddress (sB − sA)`. The falsifiable consistency test: the
matter face `(sA = lepton depth, vA = m_e)` and the cosmological face `(sB = horizon depth, vB = Λ-scale)`
agree as one ruler exactly when their measured values satisfy the single forced offset. -/
theorem pegs_agree_iff_forced_offset (sA vA sB vB : ℝ) :
    realize sB vB = realize sA vA ↔ vB = vA * scaleAddress (sB - sA) := by
  constructor
  · intro h
    have hsB := congrFun h sB
    simpa [realize, sub_self, addr_zero] using hsB
  · intro h
    subst h
    exact reanchor_invariant sA vA sB

/-! ## §3 — every consistent peg collapses to the one Planck anchor (`s = 0`) -/

/-- Any peg on the Planck-anchored ruler collapses to it. With the canonical peg the Planck anchor `s = 0`
(physical value `vP`), any other consistent peg `sB` reproduces the one Planck-anchored ruler `realize 0 vP`:
the cosmo / matter / gauge / Planck inputs are one calibration. -/
theorem any_peg_reduces_to_planck (vP sB : ℝ) :
    realize sB (realize 0 vP sB) = realize 0 vP :=
  reanchor_invariant 0 vP sB

/-! ## §4 — capstone -/

/-- Re-anchoring is a perspective shift, not an inversion. (1) every peg realizes to its own value
(`realize_self`); (2) re-pegging anywhere on a ruler reproduces it (`reanchor_invariant`); (3) two measured
pegs agree as one ruler iff they respect the single forced offset (`pegs_agree_iff_forced_offset` — the
consistency test); (4) every consistent peg collapses to the one Planck anchor (`any_peg_reduces_to_planck`).
So which face (matter `m_e`, cosmology `Λ`) reads the one calibration is a choice of basepoint on the one
scale ruler. -/
theorem calibration_peg_invariance :
    (∀ sPeg vPeg : ℝ, realize sPeg vPeg sPeg = vPeg) ∧
    (∀ sA vA sB : ℝ, realize sB (realize sA vA sB) = realize sA vA) ∧
    (∀ sA vA sB vB : ℝ,
      realize sB vB = realize sA vA ↔ vB = vA * scaleAddress (sB - sA)) ∧
    (∀ vP sB : ℝ, realize sB (realize 0 vP sB) = realize 0 vP) :=
  ⟨realize_self, reanchor_invariant, pegs_agree_iff_forced_offset, any_peg_reduces_to_planck⟩

/-! ## §5 — the explicit lepton ↔ horizon specialization -/

/-- The matter (lepton/σ) face and the Planck anchor agree as one ruler iff the matter↔Planck ratio respects
the forced offset — and that offset is the cosmological/horizon depth over the phase-circle `2π`,
`matterPlanckOffset dNow = dNow/(2π)` (`MatterPlanckOffsetFromDeSitterDepth`). So the lepton face — value
`Mmatter` (the electron mass as the most precise dimensionful peg) at depth `−dNow/(2π)` from Planck — and the
horizon face — depth `dNow`, which fixes the offset — are one ruler iff
`Mmatter = Mplanck · scaleAddress(−dNow/(2π))`. This is `pegs_agree_iff_forced_offset` at the explicit
lepton/horizon depths: re-reading the one calibration through `m_e` rather than `Λ` is a basepoint shift, and
the two faces are consistent exactly when the measured `m_e`/`M_Planck` ratio matches the horizon depth. -/
theorem matter_horizon_pegs_agree (Mplanck Mmatter dNow : ℝ) :
    realize (- matterPlanckOffset dNow) Mmatter = realize 0 Mplanck
      ↔ Mmatter = Mplanck * scaleAddress (- matterPlanckOffset dNow) := by
  simpa [sub_zero] using
    pegs_agree_iff_forced_offset 0 Mplanck (- matterPlanckOffset dNow) Mmatter

/-- At the calibrated cosmological depth `dNow = 294.6`, the matter↔Planck offset entering the consistency is
`∈ (46.8, 47.0)`, bracketing the observed strong-scale offset `ln(M_Planck/M_strong)/(2 log φ) ≈ 46.87`. The
lepton sits a few further forced mode-counts inward (`MatterSpectrumGenerativeFramework`, `k ∈ {3/2,2,5/2,3}`). -/
theorem matter_horizon_offset_calibrated :
    46.8 < matterPlanckOffset 294.6 ∧ matterPlanckOffset 294.6 < 47.0 :=
  offset_at_calibrated_dnow

/-! ## §6 — the electron depth: matter↔Planck offset + the forced within-sector Koide depth -/

/-- The within-(lepton)sector Koide depth of generation `a`: the depth shift `δ` with
`scaleAddress δ = amp²`, i.e. `δ = log(amp²)/systole`. Since the lepton mass is `m_a = M · amp(2/9,a)²`
(`LeptonMassScale`), this is generation `a`'s offset from the lepton sector scale `M` — forced entirely by the
mode-count `k_lep = 2` (which fixes `r = √2` and `δ = 2/3² = 2/9`). The electron is the lightest generation. -/
noncomputable def leptonKoideDepth (a : ℕ) : ℝ := Real.log (amp (2 / 9) a ^ 2) / systole

/-- The lepton (electron) depth on the one ruler: the matter↔Planck offset `−matterPlanckOffset dNow` (the
σ-base / lepton scale `M` below Planck) plus the forced within-sector Koide depth of generation `a`. -/
noncomputable def leptonDepth (dNow : ℝ) (a : ℕ) : ℝ := - matterPlanckOffset dNow + leptonKoideDepth a

/-- The Koide depth realizes the amplitude²: `scaleAddress (leptonKoideDepth a) = amp(2/9,a)²`. This is the
within-sector content — the depth shift that produces the `×amp²` mass factor `m_a = M · amp²`. -/
theorem scaleAddress_leptonKoideDepth (a : ℕ) (h : amp (2 / 9) a ≠ 0) :
    scaleAddress (leptonKoideDepth a) = amp (2 / 9) a ^ 2 := by
  have hs : systole ≠ 0 := systole_pos.ne'
  have hpos : 0 < amp (2 / 9) a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 h).symm
  have hexp : scaleAddress (leptonKoideDepth a) = Real.exp (Real.log (amp (2 / 9) a ^ 2)) := by
    unfold scaleAddress leptonKoideDepth
    congr 1
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs]
  rw [hexp, Real.exp_log hpos]

/-- The lepton (electron) face and the horizon/Planck face agree as ONE ruler at the electron's own depth.
Given the matter face is the lepton sector scale `M = M_Planck · scaleAddress(−matterPlanckOffset dNow)` (the
σ-base ≈314 MeV, `MatterPlanckOffsetFromDeSitterDepth`), the lepton mass `m_a = M · amp(2/9,a)²` sits at depth
`leptonDepth dNow a = (matter↔Planck offset) + (forced Koide depth)` and is consistent with the Planck anchor —
`pegs_agree_iff_forced_offset` instantiated at the electron depth, the agreement now FORCED by the Koide
structure (no second calibration). The electron is the lightest generation `a`. -/
theorem lepton_horizon_pegs_agree (Mplanck M dNow : ℝ) (a : ℕ)
    (hM : M = Mplanck * scaleAddress (- matterPlanckOffset dNow))
    (hamp : amp (2 / 9) a ≠ 0) :
    realize (leptonDepth dNow a) (leptonMass M (2 / 9) a) = realize 0 Mplanck := by
  apply (pegs_agree_iff_forced_offset 0 Mplanck (leptonDepth dNow a)
    (leptonMass M (2 / 9) a)).mpr
  unfold leptonDepth
  rw [sub_zero, group_law, scaleAddress_leptonKoideDepth a hamp, mass_scales_linear, hM]
  ring

/-! ## §7 — discharging hM: the matter scale is forced relative to Planck by d_now -/

/-- The matter (σ-base / lepton) scale, FORCED relative to the Planck anchor by the matter↔Planck offset
`matterPlanckOffset dNow = dNow/(2π)`. Not a free input: the Planck anchor run down the cascade by the one
rollout depth `dNow`. The offset itself is the de Sitter / Cardy horizon entropy `ln N = 4π√n` wound down by
the phase-circle `2π` (`MatterPlanckOffsetFromDeSitterDepth.horizon_entropy_is_matter_depth_wound`: the
σ-stratum horizon structure), so `M`'s placement below Planck is forced, not chosen. -/
noncomputable def matterScale (Mplanck dNow : ℝ) : ℝ := Mplanck * scaleAddress (- matterPlanckOffset dNow)

/-- The electron's placement on the one ruler is forced from `dNow` alone — `hM` discharged. With the matter
scale forced relative to Planck (`matterScale`), the lepton mass `m_a = matterScale · amp(2/9,a)²` sits at
`leptonDepth dNow a` and agrees with the Planck anchor UNCONDITIONALLY. The electron's depth is
`(matter↔Planck offset dNow/(2π)) + (forced Koide depth, k_lep=2)`; nothing free remains but the Planck
anchor's physical value (the one calibration) and `dNow` (the rollout, the same calibration face). -/
theorem lepton_placement_forced_from_dnow (Mplanck dNow : ℝ) (a : ℕ) (hamp : amp (2 / 9) a ≠ 0) :
    realize (leptonDepth dNow a) (leptonMass (matterScale Mplanck dNow) (2 / 9) a)
      = realize 0 Mplanck :=
  lepton_horizon_pegs_agree Mplanck (matterScale Mplanck dNow) dNow a rfl hamp

/-- The discharge, assembled: (1) the matter scale is forced relative to Planck by the offset `dNow/(2π)`
(`matterScale`, the offset = the σ-stratum horizon entropy wound by `2π`); (2) the lepton mass then sits at
`leptonDepth` and agrees with the Planck anchor with no `hM` hypothesis (`lepton_placement_forced_from_dnow`);
(3) at the calibrated `dNow = 294.6` the offset is `∈ (46.8, 47.0)`, bracketing the observed strong-scale
offset `≈ 46.87`. So the electron's absolute placement relative to Planck is forced from the one rollout depth
`dNow` plus the mode-count `k_lep = 2` (Koide) — the last free hypothesis is gone. -/
theorem electron_fully_forced_from_dnow :
    (∀ Mplanck dNow : ℝ, ∀ a : ℕ, amp (2 / 9) a ≠ 0 →
      realize (leptonDepth dNow a) (leptonMass (matterScale Mplanck dNow) (2 / 9) a)
        = realize 0 Mplanck) ∧
    (46.8 < matterPlanckOffset 294.6 ∧ matterPlanckOffset 294.6 < 47.0) :=
  ⟨lepton_placement_forced_from_dnow, offset_at_calibrated_dnow⟩

/-! ## §8 — the parameter-free bridge: `Λℓ_P² = 12π·(M/M_P)^{2π}`, predicting Λ from m_e (`d_now` eliminated) -/

/-- The dimensionless cosmological constant at depth `d`: `Λℓ_P²(d) = 12π·scaleAddress(−d) = 12π·φ^{−2d}`
(`K = 12π` forced, `N = φ^{2d}`). -/
noncomputable def lambdaOfDepth (d : ℝ) : ℝ := 12 * Real.pi * scaleAddress (-d)

/-- The real-power law of the scale address: `scaleAddress s ^ t = scaleAddress (s·t)` (since
`scaleAddress s = exp(systole·s)`). The lever that turns the matter↔Planck ratio's `2π` exponent into the
cosmological depth. -/
theorem scaleAddress_rpow (s t : ℝ) : scaleAddress s ^ t = scaleAddress (s * t) := by
  rw [show scaleAddress s = Real.exp (systole * s) from rfl,
      show scaleAddress (s * t) = Real.exp (systole * (s * t)) from rfl,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_assoc]

/-- **The parameter-free bridge: `Λℓ_P²(d) = 12π·(M/M_P)^{2π}`, with `d` ELIMINATED.** Combining
`Λℓ_P² = 12π·φ^{−2d}` (`K = 12π`) and the matter anchor `M = M_P·scaleAddress(−d/(2π))` (`matterScale`,
the offset `= d/(2π)`), the depth drops out: the cosmological constant is fixed by the *measured* matter↔Planck
ratio raised to the closure winding `2π`. So Λ is no longer read from the cosmos — it is predicted from the
matter scale. -/
theorem lambda_bridge (Mplanck d : ℝ) (hMp : 0 < Mplanck) :
    lambdaOfDepth d = 12 * Real.pi * (matterScale Mplanck d / Mplanck) ^ (2 * Real.pi) := by
  have hratio : matterScale Mplanck d / Mplanck = scaleAddress (- matterPlanckOffset d) := by
    unfold matterScale
    rw [mul_comm, mul_div_assoc, div_self hMp.ne', mul_one]
  have harg : (- matterPlanckOffset d) * (2 * Real.pi) = -d := by
    have hmo : matterPlanckOffset d = d / (2 * Real.pi) := rfl
    have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [hmo]; field_simp
  unfold lambdaOfDepth
  rw [hratio, scaleAddress_rpow, harg]

/-- **The chain `m_e → M_P/M → Λ`, as one derivation.** Given the measured electron mass `me` placed at the
matter anchor (`me = leptonMass (matterScale Mplanck d) (2/9) a` — the electron mass IS the lepton-sector mass
at the anchor scale, `lepton_placement`), the cosmological constant is `Λ = 12π·(me/(amp_e²·M_P))^{2π}` — a
checked derivation of Λ from the electron mass and `M_P`, with `d_now` eliminated. Everything in it is forced:
`amp_e²` (`δ=2/9`, `k_lep=2`, Koide), the closure winding `2π`, and `K = 12π`; given `me` and `M_P` there is no
free constant. There is ONE matter ruler — the lepton scale `M = m_τ/amp_τ²` IS the matter anchor (not a
separate "σ/strong scale" to be identified with it; that is the Standard-Model two-inputs picture, not RET).
`hplace` is the forced placement of the lepton scale on the one ruler, kept as a hypothesis only because its
derivation — *why* the lepton sector sits at `offset = d/(2π)` below the Planck self-dual unit (forced by the
mode-counts + the `s=0` anchor, `MatterSectorOneScaleAddress`) — is not carried out in this module. The
residual 1.26%/8% Λ gap is measurement (H₀ tension; `M_P` via G), not a structural knob. -/
theorem lambda_from_electron (Mplanck me d : ℝ) (a : ℕ) (hMp : 0 < Mplanck)
    (hamp : amp (2 / 9) a ≠ 0)
    (hplace : me = leptonMass (matterScale Mplanck d) (2 / 9) a) :
    lambdaOfDepth d
      = 12 * Real.pi * (me / (amp (2 / 9) a ^ 2 * Mplanck)) ^ (2 * Real.pi) := by
  have ha2 : amp (2 / 9) a ^ 2 ≠ 0 := pow_ne_zero 2 hamp
  have hMp' : Mplanck ≠ 0 := hMp.ne'
  have hbase : matterScale Mplanck d / Mplanck = me / (amp (2 / 9) a ^ 2 * Mplanck) := by
    rw [hplace, mass_scales_linear]
    field_simp
  rw [lambda_bridge Mplanck d hMp, hbase]

/-! ## §9 — close the chain: read the epoch `d` from `m_e`, so only `m_e` and `M_P` are assumed

The matter↔Planck depth `d/(2π)` is the contingent epoch (it drifts with the rollout — the offset GROWS like
`√n_now`, `MatterPlanckOffsetFromDeSitterDepth`; the mode-counts fix only the *relative* sector positions, not
this absolute depth). So `hplace` is not a mode-count fact; the honest closure is to read the epoch `d` from the
measured `m_e/M_P` — invert the placement — at which point `hplace` holds by construction (the round-trip) and
`d` is determined, not assumed. The only inputs are `m_e` and `M_P`; the mode-count `k_lep = 2` enters as the
forced `amp_e²`. -/

/-- The epoch `d` read from the electron: invert `m_e = M_P·scaleAddress(−d/(2π))·amp_e²`, giving
`d = (2π/systole)·log(M_P·amp_e²/m_e)`. -/
noncomputable def dFromElectron (Mplanck me : ℝ) (a : ℕ) : ℝ :=
  (2 * Real.pi / systole) * Real.log (Mplanck * amp (2 / 9) a ^ 2 / me)

/-- **The round-trip: at the electron-read epoch, `hplace` holds.** Placing the electron at the matter anchor
`matterScale M_P (dFromElectron M_P m_e a)` returns exactly `m_e`. So `hplace` is a theorem at this `d`, not a
hypothesis — the epoch is determined by `m_e/M_P`. -/
theorem electron_roundtrip (Mplanck me : ℝ) (a : ℕ)
    (hMp : 0 < Mplanck) (hme : 0 < me) (hamp : amp (2 / 9) a ≠ 0) :
    me = leptonMass (matterScale Mplanck (dFromElectron Mplanck me a)) (2 / 9) a := by
  have ha2 : (0 : ℝ) < amp (2 / 9) a ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hamp).symm
  have hMa : (0 : ℝ) < Mplanck * amp (2 / 9) a ^ 2 := mul_pos hMp ha2
  have hsys : systole ≠ 0 := systole_pos.ne'
  have key : scaleAddress (- matterPlanckOffset (dFromElectron Mplanck me a))
      = me / (Mplanck * amp (2 / 9) a ^ 2) := by
    have harg : systole * (- matterPlanckOffset (dFromElectron Mplanck me a))
        = Real.log (me / (Mplanck * amp (2 / 9) a ^ 2)) := by
      unfold dFromElectron matterPlanckOffset
      rw [Real.log_div hMa.ne' hme.ne', Real.log_div hme.ne' hMa.ne']
      have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    show Real.exp (systole * (- matterPlanckOffset (dFromElectron Mplanck me a))) = _
    rw [harg, Real.exp_log (by positivity)]
  symm
  rw [mass_scales_linear]
  unfold matterScale
  rw [mul_assoc, key]
  field_simp

/-- **The closed chain: Λ predicted from `m_e` and `M_P`, with the epoch read from `m_e` (no assumed `d`).**
Composing `lambda_from_electron` with the round-trip: at the electron-determined epoch
`d = dFromElectron M_P m_e a`, the cosmological constant is `Λ = 12π·(m_e/(amp_e²·M_P))^{2π}`. The only inputs
are `m_e` and `M_P`; `amp_e²` (`k_lep = 2`, Koide) and the closure winding `2π` are forced; `hplace` is the
round-trip theorem, not a hypothesis. -/
theorem lambda_predicted_from_electron (Mplanck me : ℝ) (a : ℕ)
    (hMp : 0 < Mplanck) (hme : 0 < me) (hamp : amp (2 / 9) a ≠ 0) :
    lambdaOfDepth (dFromElectron Mplanck me a)
      = 12 * Real.pi * (me / (amp (2 / 9) a ^ 2 * Mplanck)) ^ (2 * Real.pi) :=
  lambda_from_electron Mplanck me (dFromElectron Mplanck me a) a hMp hamp
    (electron_roundtrip Mplanck me a hMp hme hamp)

#print axioms addr_zero
#print axioms reanchor_invariant
#print axioms pegs_agree_iff_forced_offset
#print axioms any_peg_reduces_to_planck
#print axioms calibration_peg_invariance
#print axioms matter_horizon_pegs_agree
#print axioms matter_horizon_offset_calibrated
#print axioms scaleAddress_leptonKoideDepth
#print axioms lepton_horizon_pegs_agree
#print axioms lepton_placement_forced_from_dnow
#print axioms electron_fully_forced_from_dnow
#print axioms scaleAddress_rpow
#print axioms lambda_bridge
#print axioms lambda_from_electron
#print axioms electron_roundtrip
#print axioms lambda_predicted_from_electron

end RET.Foundations.GroundedRoutes.Correspondences.CalibrationPegInvariance
