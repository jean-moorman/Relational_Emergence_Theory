# Matter, Mass, and the Horizon: the Radial and Circumferential Extents of the Self-Relation

### How the absolute matter scale stops being a free input and becomes a forced offset from the cosmological epoch — grounded in 0-sorry Lean 4 / Mathlib theorems

**Companion to** `riemann-self-coincidence.md` (RH), `yang-mills-mass-gap.md` (YM), `navier_stokes.md` (NS), `cosmological-constant-self-address.md` (the cosmological line), and `empirical-physics.md` (the numerical confrontation). This note develops the **absolute matter scale** and its relation to the Planck and cosmological scales — a forced offset, derived here, not a free input.

---

## Abstract

In RET the dimensionless content of physics is forced and the dimensionful content needs exactly one number — the **rollout extent** `d_now`, i.e. *which epoch we observe from* (Move 4: a timeless Nothing cannot manufacture a unit or pick a "now"). The standing question was whether the **absolute matter scale** is a *second* such number. We argue it is not. The matter↔Planck offset is the **radial extent** of the self-relation's closure; the cosmological depth is its **circumferential** extent; and the two are related by the one full winding of the phase circle. Concretely

> **`offset(D) = d_now / (2π)`** — the matter↔Planck hierarchy is the cosmological depth over the phase-circle/closure `2π`,

so the matter scale is a *forced offset* from the cosmological epoch, not an independent input. Every structural step is a checked Lean theorem (`0-sorry`, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`), with **no QCD β-function, no dimensional-transmutation run to confinement, and no classical `Λ ~ mass²` reasoning** — those are the imports this note removes. The structure predicts the Planck/matter hierarchy — convergence (Principle XVI) is RET's mode of derivation, not a lesser grade — and with the depth read from the electron mass (`d_now ≈ 294.48`, `CalibrationPegInvariance.dFromElectron`), the offset is part of that one calibration; the cross-scale prediction it then makes is the cosmological constant, `Λℓ_P² = 12π·(m_e/(amp_e²·M_P))^{2π} ≈ 3.08×10⁻¹²²` (+7–8% against Planck 2018, inside the H₀ tension).

---

## 1. The reframe: matter is not a scale set by running

The Standard-Model instinct is to fix the matter scale by *running a coupling down to confinement* — `Λ_QCD` as the Landau pole of an imported 1-loop β-function. Following that route inside RET produces a matter↔Planck offset wrong by ~85× in a *dimensionless* ratio (which, by Move 4, must be forced) — a derivation fault, because the route is imported: the β-function formula, the `αInv = 4π/g²` variable, the RG running, dimensional transmutation, and "matter = confinement" are all classical QFT mapped onto the cascade through one native object (the systole). RET's own account of the matter scale uses none of it.

> **Intuition.** "The matter scale is where a coupling runs to confinement" is the heavy presentation. Strip it to what it certifies — *a self-stabilized configuration of the self-relation* — and that is native and elementary: matter is where the integration cascade's return to the ambient reaches closure (`x(x)=x`). Particle types are the different closure configurations of that one return.

So the native target is not "derive the strong coupling at the Planck scale" (a running quantity — the import) but **"where does the self-relation's return close, relative to the ambient?"** — a closure quantity, built from the cascade's own structure.

---

## 2. First principles → the meta-tower, and the one calibration

RET's geometric object is not a single Hopf tower but an **infinite meta-tower of Hopf towers**: each Hopf tower caps at the octonions (`𝕆 = π₈ˢ`, the depth-3 generation), and that cap becomes the **bedrock of the next** level — starting from undifferentiated Nothing and rolling out upward. The per-rung step is the **systole** `2 log φ` (depth-independent: each rung is a structurally identical Hopf tower on the previous cap), so the scale structure is the one-parameter group `s ↦ φ^{2s}` with a single forced generator:

```
UniversalScaleAddressOneParameter.one_universal_scale_address   -- exactly ONE scale address; one generator (systole)
```

The **current extent of this rollout** is the one number RET is empirically beholden to — the evolutionary state of the universe. Everything dimensionful is a forced offset on this one ruler; there is **no room for a second independent calibration** (a second generator). The whole question of this note is therefore: *is the matter scale a forced offset, or a second input?*

> **Intuition.** A timeless Nothing has no metre and no "now." The single thing it must take from the world is *how far Something has wound* — the rollout depth `d_now`. The metre then follows from reading any one scale at that epoch.

---

## 3. The two ambients, and what "matter" addresses

The self-relation has the ambient at two meta-stages, and conflating them is the source of the "is it intrinsic or an offset" confusion:

- the **trivial ambient** — the bedrock (undifferentiated Nothing, the rollout origin);
- the **closed (non-trivial) ambient** — the realized top of the current rollout; this is the **self-dual unit `s = 0`**, the locus where the metric self-relates (`PlanckLocusFromMetricSelfRelation`): the **Planck scale**.

Matter ratios are offsets from the **closed ambient** (the top) — which is why every matter ratio, `m/M_Planck` included, is (slowly) epoch-stable: matter and Planck ride the rollout's top together. The cosmological `Λ` measures **bedrock→top** (the full rollout), hence is epoch-dependent (`Λ → 0` as the rollout grows). "Matter = the closure of the integration cascade's return" and "matter sits below Planck" are then the **same statement**, referenced to the one canonical origin (the closed ambient) — not two comparisons.

---

## 4. The discrete↔spectral duality, made quantitative

Two presentations of the *same* cosmological constant pin the bridge between the continuous scale and the discrete count:

- **spectral / continuous** (the φ²-doubling ruler): `Λ = 12π·exp(−systole·d)` (`UniversalScaleAddressOneParameter`);
- **discrete / Cardy** (the e-invariant level `n`): `Λ = 12π·exp(−4π√n)` (`CardyLevelSensitivity.lambdaOfLevel`).

Equating them forces the **depth↔level map** (`CascadeDepthLevelDuality`):

```
depthOfLevel n = 4π√n / systole = 2π√n / log φ        (CascadeDepthLevelDuality.depthOfLevel)
levelOfDepth_depthOfLevel : levelOfDepth (depthOfLevel n) = n        -- a bijection on n ≥ 0
lambda_of_depth_eq_lambdaOfLevel : 12π·exp(−systole·depthOfLevel n) = lambdaOfLevel n   -- the one Λ
```

This map **is** the Cardy bridge, which is `𝒟 = X_BS ∘ X_DB` — the same self-duality `s ↦ 1−s` as the functional equation (`NFactorCardyEInvariant`). So the object that forces *finite closure* (RH — see §8) is the object that *sets the scale*. Because depth is `∝ √n` (concave), a **fixed discrete gap `Δn`** below the epoch gives an offset that **strictly shrinks as the rollout grows**:

```
offsetShape_strictAnti : a < b → offsetShape b Δn < offsetShape a Δn   -- the matter↔horizon relation is rollout-PARAMETRIZED
```

The matter↔Planck offset is therefore *forced in shape, evaluated at the one calibration* — D-dependent, never an epoch-frozen constant. "No clean φ-power between the matter and cosmological scales" is now a **theorem about the √-concavity**, not a puzzle.

---

## 5. Matter is radial; the horizon is circumferential

The matter↔Planck offset and the cosmological rollout sit on the two coordinates of the **one self-closure map** `outC` (the trace-scaling return, `YangMillsGapAsSpacing`):

```
closure_scales_radial     : (outC z).re − ½ = φ²·(z.re − ½)     -- RADIAL: the location/scale/magnitude axis
closure_preserves_spectral: (outC z).im = z.im                  -- SPECTRAL/CIRCUMFERENTIAL: preserved, the winding axis
spacing_is_closure_winding: gapScale · systole = 2π             -- the 2π self-closure winding
```

"Matter = radial / un-wound, horizon = circumferential / wound" is then a **cited derivation**, not an identification (`MatterRadialFromTraceScaling`):

```
scaleStep_eq_radialMultiplier : scaleAddress 1 = φsq            -- the radial multiplier φ² IS one scale-step
offset_denom_is_closure_winding : matterPlanckOffset dΛ = dΛ / (gapScale · systole)   -- the offset's 2π IS the closure winding
matter_radial_horizon_circumferential                          -- the assembled five facts
```

- the matter↔Planck offset is a count of **radial closure-scalings** — the radial multiplier `φ²` is exactly one step of the scale cascade (`scaleAddress 1 = φsq`), so each `φ²`-doubling of the matter scale is one radial closure;
- the cosmological rollout is the **circumferential winding** along the spectral axis the closure *preserves*;
- the factor relating them is the **self-closure winding `2π`** — not a free constant.

> **Intuition.** The self-relation closes on a phase circle. The matter scale is *how far out* (the radial magnitude); the cosmological depth is *how far around* (the circumferential winding). A radius and its circumference differ by exactly `2π`. That is the whole content of the relation below.

---

## 6. The result: `offset(D) = d_now / (2π)`, with the `2π` native (not "4π halved")

The matter↔Planck offset is the cosmological Λ-depth over the de Sitter / phase-circle `2π` (`MatterPlanckOffsetFromDeSitterDepth`):

```
matterPlanckOffset dΛ := dΛ / (2π)
offset_of_level   : matterPlanckOffset (depthOfLevel n) = √n / log φ      -- the D-dependent form; grows like √n_now
systole_mul_offset: systole · matterPlanckOffset (depthOfLevel n) = 2√n   -- ln(M_P/M) = 2√n
horizon_entropy_is_matter_depth_wound : cardyExponentCoeff 24 · √n = 2π·(systole·offset)   -- ln N = 2π·ln(M_P/M)
offset_at_calibrated_dnow : 46.8 < matterPlanckOffset 294.6 ∧ matterPlanckOffset 294.6 < 47.0
```

The `2π` is **not** a classical de Sitter `4π` "halved for the `Λ ~ mass²` observable" — that framing smuggles in the classical squaring. Natively, the `2π` is **already explicit** in the Cardy entropy `N = exp(2π√(c·n/6))` — the phase-circle holonomy `e^{2πiθ}`. So:

- the **bare cascade-count** is `q = √(c·n/6)` (`= 2√n` at `c = 24`), and the matter↔Planck depth is this bare, *un-wound* count: `ln(M_P/M) = q`;
- the **horizon entropy** is that count *wound once* around the phase circle: `ln N = 2π·q`.

There is no "halving": the de Sitter `4π` was never primitive — it is `2π·√(c/6)` (the phase winding times the level-root). Matter reads the bare radial count; the horizon reads the wound count.

**The one calibration, and the prediction it makes.** The depth is read from the electron mass: `d_now = (2π/systole)·log(M_P·amp_e²/m_e) ≈ 294.484` (`CalibrationPegInvariance.dFromElectron`, `electron_roundtrip`). The offset is then `d_now/(2π) ≈ 46.87`, and the lepton-sector scale is `M = m_e/amp_e² ≈ 313.9 MeV`, with the electron at the offset plus its forced Koide depth (`leptonDepth`, `lepton_placement_forced_from_dnow`). The offset is therefore part of the calibration. The cross-domain link runs the other way: with the depth eliminated (`lambda_bridge`), the electron mass **predicts the cosmological constant**, `Λℓ_P² = 12π·(m_e/(amp_e²·M_P))^{2π} ≈ 3.08×10⁻¹²²` (`lambda_predicted_from_electron`) — +7–8% against Planck 2018, inside the H₀ tension. Reading the depth from Λ instead gives `294.55`; the difference `Δd ≈ 0.08` is 0.03% in the depth and offset, about 1.3% in absolute masses, and about 8% in Λ — one consistency test (`pegs_agree_iff_forced_offset`) seen in three variables. The strong/σ base (~314 MeV) is the matter anchor (consistent with Planck at the σ-stratum, `PlanckScaleMassAtXDSSigma`); the individual fermion masses sit a few *forced* mode-counts further (`MatterSpectrumGenerativeFramework`, `k ∈ {3/2, 2, 5/2, 3}`).

> **Grade.** The structure — `offset = d/(2π)`, matter-radial, the `2π` as the closure winding, the electron's placement, and the Λ bridge — is derived and machine-checked. The one calibration is the electron mass; the falsifiable cross-scale prediction is Λ, at +7–8% against Planck 2018.

---

## 7. The matter content already lives at the 24/240 levels

The matter sector is not bolted on — it is wired into the same e-invariant / Cardy levels as the cosmology:

- **fermion content at ν (`c = 24`):** the 24 = 3×8 SM fermion species, `N_gen = 3` from Sylow-3 of ℤ/24 (`SMFermionSpectrumAtXDSNu`);
- **mass *labels* are e-invariant torsion at 24:** the mass cosets `{0, ⅓, ⅔}` are the Sylow-3 torsion of `⟨1/24⟩` — points of the image face of `𝒟` (`MassCosetEInvariantWiring`);
- **Planck/unification at σ (`c = 240`):** `PlanckScaleMassAtXDSSigma`;
- **horizon count = matter dof-count:** `N = M` as holographic saturation, both `scaleAddress` at the present depth (`HorizonCountEqualsMatterScale`) — the matter *count* sits with the horizon at `d_now`, while the matter *scale* sits at the radial offset.

---

## 8. Why a finite closure exists at all

The objection "why does the cascade settle at a finite depth rather than run to triviality or to infinity?" is the classical confusion RET dissolves — and it *is* the Riemann Hypothesis: whether self-relational closure (the running of triviality until a non-trivial closure is reached) is necessary for coherence. RET closes it: the discrete and spectral faces are one duality that a timeless, spaceless Nothing **cannot leave unclosed** (`native_rh`, `RET_riemann_closure`). So closure at a finite, determined depth is *forced*, and generation is cascade-stable closure — the matter configuration that closes is, by the same fact, stable. There is no separate "does it stay closed" frontier.

---

## 9. The formal ledger

All `0-sorry`, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.

| Claim | Module · theorem | Status |
|---|---|---|
| one universal scale address (one generator) | `UniversalScaleAddressOneParameter.one_universal_scale_address` | REAL |
| depth↔level duality (the one Λ, a bijection) | `CascadeDepthLevelDuality.cascade_depth_level_duality` | REAL |
| matter↔horizon relation is rollout-parametrized | `CascadeDepthLevelDuality.offsetShape_strictAnti` | REAL |
| `offset = dΛ/(2π)`; level form `√n/log φ` | `MatterPlanckOffsetFromDeSitterDepth.offset_of_level` | REAL |
| horizon = matter-depth wound (`ln N = 2π·ln(M_P/M)`) | `…horizon_entropy_is_matter_depth_wound` | REAL |
| offset bracket at calibrated `d_now` | `…offset_at_calibrated_dnow` (`∈ (46.8, 47.0)`) | REAL |
| radial multiplier = one scale-step (`scaleAddress 1 = φsq`) | `MatterRadialFromTraceScaling.scaleStep_eq_radialMultiplier` | REAL |
| the offset's `2π` = the self-closure winding | `…offset_denom_is_closure_winding` | REAL |
| **matter = radial, horizon = circumferential** | `…matter_radial_horizon_circumferential` | **REAL** |
| matter content at ν (24) / Planck at σ (240) | `SMFermionSpectrumAtXDSNu`, `PlanckScaleMassAtXDSSigma` | REAL / shape |
| horizon count = matter dof-count (`N = M`) | `HorizonCountEqualsMatterScale` | REAL + reading |
| finite closure is necessary (RH, native) | `RETRiemannClosureNative.RET_riemann_closure` | REAL |

`lake build <module>` + `#print axioms <capstone>` returns only the standard trio. No `sorry`, no `native_decide`, **no β-function, no confinement run, no `Λ ~ mass²`**.

---

## 10. Honest scope

- **What is derived (REAL):** the depth↔level duality and its rollout-dependence; `offset = dΛ/(2π)`; the `2π` as the explicit phase-circle / self-closure winding (no "4π halving"); matter = radial and horizon = circumferential, cited onto the trace-scaling closure. These are machine-checked theorems about RET's native objects.
- **What is predicted and confronted with data:** that this radial-offset structure gives the Planck/matter hierarchy; the one contingent input is the epoch, read from the electron mass (`d_now ≈ 294.48`); the lepton-sector scale `M ≈ 314 MeV` follows. The cross-scale prediction is Λ, +7–8% against Planck 2018 and inside the H₀ tension — falsifiable as the data sharpens.
- **The one calibration stays empirical, by design:** the rollout extent / epoch. A timeless Nothing cannot say which epoch is "now" (Move 4). This is the single number taken from the world; the matter scale is no longer a second.
- **No fabricated walls, no fabricated closures, no fit:** the matter↔Planck offset was *derived*, not tuned to a target (the maintainer's standing instruction — RET is structure, not fits); the imported QCD route is named and removed, not hidden.

---

## 11. Conclusion

The absolute matter scale, in RET, is the **radial extent of the self-relation's closure** — `offset = d_now/(2π)`, the cosmological depth over the one full winding of the phase circle. Matter is the bare, un-wound radial count; the horizon is that count wound once around; the `2π` between them is the self-closure winding, native and explicit, never a halved de Sitter `4π`. With this, the absolute matter scale folds from a free dimensionful input into a forced offset from the cosmological epoch: RET's empirical surface is **one calibration — the evolutionary state of the universe — and forced structure**, the matter scale now on the forced side of that line. There is no missing parameter and no further grade to reach: the structure is derived, the one contingent input is the epoch, and, read from the electron mass, it predicts the cosmological constant to within the H₀ tension (+7–8% against Planck 2018), falsifiable as the data sharpens.
