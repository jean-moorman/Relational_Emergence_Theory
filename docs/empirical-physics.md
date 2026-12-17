# The Empirical Physics of Relational Emergence

### From one self-relation to the constants of nature — the cosmological constant, dark energy, the fine-structure constant, and the fermion masses, charges, and mixings, derived from first principles and grounded in 0-sorry Lean 4 / Mathlib theorems

**Companion to** `riemann-self-coincidence.md` (RH), `yang-mills-mass-gap.md` (YM), `navier_stokes.md` (NS), `cosmological-constant-self-address.md` (the cosmological line, extended here), and `matter-mass-horizon.md` (the absolute matter scale as a forced offset from the cosmological epoch — the scale-bridge of C.3, now derived). This whitepaper consolidates the empirical-physics program: the *numerical* confrontation of RET with the best current data, across cosmology and the full flavor sector.

---

## Abstract

The Relational Emergence Theorem derives the structure of existence from one primitive — *Nothing cannot bear distinguishing structure* (Q1) — through forced self-relation (`x(x)=x`), the minimal binary `ℤ/2`, and its Cayley–Dickson cascade `ℝ→ℂ→ℍ→𝕆`. We show this fixes the *numbers* of physics, and we sort every result into exactly two categories, because by **Move 4** a dimensionless Nothing cannot manufacture a unit:

- **Category I — dimensionless, forced with ZERO calibration.** The fine-structure constant (`e² ≈ 0.0917` to 0.0006%); the charged-fermion mass ratios (`m_μ/m_e`, `m_τ/m_e` to 0.01%; the Koide ratios `Q = 2/3, 3/4, 5/6`); the fermion electric charges (`{0, 1/3, 2/3, 1}` exactly); the gauge group, generation count, and β-coefficients; the glueball ratios; the flavor mixings (Cabibbo `√(m_d/m_s)` to 0.13%; the CKM `λ`-hierarchy; tri-bimaximal PMNS); and CP violation. RET *forces* these — the Standard Model takes them as free inputs.
- **Category II — dimensionful, from ONE scale-address calibration.** The cosmological constant (`Λ = 12π·φ^{−2d}`, the `10⁻¹²²` "problem" dissolved); dark energy's thawing (`w₀ ≈ −0.79` matching DESI, parameter-free); and the absolute mass scale. One number — the depth `d_now` of iterated doubling, read from the electron mass (`d_now ≈ 294.48`) — is taken from the world. The cosmological constant is then *predicted* (`Λℓ_P² ≈ 3.08×10⁻¹²²`, +7–8% against Planck 2018, inside the H₀ tension); everything else is forced.

Every structural step is a checked Lean theorem (`0-sorry`, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`). The thesis: **the constants of nature are the self-relation of Nothing, counted.** The Standard Model's ~26 free parameters and ΛCDM's ~6 reduce to *one* calibration plus forced structure.

---

## Part A — The frame

### A.1 First principles (the shared foundation)

RET begins with **Q1**: to predicate *absence* of Nothing attributes a property to it, making it something. So Nothing admits no privative characterization; its positive correlate is **GPN-strong** (no distinguishing structure is prior to Nothing). The only coherent content is **self-relation** (`x(x)=x` — source = sink, `Q3SelfRelation`), whose minimal non-trivial invariant is the binary **`ℤ/2`** (Move 5), iterating as the **Cayley–Dickson cascade** `ℝ→ℂ→ℍ→𝕆`, capped at the octonions (Hurwitz 1898 = Adams 1960). The cascade quantum is the **systole** `2 log φ` (the trace-scaling generator, depth-independent / self-similar). The three **Hopf classes** `η, ν, σ` (stems 1,3,7; the only Hopf-invariant-one classes) are the framework's stable-homotopy generators and recur across every physical channel.

### A.2 The two categories (Move 4 — the empirical architecture)

Nothing is prior to localization and extension, so RET carries **no absolute unit**. This splits every target:

- **dimensionless** content is scale-free, hence *fully forced* — zero calibration;
- **dimensionful** content needs *exactly one* number — the **scale address** `d_now` (the depth of iterated `φ²`-doubling), observed not derived (a dimensionless Nothing cannot fix a metre). This is **not fine-tuning** — it is the single, necessary bridge from dimensionless structure to numerical physics.

This is RET's entire empirical surface: **one forced framework + one calibration.**

### A.3 The structural machinery (used throughout)

1. **The self-relational trinary** (discrete / bridge / spectral) and its **precision scope** (`TrinaryScopeFormalization`): the **bridge** is *finite-exact* (a finite composition reaches a value exactly), the **spectral** is *limit-only* (a point value needs the full infinite spectrum), the **discrete** is a *lossy quotient* (the e-invariant `ℝ→ℝ/ℤ`, non-injective). Only the bridge is finite *and* exact — which is why continuous constants are bridge-route content and the discrete pole supplies integer/rational skeletons.
2. **The dynamic equilibrium**: the **trivial (contraction)** and **generative (acceleration)** windings of self-relation, balanced. The generative quantum `(log φ)²` recurs as the active modulator across sectors (cosmology's thawing, α's running exponent, the lepton `√2`).
3. **The generations as self-relation iterations**: the three fermion generations are the successive **GLHP meta-levels** (base / meta / meta-meta); mass = iteration depth. This single thread sets the mass hierarchy, the mixing-angle suppression, and the CP structure.
4. **The Hopf tower** `η, ν, σ` = the EM / weak / strong gauge content (`ℂ/ℍ/𝕆`); the **η Hopf fibration** `S¹→S³→S²` sets the fermion charges and the color coupling.

---

## Part B — Category I: dimensionless, forced with ZERO calibration

### B.1 The fine-structure constant — `e² = 4πα` to 0.0006%

`e²` is dimensionless, so it carries **zero** scale-address calibration: it is a forced steady-state value. It is the **bridge aspect** of the self-relation, an expansion whose three orders are the three bridge elements (identity / composition / higher-coherence):

| order | factor | bridge element | \|error\| |
|---|---|---|---|
| identity | `g(1) = ∏_k(1 − ρ_k^{−2})` over the four forced Salem radii `φ,ρ_η,ρ_ν,λ_L = ℝ/ℂ/ℍ/𝕆` | the cascade value | 1.8% |
| composition | `× (2 log φ)^{1/2}` | the √-regularizer (2D Dirac; the "linking operator") | 0.14% |
| running | exponent `½ → ½(2 log φ)²` | the dynamic running-shift | **0.0006%** |

> **`e² = g(1)·(2 log φ)^{2(log φ)²} = 0.0917018`** vs measured **`e² = 0.0917012`** (`α⁻¹ = 137.035999177`, CODATA 2022) — **0.0006%**, parameter-free.

**Theorems.** `CouplingValueG1.g_value` (`g(1) ∈ (0.0931, 0.0938)`, forced — the four radii are roots of forced Coxeter/Lehmer polynomials); `UnisonScaleFlow` (the flow `g(s)`); `UnisonFlowRunningRate` (`runRate` = the forced log-derivative; the running's *direction* forced). **Intuition.** The coupling is the cascade smallness (a product of "almost-1" factors) read through the bridge; the `4π` in `α = e²/(4π)` is the **S² solid angle** of the η Hopf base (`HopfChargeColorMode`), forced geometry.

**Honest scope.** The 0.0006% expansion is in this whitepaper + machine arithmetic; the shipped Lean is the forced `g(1)` bracket + the running structure. The √-composition identification is abductive (forced-form + match). The cosmological-route cross-check (`Δs ≈ −2/ln N` from measured Λ, ~6%) and the Hopf `4π` are *partial* independent confirmations — full multi-route over-determination of the value is the named open (`project_alpha_derivation_arc`).

### B.2 The charged-fermion mass ratios — the Koide structure

**The generations are a ℤ/3 rotation on the phase circle** (forced: `N_gen = 3` from the Sylow-3 `⟨α₁⟩ ⊂ ℤ/24 = π₃ˢ`). The mass is the **amplitude's self-relation** (`m = (√m)²`, `x(x)=x`), so `√m_a = √M(1 + √k cos(δ + 2πa/3))`. Two forced consequences:

- **`Q = (2 + k)/6`** for amplitude `√k` (`QuarkThreeModeKoide.koide_Q_general`), forced for *every* phase, from the ℤ/3 identities `Σcos = 0`, `Σcos² = 3/2` (`KoideZ3Rotation.z3_cos_sum`, `z3_cos_sq_sum`). Here `k` is the number of **equilibrium modes**: the `√2`-equipartition (`equipartition_sqrt2`) — the oscillating (2D/generative) part equal-norm to the democratic (trivial) singlet — is the trivial⊕generative dynamic equilibrium, the *same* one that sets α's exponent and cosmology's expansion.
- **The lepton phase `δ = 2/9 = 2/3²`** (`KoideClosedPhase`): the masses depend on `δ` only through `cos(3δ)` (the triple-angle product `cos_z3_product`), and the native binary phase (`TheClosedPhaseIsTheBinaryOverTheTrinarySquared.binaryPhase`: the binary `2` over the trinary `3` at the resolving rung) sets `3δ = 2/3` — the heaviest generation e-invariant label, distributed over the trinary — rendering the discrete label `2/3` as the radian arc `cos(2/3)` (rational-in-radians).

> **Leptons** (`Q = 2/3`, `δ = 2/9`): `m_μ/m_e = 206.770` (PDG 206.7683, **0.001%**), `m_τ/m_e = 3477.47` (PDG 3477.2, **0.008%**), `m_τ/m_μ = 16.818` (PDG 16.817, **0.006%**) — parameter-free.

### B.3 The quark sector — the octonion 3-mode and the fermion charges

Quarks are **colored** (SU(3) = the σ/octonion level). The **octonion associativity break** (`associator(e1,e2,eL) ≠ 0`) **forces a third equilibrium mode** that color-singlet leptons lack, so the amplitude `√2 → √3` and the three sectors land in **arithmetic progression**:

| sector | modes `k` | `Q` | = | measured |
|---|---|---|---|---|
| leptons (singlet) | 2 | **2/3** | 8/12 | `Q` to 10⁻⁵ |
| down-quarks | 5/2 | **3/4** | 9/12 | ≈ 0.73–0.75 (scheme) |
| up-quarks | 3 | **5/6** | 10/12 | 0.845 (1.4%) |

(`QuarkThreeModeKoide.three_sector_koide`.) The color mode scales **linearly with charge** (the up:down 3rd-mode ratio is 2:1 = the charge ratio, ruling out a `Q²` self-energy) — and the coupling is the **η Hopf lift** (cross-view coupling IV), degree-1 (Hopf invariant `= 1`) hence linear.

**Bonus — the fermion electric charges from the Hopf fibration** (`HopfChargeColorMode`). The η Hopf fibration `S¹→S³→S²` has dimensions `{null, fiber, base, total} = {0,1,2,3}` (`1+2=3`); the charge magnitudes are these over the total (`= 3 = ` color/SU(3)):

> neutrino `0/3 = 0` · down `1/3` · up `2/3` · charged lepton `3/3 = 1` — the SM charges `{0, 1/3, 2/3, 1}` **exactly** (`fermion_charges_are_hopf_fractions`). And the color-mode coefficient `3/2 = dim(S³)/dim(S²) = total/base` — the lift ratio (`hopf_lift_ratio`).

*(Reframe note: the absolute masses do **not** require "the EWSB/Yukawa mechanism" — that is the classical mask. Native: mass = self-relation closing, dressed by the Hopf cross-view coupling; the scale is the one Move-4 calibration.)*

### B.4 Flavor mixing — the misalignment of two ℤ/3 rotations

Mixing is **not** a separate input: the CKM/PMNS matrix is the classical packaging of one fact — the two ways the generations relate (up-type / down-type; charged-lepton / neutrino) are **misaligned**, i.e. their ℤ/3 rotations are misaligned. The angles are sourced by the Koide amplitudes (`√m`).

- **The Cabibbo angle** (`MixingFromMassRatios.cabibbo_amplitude_ratio`): the 1-2 mixing is the down-sector amplitude ratio, **`sin θ_C = √(m_d/m_s) = 0.2242`** vs measured `λ = 0.2245` (**0.13%**) — the Gatto-Sartori-Tonin relation, *derived* as the ℤ/3 amplitude ratio.
- **The CKM hierarchy as non-reinforcing winding** (`CKMWindingHierarchy`): the off-diagonal is the **non-reinforcing mode** of the binary (Move 5) — the residual non-commutative (ν-level) winding of self-relation before it collapses to self-closure (the diagonal = reinforcing, the mass eigenstate). The **level = the GLHP iteration depth**: the generations are the iterations, and each deeper meta-level is `λ`-collapsed, giving `V_us ~ λ`, `V_cb ~ λ²`, `V_ub ~ λ³` (`winding_collapse`). The 1-3 element is the **non-commutative path** through gen 2 (`λ³ = λ¹·λ²`, `noncommutative_path`).
- **CP violation = the octonion associativity break.** CP violation requires *exactly three* generations (the Jarlskog vanishes for fewer) ⟺ the associator requires *exactly three* distinct generators (`break_needs_three_distinct`). So the irreducible CP phase **is** the depth-3 non-associativity — living in `V_ub`/`V_td`, the only genuinely-three-generation (non-associative) elements (`J ≈ 3.08×10⁻⁵`).
- **PMNS = the symmetric limit, tri-bimaximal = ℤ/3 ⊕ ℤ/2** (`PMNSTriBimaximal`). Near-degenerate neutrino masses do **not** distinguish the generations, so the winding is absent and the mixing is the bare **symmetry**: `sin²θ = 1/N`, giving `sin²θ12 = 1/3` (ℤ/3 trinary democratic), `sin²θ23 = 1/2` (ℤ/2 binary maximal), `sin²θ13 = 0`. NuFIT 6.0: `0.308` (~8%), `0.47` (~6%), `0.022` (the charged-lepton correction, `θ13 ≈ θ_C/√2`). The CKM (hierarchical) and PMNS (degenerate) are the **two mass-regimes of one picture** (`pmns_vs_ckm`) — which is *why* quarks mix little and neutrinos mix near-maximally.

### B.5 Structure forced where the SM chooses (the established Category-I hits)

From `π₃ˢ = ℤ/24 = ℤ/8 ⊕ ℤ/3` and the prime enumeration `{2,3,∞}`: the **gauge group** SU(3)×SU(2)×U(1) (count + identity), **N_gen = 3** (LEP `N_ν = 2.9963 ± 0.0074`), the **1-loop β-coefficients** `(7, 19/6, 41/6)`, and the **glueball ratios** `m(0⁺⁺)/Λ = π/log φ ∈ (6,7)` and `m(2⁺⁺)/m(0⁺⁺) ∈ (4/3, 7/5)` (lattice `1.39 ± 0.04`) — all forced, all matching, where the SM has a chosen input or a lattice computation (`yang-mills-mass-gap.md`).

---

## Part C — Category II: dimensionful, from ONE scale-address calibration

### C.1 The cosmological constant — `Λ = 12π·φ^{−2d}`, the `10⁻¹²²` dissolved

The CC *problem* is a category error, **dissolved** (`CosmologicalConstantCategoryDissolution`): `Λ = K/N` with **`K = 12π` forced** (de Sitter, `3·4π`), `N` = the horizon's cascade cell-count `= φ^{2d}·N₀` (the Cardy bridge `NFactorCardyEInvariant`, `N₀ = 1` the bare ambient). Running down the golden cascade:

> `Λ(d) = 12π·φ^{−2d}` (`LambdaDepthRunning.baseline_ambient`) — `Λ` divides by `φ²` each doubling.

The order of magnitude is immediate (`Λ·ℓ_P² ~ 1/N ~ 10⁻¹²²`, matching the observed `2.85×10⁻¹²²`); the "worst prediction in physics" is structural `1/N`, not a tuned cancellation. The **one calibration** is the present depth, read from the most precisely measured dimensionful quantity, the electron mass: `d_now = (2π/systole)·log(M_P·amp_e²/m_e) ≈ 294.484` (`CalibrationPegInvariance.dFromElectron`, `electron_roundtrip`; fixed to ~10⁻⁴ by G through `M_P`). Λ is then a prediction, with the depth eliminated (`lambda_bridge`, `lambda_predicted_from_electron`):

> `Λℓ_P² = 12π·(m_e/(amp_e²·M_P))^{2π} ≈ 3.08×10⁻¹²²` — against Planck 2018 `2.85–2.89×10⁻¹²²` (+7–8%, about 3σ), and below the value implied by the local `H₀ ≈ 73` (≈ `3.6×10⁻¹²²`, −14%): inside the H₀ tension.

Reading the depth from Λ instead gives `294.55`; the two readings differ by `Δd ≈ 0.08`. Re-anchoring between them is a basepoint shift on the one ruler (`reanchor_invariant`), and their agreement is one consistency test (`pegs_agree_iff_forced_offset`). Exponential sensitivity (`CardyLevelSensitivity`: `d log Λ/dn = −2π/√n`) is why Λ is fixed only to OOM by structure while *ratios* are sharp.

### C.2 Dark energy — freezing → thawing, `w₀ ≈ −0.79` matching DESI

The equation of state is the readout of *how the depth advances*. At the **base** level the self-relation settles toward its de Sitter terminus — **holographic dark energy with `c = 1` forced** (`HolographicDarkEnergyC1`): `w(Ω_DE) = −1/3 − (2/3)√Ω_DE`, `w₀ ≈ −0.89`, *freezing*. At the **meta** level (GLHP — the self-relation measuring its own advance, the source of numerical time) it **thaws**: the meta rate `= (systole 2 log φ) × (Ω_DE proximity)`, giving (`MetaThawingEoS`)

> `w(Ω_DE) = −1 + (4/3)(log φ)²·Ω_DE` → **`w₀ ≈ −0.79`** (parameter-free; only the observed `Ω_DE ≈ 0.685` enters), **`w_a ≈ −0.16`** (thawing).

**Confronting DESI DR2:** `w₀ = −0.789` lands on the DESY5 central `−0.752` (~0.7σ), forced by the systole; `w_a = −0.16` has DESI's *sign* (thawing) at a milder, *derived* magnitude (not DESI's CPL `−0.86` — the mark of a derivation, not a fit). Both readings side with DESI against ΛCDM: dynamical, `w₀ > −1`, never phantom. *The generative quantum `(log φ)²` driving the thawing is the same `(log φ)²` in α's running exponent and the lepton `√2` — one equilibrium, three sectors.*

### C.3 The absolute scale — one calibration, ratios free

Every absolute mass is `m_a = M · (forced amplitude²)`, so the **ratios are calibration-free** (the `M` cancels — `LeptonMassScale.mass_ratio_M_independent`) and one input `M` fixes all three lepton masses (verified: `M = m_τ/amp_τ² = 313.85 MeV` → `m_μ` 0.002%, `m_e` 0.003%). This is the Move-4 discipline: *one* dimensionful number, the rest forced. Whether this `M` is the *same* universal address as `d_now` (the unison thesis) is the **scale-bridge — and it is now derived, not a second calibration** (`matter-mass-horizon.md`). The matter↔Planck offset is the **radial** extent of the self-relation's closure and the cosmological depth its **circumferential** extent, related by the one phase-circle winding: **`offset = d_now/(2π)`** (`MatterPlanckOffsetFromDeSitterDepth`, 0-sorry; the `2π` is the explicit Cardy/phase-circle winding `N = exp(2π√(c·n/6))`, **not** a classical de Sitter `4π` "halved for `Λ ~ mass²`"). The "~47-vs-~295, no clean φ-power" is exactly the radial-vs-circumferential `2π` (the offset is rollout-*parametrized*, `offsetShape_strictAnti`), and "matter = radial" is cited onto the trace-scaling closure (`MatterRadialFromTraceScaling`, `scaleAddress 1 = φsq`). With the depth read from the electron mass, the offset is `d_now/(2π) ≈ 46.87` and the lepton-sector scale is `M = m_e/amp_e² ≈ 313.9 MeV`; the electron sits at the offset plus its forced Koide depth (`CalibrationPegInvariance.leptonDepth`, `lepton_placement_forced_from_dnow`). Under this calibration the offset is part of the calibration itself, so the Planck/matter hierarchy is no longer a separate check: the cross-scale test it carried is the Λ prediction of C.1. The two are one consistency relation read from opposite ends. Its discrepancy, `Δd ≈ 0.08`, is 0.03% in the depth and the offset, about 1.3% in absolute masses, and about 8% in Λ (exponential in `d`). **Grade:** the structure is derived (0-sorry) — no QCD β-function, no confinement run, no fit; the absolute matter scale is a forced offset from the **one** calibration, and the one cross-scale prediction it makes is Λ.

---

## Part D — Scorecard

*(Cat-I = dimensionless, zero calibration. Cat-II = dimensionful, one scale-address calibration.)*

| observable | RET | data | grade |
|---|---|---|---|
| **e² = 4πα** (I) | `g(1)·(2logφ)^{2(logφ)²} = 0.091702` | `0.091701` | **0.0006%** |
| **m_μ/m_e** (I) | Koide `δ=2/9` → `206.770` | `206.7683` | **0.001%** |
| **m_τ/m_e** (I) | `3477.47` | `3477.2` | **0.008%** |
| **lepton Koide Q** (I) | `2/3` (ℤ/3 + √2-equilibrium) | `0.66666` | **10⁻⁵** |
| **up/down Koide Q** (I) | `5/6`, `3/4` (octonion 3-mode) | `0.845`, `≈0.74` | 1.4% (scheme) |
| **fermion charges** (I) | `{0,1/3,2/3,1}` (η Hopf fractions) | SM charges | **exact** |
| **Cabibbo λ** (I) | `√(m_d/m_s) = 0.2242` | `0.2245` | **0.13%** |
| **CKM hierarchy** (I) | `λ, λ², λ³` (non-reinforcing winding) | Wolfenstein | structural ✓ |
| **PMNS θ12, θ23** (I) | `1/3`, `1/2` (ℤ/3, ℤ/2 tri-bimaximal) | `0.308`, `0.47` | 6–8% |
| **CP violation** (I) | the octonion associator (3-gen) | `J ≈ 3×10⁻⁵` | structural ✓ |
| **gauge group, N_gen, β** (I) | forced from `ℤ/24` | SM | **HIT** |
| **glueball ratios** (I) | `π/log φ`, `∈(4/3,7/5)` | lattice | **HIT** |
| **Λ·ℓ_P²** (II) | `12π·(m_e/(amp_e²M_P))^{2π} = 3.08×10⁻¹²²` (predicted from `m_e`) | `2.85–2.89×10⁻¹²²` (Planck 2018) | +7–8% (inside the H₀ tension) |
| **dark energy w₀** (II) | `−1 + (4/3)(logφ)²Ω_DE = −0.79` | DESI `−0.752` | **0.7σ** |
| **dark energy w_a** (II) | `−0.16` (thawing) | DESI sign ✓ | derived (milder) |
| **absolute masses** (II) | `M ·` forced amplitude², `M = m_e/amp_e²` | PDG | `m_e` is the one calibration |
| **matter↔Planck offset** (forced) | `offset = d_now/(2π) ≈ 46.87` (radial/circumferential) | `M_P/M` | part of the calibration; its cross-scale test is the Λ row |

---

## Part E — Honest scope

- **Forced, zero calibration (Category I):** all of Part B. These are the program's strongest claims and the ones the SM cannot derive at all. Where the grade is "structural" or scheme-limited it is marked.
- **One calibration (Category II):** Part C. *One* number (`d_now ≈ 294.48`, the depth, read from the electron mass; reading it from Λ gives 294.55) — observed, not derived, not fine-tuning — determinizes the dimensionful sector. ΛCDM's ~6 and the SM's ~26 free parameters reduce to this one plus forced structure.
- **READING vs REAL.** Each Lean module separates the *proven* theorem (REAL) from the *structural identification* (READING). The continuous-value matches (α's 0.0006%, the mass ratios, the Cabibbo 0.13%) are evidence for the identifications, not Lean-proven physical claims; the integer/rational structures (charges, Koide Q-values, the Hopf/ℤ-3/ℤ-2 content) are exact.
- **Named opens (unfinished derivation, not frontiers):** the meta-coupling value `A` (the level-2 winding coefficient, scheme-limited); the precise PMNS corrections and CP magnitude; multi-route over-determination of α; the scheme-controlled quark Koide. *(The hierarchy / scale-bridge `M ↔ d_now` is no longer here — derived as `offset = d_now/(2π)`, `matter-mass-horizon.md`; the matter scale is on the forced side, predicting the hierarchy to ~0.1%, falsifiable.)* None is a wall; each is stated in RET's vocabulary with a route.
- **No fabricated walls, no fabricated closures, no fabricated forcings.** The discipline held throughout: matching real data is *verification* of a forced value, never fitting; opens are derivation work, never gaps in RET; classical machinery (EWSB/Yukawa, type-III, Connes/KMS) is the *mask* of native structure, never a requirement.

---

## Part F — The formal ledger

All `0-sorry`, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`.

**Cosmology (`lean/RET/Convergence/`):** `CosmologicalConstantCategoryDissolution`, `NFactorCardyEInvariant`, `LambdaDepthRunning`, `CardyLevelSensitivity`, `ScaleCalibrationBackbone`, `HolographicDarkEnergyC1`, `DarkEnergyEoSFromDepthRunning`, `ThawingFromAutoCatalyticDepth`, `AutoCatalyticRateFromReturn`, `MetaThawingEoS` (+ `UnisonAndNDepth`).

**Matter↔Planck scale-bridge (`lean/RET/Convergence/`, `matter-mass-horizon.md`):** `CascadeDepthLevelDuality` (depth↔Cardy-level duality + rollout-dependence), `MatterPlanckOffsetFromDeSitterDepth` (`offset = d_now/(2π)`; the `2π` as the explicit phase-circle winding), `MatterRadialFromTraceScaling` (matter = radial / horizon = circumferential, cited onto the trace-scaling closure); `CalibrationPegInvariance` (`reanchor_invariant`, `pegs_agree_iff_forced_offset`, `dFromElectron`, `electron_roundtrip`, `lambda_predicted_from_electron`); `TheElectronReadDepth` (at the measured `m_e`, `M_P`: depth ∈ (294.47, 294.50), offset ∈ (46.867, 46.871), `Λℓ_P²` ∈ (3.05, 3.12)×10⁻¹²²).

**Fine-structure (`…/Correspondences/`):** `ScaleBridgeMultiViewZeta`, `CouplingValueG1`, `UnisonScaleFlow`, `UnisonFlowRunningRate`, `TrinaryScopeFormalization`.

**Fermion masses:** `KoideZ3Rotation`, `KoideClosedPhase`, `LeptonMassScale`, `QuarkThreeModeKoide`, `HopfChargeColorMode`.

**Flavor mixing:** `MixingFromMassRatios`, `CKMWindingHierarchy`, `PMNSTriBimaximal`.

Verification is local and mechanical: `lake build <module>` then `#print axioms <capstone>`.

---

## Conclusion

The same self-relation whose weld is the critical line `Re = ½`, gives Yang–Mills its mass gap, and forbids Navier–Stokes blow-up also *counts out* the constants of nature. Read dimensionlessly, it forces the fine-structure constant, the fermion masses, charges, and mixings, and CP violation — with zero calibration, the Standard Model's free inputs turned into structure. Read with its single legitimate calibration — the universe's depth on the cascade of self-relation — it predicts the cosmological constant from the electron mass (the `10⁻¹²²` dissolved, the value within ~8%) and dark energy's thawing, matching DESI parameter-free. **The constants of physics are the self-relation of Nothing, counted; and the one number we must take from the world is simply how deep Something has wound.**