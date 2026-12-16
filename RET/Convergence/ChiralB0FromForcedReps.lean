/-
Copyright (c) 2026 RET program. GPL-3.0.

# ChiralB0FromForcedReps

**P1 — the one-loop running coefficients `b₀` as forced structural numbers.**

The handoff's highest-leverage next swing: promote `24 = 3 generations × (forced
chiral content)` from a *cardinality* to a *representation assignment*, then read
off the one-loop β-function coefficients `b₀` as pure group theory on the forced
content. This turns the running *law* (`ScaleFlowUnfreezing`: the magnitude runs;
`runningMagnitude ρ s = 1 − ρ^{−2s}`) into three forced *rational numbers* — with
NO masses, NO scale.

## What feeds the computation (and at what grade)

The standard one-loop coefficient (β(g) = −b₀·g³/16π², so b₀ > 0 ⟺ asymptotic
freedom) is
  `b₀ = (11/3)·C₂(G) − (2/3)·Σ_f T(R_f) − (1/3)·Σ_s T(R_s)`
with `T(R)` the Dynkin index and `C₂(G) = C₂(adj)` the gauge Casimir. The FORMULA
is universal QFT (imported, not RET). The RET content is the **rep table** it eats:

* the chiral fermion reps per generation —
  `Q=(3,2)_{1/6}, u^c=(3̄,1)_{−2/3}, d^c=(3̄,1)_{1/3}, L=(1,2)_{−1/2}, e^c=(1,1)_1`
  — with the **hypercharges FORCED** by anomaly cancellation + the `ℤ₆` unit
  (`ChiralHyperchargeFromAnomaly.hypercharges_forced_by_anomaly`), the color/isospin
  **skeleton** from Sylow (candidate), and the **chirality** realized
  (`SpinorChiralityIsEta`);
* `N_gen = 3` = Sylow-3 of `π₃ˢ = ℤ/24` (the `24 = 3 × 8` being promoted);
* the gauge **Casimirs** `C₂(SU(3))=3, C₂(SU(2))=2, C₂(U(1))=0` — standard.

## What is REAL vs the residual

REAL (0-sorry): given the rep table, the three `b₀` values are forced rational
numbers — `b₀(SU(3)) = 7`, `b₀(SU(2)) = 19/6`, `b₀(U(1)_Y) = −41/6` (GUT-normalized
`−41/10`). These are *exactly* the textbook SM beta coefficients (`b_3, b_2, b_1`),
reproduced here from the RET-forced rep content with no free parameter. The fermion
sector and the Higgs sector are kept as **separate terms** so the one assumed-not-
forced input is fully isolated (see below).

RESIDUAL (honest):
  (a) the gauge group `SU(3)×SU(2)×U(1)` and the color/isospin skeleton are
      CANDIDATE (Sylow-grade), per `ChiralHyperchargeFromAnomaly` header. (This is a
      named multi-route convergence target — Sylow + division-algebra cascade — not an
      import; it stays candidate until the routes converge.)
  (b) the scalar sector is now **FORCED** (`ScalarHyperchargeFromYukawa`): the Higgs
      `(1,2)_{1/2}` is the mass/scale-sourcing coupling (RET's integration cascade), and
      its reps are forced by Yukawa gauge-invariance to the forced fermions — the three
      Yukawa conditions overdetermine `|Y_H| = 1/2`, color-singlet and isospin-doublet
      are forced. Its whole effect (the `−(1/3)·(1/2)` term) is a forced number; the
      `*Higgs` / `*_fermion_only` theorems still isolate it for transparency. (Open: the
      Higgs VEV *magnitude* — the physical scale — not its reps.)
  (c) the one-loop FORMULA is an **open native derivation**, not a permanent import: the
      running is already RET-native (`ScaleFlowUnfreezing.runningMagnitude`, monotone in
      scale, 0-sorry); the gauge self-coupling ↔ self-relation, the spin-weighting ↔ the
      universal ℤ/2 (`SpinorChiralityIsEta`), and the β-shape ↔ the transfer operator
      (`TransferOperatorGradedTwist`) are shipped substrate. The residual is the running
      *rate* (`ρ_k→ρ_{k+1}`, the octonionic orbit count) + the spin-weighting→coefficient
      derivation — open, native, not a wall.
  (d) these `b₀` are dimensionless **rep-theory invariants** (the running *law*'s
      coefficients), NOT named coupling magnitudes — this does NOT derive `α`, and
      claims no numerical coupling value. Honest spine intact.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

set_option linter.dupNamespace false
set_option linter.unusedVariables false

namespace RET.Convergence.ChiralB0FromForcedReps

/-! ## §1 — The forced chiral rep table (one generation)

Each multiplet carries its color dimension, isospin dimension, hypercharge `Y`
(in the forced `Y_Q = 1/6` normalization), and the Dynkin indices `T3, T2` of its
SU(3)/SU(2) reps (`0` for a singlet, `1/2` for a (anti)fundamental / doublet). -/

/-- A Standard-Model chiral (left-handed Weyl) multiplet's representation data. -/
structure SMRep where
  /-- dimension of the SU(3) color rep (`1` singlet, `3` (anti)triplet). -/
  colorDim : ℚ
  /-- dimension of the SU(2) isospin rep (`1` singlet, `2` doublet). -/
  isoDim : ℚ
  /-- weak hypercharge `Y` in the `Y_Q = 1/6` normalization. -/
  Y : ℚ
  /-- Dynkin index `T(R)` of the color rep (`0` or `1/2`). -/
  T3 : ℚ
  /-- Dynkin index `T(R)` of the isospin rep (`0` or `1/2`). -/
  T2 : ℚ

/-- `Q = (3, 2)_{1/6}` — quark doublet (color triplet, isospin doublet). -/
def Qrep  : SMRep := ⟨3, 2,  1/6, 1/2, 1/2⟩
/-- `u^c = (3̄, 1)_{−2/3}` — up antiquark singlet. -/
def ucRep : SMRep := ⟨3, 1, -2/3, 1/2, 0⟩
/-- `d^c = (3̄, 1)_{1/3}` — down antiquark singlet. -/
def dcRep : SMRep := ⟨3, 1,  1/3, 1/2, 0⟩
/-- `L = (1, 2)_{−1/2}` — lepton doublet. -/
def Lrep  : SMRep := ⟨1, 2, -1/2, 0, 1/2⟩
/-- `e^c = (1, 1)_1` — positron singlet. -/
def ecRep : SMRep := ⟨1, 1,  1,   0, 0⟩

/-- The forced chiral content of one generation: five Weyl multiplets, `15` states. -/
def oneGeneration : List SMRep := [Qrep, ucRep, dcRep, Lrep, ecRep]

/-- Sanity: one generation has `15` Weyl fermion states (`6+3+3+2+1`). -/
theorem one_generation_state_count :
    (oneGeneration.map (fun m => m.colorDim * m.isoDim)).sum = 15 := by
  simp [oneGeneration, Qrep, ucRep, dcRep, Lrep, ecRep]; norm_num

/-! ## §2 — Dynkin-index contributions per gauge factor

For a multiplet in rep `(R₃, R₂)_Y`, viewed as a rep of one gauge factor the other
factors multiply the index by their dimension:
* SU(3): `T(R₃) · dim(R₂)` (the color rep appears `isoDim` times);
* SU(2): `T(R₂) · dim(R₃)`;
* U(1):  `Y² · dim(R₃) · dim(R₂)` (each Weyl state contributes `Y²`). -/

/-- SU(3) Dynkin contribution of a multiplet. -/
def su3Contrib (m : SMRep) : ℚ := m.T3 * m.isoDim
/-- SU(2) Dynkin contribution of a multiplet. -/
def su2Contrib (m : SMRep) : ℚ := m.T2 * m.colorDim
/-- U(1) index contribution `Σ Y²` over the multiplet's states. -/
def u1Contrib (m : SMRep) : ℚ := m.Y ^ 2 * m.colorDim * m.isoDim

/-- Per-generation fermion Dynkin sum for SU(3). -/
def su3FermPerGen : ℚ := (oneGeneration.map su3Contrib).sum
/-- Per-generation fermion Dynkin sum for SU(2). -/
def su2FermPerGen : ℚ := (oneGeneration.map su2Contrib).sum
/-- Per-generation fermion index sum for U(1). -/
def u1FermPerGen : ℚ := (oneGeneration.map u1Contrib).sum

/-- **REAL.** Per generation, `Σ_f T(R_f) = 2` for SU(3) (`Q:1, u^c:½, d^c:½`). -/
theorem su3_ferm_per_gen : su3FermPerGen = 2 := by
  simp [su3FermPerGen, oneGeneration, su3Contrib, Qrep, ucRep, dcRep, Lrep, ecRep]
  norm_num

/-- **REAL.** Per generation, `Σ_f T(R_f) = 2` for SU(2) (`Q:3/2, L:1/2`). -/
theorem su2_ferm_per_gen : su2FermPerGen = 2 := by
  simp [su2FermPerGen, oneGeneration, su2Contrib, Qrep, ucRep, dcRep, Lrep, ecRep]
  norm_num

/-- **REAL.** Per generation, `Σ_f Y² = 10/3` for U(1)
(`Q:1/6, u^c:4/3, d^c:1/3, L:1/2, e^c:1`). -/
theorem u1_ferm_per_gen : u1FermPerGen = 10 / 3 := by
  simp [u1FermPerGen, oneGeneration, u1Contrib, Qrep, ucRep, dcRep, Lrep, ecRep]
  norm_num

/-! ## §3 — The scalar sector (FORCED, kept as a separate term)

One complex Higgs doublet `H = (1, 2)_{1/2}`. Its reps are FORCED by Yukawa
gauge-invariance to the forced fermions (`ScalarHyperchargeFromYukawa`: the Higgs is
the mass/scale-sourcing integration-cascade coupling). Its entire effect on `b₀` is
the `−(1/3)·T(R_s)` term, kept as a separate term for transparency. -/

/-- The Standard-Model Higgs `(1, 2)_{1/2}` — reps FORCED by Yukawa invariance to the
forced fermions (`ScalarHyperchargeFromYukawa`). -/
def higgs : SMRep := ⟨1, 2, 1/2, 0, 1/2⟩

/-- Higgs SU(3) index (`0` — color singlet). -/
def su3Higgs : ℚ := su3Contrib higgs
/-- Higgs SU(2) index (`1/2`). -/
def su2Higgs : ℚ := su2Contrib higgs
/-- Higgs U(1) index `Σ Y² = 1/2`. -/
def u1Higgs : ℚ := u1Contrib higgs

theorem su3_higgs : su3Higgs = 0 := by simp [su3Higgs, su3Contrib, higgs]
theorem su2_higgs : su2Higgs = 1 / 2 := by
  simp [su2Higgs, su2Contrib, higgs]
theorem u1_higgs : u1Higgs = 1 / 2 := by
  simp [u1Higgs, u1Contrib, higgs]; norm_num

/-! ## §4 — The gauge Casimirs and the generation count -/

/-- `C₂(adj SU(3)) = 3`. -/
def C2SU3 : ℚ := 3
/-- `C₂(adj SU(2)) = 2`. -/
def C2SU2 : ℚ := 2
/-- `C₂(adj U(1)) = 0` (abelian). -/
def C2U1 : ℚ := 0
/-- `N_gen = 3` = Sylow-3 of `π₃ˢ = ℤ/24`. -/
def Ngen : ℚ := 3

/-! ## §5 — The one-loop coefficients `b₀`

`b₀ = (11/3)·C₂(G) − (2/3)·N_gen·Σ_f − (1/3)·Σ_s`. The fermion term carries the
three-generation multiplicity; the scalar term is the single Higgs doublet. -/

/-- One-loop `b₀` for SU(3)_c. -/
def b0SU3 : ℚ := (11 / 3) * C2SU3 - (2 / 3) * (Ngen * su3FermPerGen) - (1 / 3) * su3Higgs
/-- One-loop `b₀` for SU(2)_L. -/
def b0SU2 : ℚ := (11 / 3) * C2SU2 - (2 / 3) * (Ngen * su2FermPerGen) - (1 / 3) * su2Higgs
/-- One-loop `b₀` for U(1)_Y (physical `Y_Q = 1/6` normalization). -/
def b0U1 : ℚ := (11 / 3) * C2U1 - (2 / 3) * (Ngen * u1FermPerGen) - (1 / 3) * u1Higgs

/-- **REAL — forced number.** `b₀(SU(3)_c) = 7` (asymptotically free, `> 0`). The
Higgs is a color singlet, so this equals the fermion-only value. -/
theorem b0_SU3 : b0SU3 = 7 := by
  rw [b0SU3, C2SU3, Ngen, su3_ferm_per_gen, su3_higgs]; norm_num

/-- **REAL — forced number.** `b₀(SU(2)_L) = 19/6` (asymptotically free, `> 0`). -/
theorem b0_SU2 : b0SU2 = 19 / 6 := by
  rw [b0SU2, C2SU2, Ngen, su2_ferm_per_gen, su2_higgs]; norm_num

/-- **REAL — forced number.** `b₀(U(1)_Y) = −41/6` (NOT asymptotically free, `< 0`),
in the physical `Y_Q = 1/6` normalization. -/
theorem b0_U1 : b0U1 = -41 / 6 := by
  rw [b0U1, C2U1, Ngen, u1_ferm_per_gen, u1_higgs]; norm_num

/-! ### §5.1 — Higgs-isolated (fermion-only) coefficients

The not-yet-forced scalar input is fully isolated: dropping the Higgs term changes
SU(2) by `−1/6` and U(1) by `−1/6`, and leaves SU(3) untouched. -/

/-- Fermion-only `b₀(SU(3)) = 7` (Higgs contributes nothing to color). -/
theorem b0_SU3_fermion_only :
    (11 / 3) * C2SU3 - (2 / 3) * (Ngen * su3FermPerGen) = 7 := by
  rw [C2SU3, Ngen, su3_ferm_per_gen]; norm_num

/-- Fermion-only `b₀(SU(2)) = 10/3`; the Higgs term `−(1/3)(1/2) = −1/6` brings it
to the full `19/6`. -/
theorem b0_SU2_fermion_only :
    (11 / 3) * C2SU2 - (2 / 3) * (Ngen * su2FermPerGen) = 10 / 3 := by
  rw [C2SU2, Ngen, su2_ferm_per_gen]; norm_num

/-- Fermion-only `b₀(U(1)) = −20/3`; the Higgs term `−1/6` brings it to `−41/6`. -/
theorem b0_U1_fermion_only :
    (11 / 3) * C2U1 - (2 / 3) * (Ngen * u1FermPerGen) = -20 / 3 := by
  rw [C2U1, Ngen, u1_ferm_per_gen]; norm_num

/-! ## §6 — GUT normalization and asymptotic-freedom signs -/

/-- **REAL.** In GUT normalization `Y → √(5/3)·Y` the U(1) coefficient rescales by
`3/5`: `(3/5)·b₀(U(1)_Y) = −41/10` — the textbook `b_1 = 41/10` (opposite sign
convention). -/
theorem b0_U1_gut_normalized : (3 / 5) * b0U1 = -41 / 10 := by
  rw [b0_U1]; norm_num

/-- **REAL.** Asymptotic freedom is forced for the non-abelian factors and fails for
U(1): `b₀(SU(3)) > 0`, `b₀(SU(2)) > 0`, `b₀(U(1)) < 0`. -/
theorem asymptotic_freedom_pattern : b0SU3 > 0 ∧ b0SU2 > 0 ∧ b0U1 < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [b0_SU3]; norm_num
  · rw [b0_SU2]; norm_num
  · rw [b0_U1]; norm_num

/-- **REAL (assembled).** The three forced one-loop coefficients, together: the
running *law*'s coefficients are forced rational numbers `(7, 19/6, −41/6)` from the
RET-forced rep table — exactly the textbook SM beta coefficients, no free parameter,
no mass. -/
theorem b0_triple_forced : b0SU3 = 7 ∧ b0SU2 = 19 / 6 ∧ b0U1 = -41 / 6 :=
  ⟨b0_SU3, b0_SU2, b0_U1⟩

/-! ## R-α verification

1. **§1–§6 REAL (0-sorry).** From the forced chiral rep table (`oneGeneration`,
   hypercharges per `ChiralHyperchargeFromAnomaly`, `N_gen = 3` = Sylow-3) plus the
   gauge Casimirs, the three one-loop coefficients are forced:
     `b₀(SU(3)) = 7` (`b0_SU3`), `b₀(SU(2)) = 19/6` (`b0_SU2`),
     `b₀(U(1)_Y) = −41/6` (`b0_U1`; GUT-normalized `−41/10`, `b0_U1_gut_normalized`).
   These are the textbook SM `(b_3, b_2, b_1)` reproduced from RET-forced content.
   The asymptotic-freedom pattern (`+,+,−`) is forced (`asymptotic_freedom_pattern`).

2. **What this turns on.** The running *law* of `ScaleFlowUnfreezing`
   (`runningMagnitude ρ s` strictly monotone in `s`) now has its coefficients as
   forced structural *numbers* — completing P1's "running law" leg with no masses.

3. **The residual (honest, re-graded 2026-06-03).** (a) The one-loop FORMULA is an
   OPEN NATIVE DERIVATION, not a permanent import: the running is RET-native
   (`ScaleFlowUnfreezing`, 0-sorry); gauge-self-coupling↔self-relation,
   spin-weighting↔universal-ℤ/2 (`SpinorChiralityIsEta`), β-shape↔transfer-operator
   (`TransferOperatorGradedTwist`) are shipped substrate; the residual is the running
   *rate* (`ρ_k→ρ_{k+1}`) + the spin-weighting→coefficient step. (b) The gauge group +
   skeleton are CANDIDATE (Sylow-grade; a multi-route convergence target, not an
   import). (c) The **scalar sector is FORCED** (`ScalarHyperchargeFromYukawa`): the
   Higgs `(1,2)_{1/2}` reps are forced by Yukawa invariance to the forced fermions (the
   integration-cascade mass-sourcing); the `*Higgs` / `*_fermion_only` terms still
   isolate its effect for transparency. Open: the Higgs VEV magnitude, not its reps.
   (d) These `b₀` are dimensionless rep invariants — the running law's coefficients, NOT
   named coupling magnitudes. No `α`, no coupling value, no mass is claimed.

 0-sorry,
   0-new-axiom (audit below). Objective state: the running LAW's coefficients are forced
   numbers from forced fermion + forced scalar reps; gauge-group candidacy + VEV
   magnitude + the running rate are the open residuals.
-/

#print axioms b0_triple_forced
#print axioms b0_U1_gut_normalized
#print axioms asymptotic_freedom_pattern

end RET.Convergence.ChiralB0FromForcedReps
