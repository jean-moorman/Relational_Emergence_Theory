/-
  RET/Convergence/VortexDoublingZMod9.lean

  The vortex doubling circuit on (ℤ/9)*, 0-sorry — the finite-cyclic origin of
  the whole thread.

  Context (substrate). WSG-num's grounded "vortex residue" is the standard-math
  core of Rodin's vortex mathematics: multiplication-by-a-primitive-root on
  (ℤ/n)* as a discrete toroidal flow. The canonical example is the doubling
  circuit 1 → 2 → 4 → 8 → 7 → 5 (mod 9) — the powers of 2 in (ℤ/9)*. Since this is
  the height-1 / (ℤ/n)* finite-cyclic substrate that grounds Component I and the
  height-1 power-operation coherence (see `AdamsPsiHeight1Coherence`), this module
  pins it as a 0-sorry fact.

  Substrate-of-origin: WSG-num (vortex / (ℤ/n)* residue, mult-by-primitive-root
  toroidal flow); standard math (cyclic group (ℤ/9)*, primitive root 2).

  Honest-scope: ships the finite decidable facts about the doubling circuit. The
  "discrete toroidal flow dual to the continuous modular flow" reading (Q-WSG-num.11
  / Q-WSG-num.30) is candidate/substrate-shape at WS5/WS17, not here.
-/

import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.VortexDoublingZMod9

/-- The doubling circuit: the powers 2⁰…2⁵ in ℤ/9 are 1, 2, 4, 8, 7, 5. -/
theorem doubling_cycle :
    (List.range 6).map (fun i => (2 : ZMod 9) ^ i) = [1, 2, 4, 8, 7, 5] := by decide

/-- The six elements of the circuit are distinct (the orbit has length 6). -/
theorem doubling_cycle_nodup : ([1, 2, 4, 8, 7, 5] : List (ZMod 9)).Nodup := by decide

/-- Period 6: the circuit closes — 2⁶ ≡ 1 (mod 9). -/
theorem doubling_period : (2 : ZMod 9) ^ 6 = 1 := by decide

/-- 2 does not return to 1 before step 6 — so its multiplicative order is exactly
    6 = φ(9). Together with `doubling_period` this says 2 is a primitive root mod 9
    and ⟨2⟩ = (ℤ/9)*. -/
theorem doubling_no_early_return :
    (List.range 6).all (fun i => i == 0 || (2 : ZMod 9) ^ i != 1) = true := by decide

/-- |(ℤ/9)*| = 6 — the doubling-circuit length equals the unit-group order, so the
    circuit exhausts (ℤ/9)*. -/
theorem card_units_zmod9 : Fintype.card (ZMod 9)ˣ = 6 := by decide

/-! ### The full ×2 orbit decomposition of ℤ/9 (the intra-coherence digit cycles)

Beyond the units circuit, the doubling map `×2` decomposes all of ℤ/9 into three
orbits, which the program reads as the finite-cyclic intra-coherence strata
(maintainer assignment, 2026-05-26):

  · `{1, 2, 4, 8, 7, 5}` — the units 6-cycle = the **discrete** stratum;
  · `{3, 6}`             — the non-unit 2-cycle = the **spectral-dual** stratum;
  · `{0}`                — the fixed point = the **ambient** (GCC).

Cardinalities `6 + 2 + 1 = 9` exhaust ℤ/9. (The base-10 digital-root `9`-vs-`0`
manifest/posterior-vs-empty/prior distinction collapses in ZMod 9, where `9 = 0`; that
prior/posterior reading is GCC substrate, not formalized here.) -/

/-- The `{3, 6}` two-cycle: `×2` maps `3 ↦ 6 ↦ 3` (the spectral-dual stratum — the
non-unit, non-zero residues). -/
theorem mul_two_cycle_3_6 : (2 * 3 : ZMod 9) = 6 ∧ (2 * 6 : ZMod 9) = 3 := by decide

/-- The fixed point `0` (the ambient / GCC): `×2` fixes `0`. -/
theorem mul_two_fix_zero : (2 * 0 : ZMod 9) = 0 := by decide

/-- The three ×2-orbits partition ℤ/9: `{0} ⊔ {3,6} ⊔ {1,2,4,8,7,5} = univ` — ambient
⊔ spectral-dual 2-cycle ⊔ discrete units 6-cycle. -/
theorem zmod9_orbit_partition :
    (({0} : Finset (ZMod 9)) ∪ {3, 6}) ∪ {1, 2, 4, 8, 7, 5} = Finset.univ := by decide

/-- The orbit cardinalities `1 + 2 + 6 = 9` exhaust ℤ/9. -/
theorem zmod9_orbit_cardinalities :
    ({0} : Finset (ZMod 9)).card = 1 ∧ ({3, 6} : Finset (ZMod 9)).card = 2 ∧
      ({1, 2, 4, 8, 7, 5} : Finset (ZMod 9)).card = 6 := by decide

end RET.Convergence.VortexDoublingZMod9
