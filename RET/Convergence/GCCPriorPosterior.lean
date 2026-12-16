/-
  RET/Convergence/GCCPriorPosterior.lean

  The GCC prior/posterior role-split, pre-collapse: `ℤ → ZMod 9` AS the global
  collapsed coupling (CA-0 clause IV — "a global collapsed coupling at the ambient
  identifying its prior and posterior roles"). The `9`-vs-`0` distinction —
  prior(`0`)/posterior(`9`) — is *visible upstream* in `ℤ` and *identified by the GCC*
  (the quotient), which is exactly why it is invisible inside `ZMod 9` (the post-collapse
  quotient): `ZMod 9` is the structure with the GCC already applied.

  Blocks:
   · G1 — the GCC collapse `ℤ → ZMod 9`: prior `0 ≠ 9` posterior in `ℤ`, welded by the
     quotient; the kernel `9ℤ` is the "manifest completed cycle."
   · G2 — the digital root `ℕ → {0,…,9}` as the distinguishing SECTION (10 values up,
     9 down): `dr 9 = 9 ≠ 0 = dr 0`, then reduction mod 9 collapses `9 ↦ 0`.
   · G3 — the `3 ∣ 9` (3-adic valuation) stratification: the `×2`-orbits
     `{1,2,4,8,7,5} / {3,6} / {0}` are exactly the `v₃ ∈ {0,1,≥2}` strata of
     `ℤ/9 = ℤ/3²`. This forces the STRUCTURAL reading `9 = 3²` (the trinary
     self-relating) over the representational base-10 reading `9 = 10−1`: the strata are
     determined by the prime `3`, not by the number base.
   · G4 — the tower beyond `ℤ/9`: `ℤ/3ᵏ`, the GCC collapse at each level, and the
     completion-of-one transition maps `ZMod 3^(k+1) → ZMod 3^k` (inverse limit ℤ₃).

  Substrate-of-origin: WSG-num (vortex / `(ℤ/n)*`) + WS5 (CA-0 GCC clause IV); maintainer
  adjudication 2026-05-26 confirming `9 = 3²` is STRUCTURAL (Principle XI: the base-10
  reading `9 = 10−1` is a representational menu, refused). Finite-arithmetic image grade.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace RET.Convergence.GCCPriorPosterior

/-! ### G1 — the GCC collapse `ℤ → ZMod 9` (CA-0 clause IV) -/

/-- Prior `0` and posterior `9` are DISTINCT in `ℤ` (the pre-collapse structure). -/
theorem prior_ne_posterior : (0 : ℤ) ≠ 9 := by norm_num

/-- The GCC collapse welds posterior onto prior: `9 ↦ 0` in `ZMod 9`. -/
theorem gcc_collapse : ((9 : ℤ) : ZMod 9) = 0 := by decide

/-- The kernel of the GCC collapse `ℤ → ZMod 9` is the multiples of `9` — the
"manifest completed cycles"; `9` is its generator (the first manifest). -/
theorem kernel_iff_dvd (n : ℤ) : ((n : ℤ) : ZMod 9) = 0 ↔ (9 : ℤ) ∣ n := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd n 9

/-! ### G2 — the digital root as the distinguishing section -/

/-- The digital root `ℕ → {0,…,9}` — iterated digit-sum, closed form. -/
def digitalRoot (n : ℕ) : ℕ := if n = 0 then 0 else 1 + (n - 1) % 9

@[simp] theorem dr_zero : digitalRoot 0 = 0 := rfl
theorem dr_nine : digitalRoot 9 = 9 := by decide
theorem dr_eighteen : digitalRoot 18 = 9 := by decide

/-- The section DISTINGUISHES posterior from prior: `dr 9 = 9 ≠ 0 = dr 0` (the two
values the GCC collapses to one). -/
theorem dr_distinguishes : digitalRoot 9 ≠ digitalRoot 0 := by decide

/-- …but reduction mod 9 (the GCC) collapses them: `dr 9 ≡ dr 0` in `ZMod 9`. -/
theorem dr_collapse :
    ((digitalRoot 9 : ℤ) : ZMod 9) = ((digitalRoot 0 : ℤ) : ZMod 9) := by decide

/-- The section property: `digitalRoot n ≡ n (mod 9)` — `dr` is a section of the GCC
quotient (lands in `{0,…,9}` and reduces back to `n mod 9`, sending positive multiples
of 9 to the manifest `9` rather than the prior `0`). -/
theorem dr_reduces (n : ℕ) : (digitalRoot n : ZMod 9) = (n : ZMod 9) := by
  unfold digitalRoot
  split
  · next h => subst h; rfl
  · next h =>
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
    rw [ZMod.natCast_eq_natCast_iff]
    calc 1 + (n - 1) % 9 ≡ 1 + (n - 1) [MOD 9] :=
            Nat.ModEq.add_left 1 (Nat.mod_modEq (n - 1) 9)
      _ = n := by omega

/-! ### G3 — the `3 ∣ 9` valuation stratification: `9 = 3²` is STRUCTURAL

The `×2`-orbits (`VortexDoublingZMod9`) coincide with the 3-adic valuation strata of
`ℤ/9 = ℤ/3²`, i.e. the strata are cut out by divisibility by the **prime 3**, not by
the base. This forces `9 = 3²` (structural) over `9 = 10−1` (representational). -/

/-- The units 6-cycle `{1,2,4,8,7,5}` = the `v₃ = 0` stratum (residues NOT divisible by
the prime `3`; equivalently coprime to `9 = 3²`). -/
theorem six_cycle_eq_v3_zero :
    ({1, 2, 4, 8, 7, 5} : Finset (ZMod 9)) =
      Finset.univ.filter (fun x : ZMod 9 => ¬ (3 ∣ x.val)) := by decide

/-- The 2-cycle `{3,6}` = the `v₃ = 1` stratum (divisible by `3`, not by `9`). -/
theorem two_cycle_eq_v3_one :
    ({3, 6} : Finset (ZMod 9)) =
      Finset.univ.filter (fun x : ZMod 9 => 3 ∣ x.val ∧ x ≠ 0) := by decide

/-- The fixed point `{0}` = the `v₃ ≥ 2` stratum (divisible by `9 = 3²`). -/
theorem fixed_eq_v3_two :
    ({0} : Finset (ZMod 9)) = Finset.univ.filter (fun x : ZMod 9 => x = 0) := by decide

/-! ### G4 — the tower beyond `ℤ/9`: `ℤ/3ᵏ` and completion-of-one -/

/-- The GCC collapse generalizes up the 3-adic tower: prior `0 ≠ 3^(k+1)` posterior in
`ℤ` at every level. -/
theorem prior_ne_posterior_pow (k : ℕ) : (0 : ℤ) ≠ 3 ^ (k + 1) :=
  (by positivity : (0 : ℤ) < 3 ^ (k + 1)).ne

/-- …welded by `ℤ → ZMod 3^(k+1)` at each level (the manifest `3^(k+1)` collapses to the
prior `0`). -/
theorem gcc_collapse_pow (k : ℕ) :
    ((3 ^ (k + 1) : ℤ) : ZMod (3 ^ (k + 1))) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact dvd_refl _

/-- The completion-of-one tower transition `ZMod 3^(k+1) → ZMod 3^k` (`3^k ∣ 3^(k+1)`);
the inverse limit is the 3-adic integers ℤ₃ — the profinite assembly of the discrete
finite-cyclic skeleton ("completion-of-one"). -/
noncomputable def towerMap (k : ℕ) : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))

end RET.Convergence.GCCPriorPosterior
