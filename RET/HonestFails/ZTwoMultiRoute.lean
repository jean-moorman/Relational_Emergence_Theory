/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.HonestFails.ZTwoMultiRoute — Pending-Mathlib4-Infrastructure ℤ/2 Routes Registry

The over-determination atlas v0.1 (`drafts/2026-05-20_overdetermination-atlas/ATLAS_V0.1.md`)
identifies ~22 independent strata routes converging on ℤ/2. The
companion module `RET.Convergence.ZTwoMultiRoute` ships 6 of those routes
at WS13-of-origin Lean shipping floor (R-1 Move5, R-2 ZTwo multiplicative,
R-3 Perm(Fin 2), R-4 Perm(Unit⊕Unit), R-5 ZMod 2 modular, R-6 Octant
orientation-axis image). This module is the **honest-fails registry** for
the remaining ~16 atlas-v0.1 ℤ/2 cells whose machine-checkable witness
requires Mathlib4 infrastructure that is not yet at HEAD.

Per `RET.HonestFails.README` discipline:
- **statement-level scaffold**: registry-only (this module proves nothing
  about ℤ/2; it enumerates the pending cells with their named Mathlib4
  gaps so the registry itself is 0-sorry);
- **iteration record**: per-cell inline docstring naming the Mathlib4
  infrastructure required and the WS substrate-owner citation;
- **named blockers**: each cell carries `@blocker: LMIL-{tag}` references
  per WS13 §60 LMIL ledger v0.2;
- **paper-math claim status preservation**: each cell's underlying ℤ/2
  derivation retains its substrate-owner-of-origin floor; this registry
  does NOT downgrade any substrate-floor.

## What this module is — and is NOT

This module is:

1. A **declarative inventory** of ~16 atlas-v0.1 ℤ/2 cells not yet at
   Lean shipping-floor. The inventory is realised as an `inductive` type
   `PendingZTwoRoute` with one constructor per cell.
2. A **per-cell named-gap function** `mathlibGap : PendingZTwoRoute → String`
   exposing the Mathlib4 infrastructure name as a machine-readable atom.
3. A **per-cell paper-math-status function** `paperMathStatus :
   PendingZTwoRoute → String` recording the substrate-owner-of-origin
   advance any substrate floor.
4. A **headline theorem** `pending_route_count_eq_16` machine-verifying
   the registry holds exactly 16 cells, matching the atlas-v0.1
   pending-cell count.

This module is NOT:

- A proof of ℤ/2 emergence by any of the routes listed (proofs are the
  whole point of the gap).
- A claim that the 16 cells are the only remaining pending cells (atlas
  v0.1 names ~22 routes total; if v0.2 adds more, the registry extends).

## Forward-binding under Mathlib4 upstream landing

When a named Mathlib4 prerequisite lands (e.g., Cayley-Dickson conjugation,
Steenrod Sq¹ coefficient ring, π_1(ℝP^∞), Adams J, etc.), the
corresponding `PendingZTwoRoute` constructor migrates per the re-attempt
cycle (`RET.HonestFails.README` §"Re-attempt cycle"):

1. WS13 picks up the cell on next session per `re_attempt_blocked_lean_module`.
2. The cell's Lean witness is authored against the newly-landed Mathlib4
   API.
3. The cell's constructor is deleted from `PendingZTwoRoute` and a
   parallel constructor is added to `RET.Convergence.ZTwoMultiRoute.ZTwoRoute`.
4. The headline theorems in the convergence module update their counts
   (`multi_route_convergence_count` from 6 to 7, etc.); the headline
   `pending_route_count_eq_16` here decreases correspondingly.
5. The `MultiRouteConvergence` structure shape is stable; only the indices
   grow.

The eventual goal is `Fintype.card PendingZTwoRoute = 0` and
`Fintype.card RET.Convergence.ZTwoMultiRoute.ZTwoRoute ≥ 22`. The
present module's existence is a structural-evidence artefact that
RET is honest about which cells are not yet machine-checked.

## R-α verification subsection

**Imported theorems (Mathlib4):**
- `Mathlib.Data.Fintype.Card` — `Fintype.card` machinery for the
  registry's headline theorem `pending_route_count_eq_16` (the only
  substantive claim this module makes, and it is purely about the
  registry's own cardinality, not about ℤ/2 emergence).

**Framework-derived inputs meeting Mathlib hypotheses:**
- None at the substantive ℤ/2 level — that is precisely the gap this
  module records. The framework-derived inputs for each cell are
  preserved at the substrate-owner-of-origin (WS3 / WSG-num / WSG-geom /
  WS9v2 / WS7v2 / etc.) as cited per-constructor in the inline docstrings.

**Absence of menu/selection:**
The 16 cells are not selected from a larger pool — they are the
complement of the 6 already-shipped routes within the atlas-v0.1
ℤ/2 row enumeration. Growth of the registry (atlas v0.2+) is driven
by atlas-extension events tracked at the atlas substrate-owner, not by
selection.

## References

* `drafts/2026-05-20_overdetermination-atlas/ATLAS_V0.1.md` lines 111-134
  (atlas v0.1 ℤ/2 row enumeration).
* `RET.HonestFails.README` (this namespace discipline).
* `RET.Convergence.ZTwoMultiRoute` (companion module shipping 6 cells).
* WS13 LMIL §60 ledger v0.2 (Mathlib4 gap tracking).
* WS13_findings.md §615 forward-binding (S131 + S132 substantive priority).
-/

import Mathlib.Data.Fintype.Card

namespace RET.HonestFails.ZTwoMultiRoute

/-! ## The pending-route registry -/

/-- Atlas-v0.1 ℤ/2 cells not yet at Lean shipping-floor. Each constructor
names one cell; constructor docstrings give the Mathlib4 gap and the
substrate-owner-of-origin floor. Constructors are listed in roughly the
order they appear in `ATLAS_V0.1.md` lines 111-134. -/
inductive PendingZTwoRoute
  /-- **R-7 Steenrod Sq¹ coefficient ring.** The mod-2 Steenrod algebra
  acts on H^*(X; ℤ/2) with Sq¹ the Bockstein; the coefficient ring is
  ℤ/2. Substrate: WS3 stable-homotopy substrate + standard algebraic
  topology. Atlas v0.1 cell ID: R-7.

  @blocker: LMIL-Mathlib-SteenrodAlgebra-coeff (Mathlib4 lacks the
  mod-2 Steenrod algebra at the `CategoryTheory.GradedAlgebra` API
  level needed to expose the coefficient ring as a `ZMod 2` module).
  @paper_math_status: candidate (WS3 substrate-owner-of-origin). -/
  | steenrod_sq1_coeff
  /-- **R-8 Cayley-Dickson conjugation.** The Cayley-Dickson doubling
  produces ℝ → ℂ → ℍ → 𝕆 with conjugation involution at each step;
  the involution-trivialisation kernel is ℤ/2. Substrate: WS9v2
  exceptional-structure substrate + standard normed division algebra
  theory. Atlas v0.1 cell ID: R-8.

  @blocker: LMIL-Mathlib-CayleyDickson-conjugation (Mathlib4 has
  `Complex` + `Quaternion` but not the unified Cayley-Dickson
  doubling-conjugation API).
  @paper_math_status: candidate (WS9v2 substrate-owner-of-origin). -/
  | cayley_dickson_conjugation
  /-- **R-9 Framed cobordism Arf invariant.** The Arf invariant of a
  framed surface lives in ℤ/2; the first stable stem π_1^{fr} is ℤ/2.
  Substrate: WS3 framed-cobordism substrate + Pontryagin-Thom. Atlas
  v0.1 cell ID: R-9.

  @blocker: LMIL-Mathlib-FramedCobordism-Arf (Mathlib4 lacks the
  framed-cobordism Arf invariant API).
  @paper_math_status: candidate (WS3 substrate-owner-of-origin). -/
  | framed_cobordism_arf
  /-- **R-10 Pontryagin-Thom Ω^{fr}_1.** The first framed cobordism
  group equals π_1^s(𝕊) = ℤ/2 by Pontryagin-Thom. Substrate: WS3
  T1 substrate + standard stable-homotopy. Atlas v0.1 cell ID: R-10.

  @blocker: LMIL-Mathlib-PontryaginThom-Omega1 (Mathlib4 lacks the
  Pontryagin-Thom isomorphism for the first stable stem).
  @paper_math_status: closure-candidate (WS3 T1 already at closure;
  Lean witness is the gap, not the substrate). -/
  | pontryagin_thom_omega_one
  /-- **R-11 KO-graded π_1(KO).** The first homotopy group of the
  real K-theory spectrum is ℤ/2 (Bott periodicity, KO_{-1} = ℤ/2).
  Substrate: WSG-num L25 K-theory route + WS7v2 KO-route substrate.
  Atlas v0.1 cell ID: R-11.

  @blocker: LMIL-Mathlib-KO-spectrum-pi1 (Mathlib4 lacks the KO
  spectrum and its homotopy groups).
  @paper_math_status: candidate (WS7v2 substrate-owner-of-origin). -/
  | ko_pi_one
  /-- **R-12 Legendre symbol (·/p) at p=2.** The Legendre symbol
  takes values in {-1, 0, +1}; restricted to coprime residues mod p,
  it surjects onto ℤ/2. Substrate: WSG-num modular substrate +
  standard number theory. Atlas v0.1 cell ID: R-12.

  @blocker: LMIL-Mathlib-LegendreSymbol-ZMod2 (Mathlib4 has the
  Legendre symbol but not packaged as a ℤ/2 surjection witness).
  @paper_math_status: candidate (WSG-num substrate-owner-of-origin). -/
  | legendre_symbol_z2
  /-- **R-13 Bernoulli denom(B_1) = 2.** The denominator of the first
  Bernoulli number is 2 (B_1 = -1/2 or +1/2 by convention; either
  way `denom = 2`). Substrate: WSG-num Bernoulli substrate + standard
  arithmetic. Atlas v0.1 cell ID: R-13.

  @blocker: LMIL-Mathlib-Bernoulli-denom-ZMod2 (Mathlib4 has
  `Nat.bernoulli` but not packaged as a ℤ/2 cardinality witness on
  the denominator).
  @paper_math_status: candidate (WSG-num substrate-owner-of-origin). -/
  | bernoulli_denom_b1
  /-- **R-14 Adams J at π_1(O).** The Adams J-homomorphism
  J : π_*(O) → π_*^s(𝕊) takes π_1(O) = ℤ/2 onto π_1^s(𝕊) = ℤ/2.
  Substrate: WS3 J-homomorphism substrate + Adams. Atlas v0.1 cell ID:
  R-14.

  @blocker: LMIL-Mathlib-Adams-J-pi1 (Mathlib4 lacks the J-homomorphism
  and the orthogonal-group homotopy groups).
  @paper_math_status: candidate (WS3 substrate-owner-of-origin). -/
  | adams_j_pi_one
  /-- **R-15 π_1(ℝP^∞).** The fundamental group of infinite real
  projective space is ℤ/2 (since ℝP^∞ = K(ℤ/2, 1)). Substrate: WSG-geom
  Eilenberg-MacLane substrate + standard algebraic topology. Atlas v0.1
  cell ID: R-15.

  @blocker: LMIL-Mathlib-RPInfty-pi1 (Mathlib4 lacks π_1 of ℝP^∞ as
  an Eilenberg-MacLane class).
  @paper_math_status: candidate (WSG-geom substrate-owner-of-origin). -/
  | rp_infty_pi_one
  /-- **R-16 Spin(n) → SO(n) covering kernel.** The double cover
  Spin(n) → SO(n) has kernel ℤ/2 (the antipodal involution).
  Substrate: WS7v2 spin-geometry substrate. Atlas v0.1 cell ID: R-16.

  @blocker: LMIL-Mathlib-Spin-SO-covering (Mathlib4 lacks the Spin
  group and its double cover of SO).
  @paper_math_status: candidate (WS7v2 substrate-owner-of-origin). -/
  | spin_so_covering
  /-- **R-17 Cofiber of multiplication-by-2 𝕊/2.** The cofiber
  𝕊 →^2 𝕊 → 𝕊/2 has H^0(𝕊/2; ℤ) = ℤ/2. Substrate: WS3 stable-cofiber
  substrate. Atlas v0.1 cell ID: R-17.

  @blocker: LMIL-Mathlib-SphereCofiber-mod2 (Mathlib4 lacks the
  cofiber-of-2 spectrum and its cohomology).
  @paper_math_status: candidate (WS3 substrate-owner-of-origin). -/
  | sphere_cofiber_mod_two
  /-- **R-18 F₁ / 𝔽_2 finite-field-of-two-elements.** The F_1 → 𝔽_2
  upgrade has the unit group {-1, +1} ≅ ℤ/2 as its first non-trivial
  unit-group invariant. Substrate: WSG-num F_1 substrate + standard
  finite field theory. Atlas v0.1 cell ID: R-18.

  @blocker: LMIL-Mathlib-F1-program (Mathlib4 lacks the F_1
  program; ZMod 2 is shipped but not the F_1 → 𝔽_2 lift carrying
  the unit-group ℤ/2).
  @paper_math_status: candidate (WSG-num substrate-owner-of-origin). -/
  | f1_f2_units
  /-- **R-19 (ℤ/3)^* unit group.** The unit group of ℤ/3 is {1, 2}
  multiplicatively, isomorphic to ℤ/2. Substrate: WSG-num modular
  unit-group substrate + standard ring theory. Atlas v0.1 cell ID:
  R-19.

  @blocker: LMIL-Mathlib-ZMod3-units-cardinality (Mathlib4 has
  `ZMod.unitsEquivCoprime` etc., but Lean-statement-level surfacing
  of `(ZMod 3)ˣ ≃* Multiplicative (ZMod 2)` needs an Mathlib4 lemma).
  @paper_math_status: candidate (WSG-num substrate-owner-of-origin). -/
  | zmod_three_units
  /-- **R-20 Hopf invariant mod 2 at η.** The Hopf invariant mod 2
  of η : S³ → S² is non-trivial, witnessing π_3(S²) ↠ ℤ/2. Substrate:
  WSG-num Hopf substrate + WS3 substrate. Atlas v0.1 cell ID: R-20.

  @blocker: LMIL-Mathlib-Hopf-invariant-mod2 (Mathlib4 lacks the
  mod-2 Hopf invariant; only the integral version is partially
  present). -/
  | hopf_invariant_mod_two
  /-- **R-21 Galois Gal(ℚ(i)/ℚ).** The Galois group of ℚ(i)/ℚ has
  order 2 (complex conjugation as the non-trivial element).
  Substrate: WSG-num Galois substrate + standard algebraic number
  theory. Atlas v0.1 cell ID: R-21.

  @blocker: LMIL-Mathlib-Galois-Qi-cardinality (Mathlib4 has
  `IntermediateField.adjoin` and Galois theory; surfacing
  `Gal(ℚ(i)/ℚ) ≃ Multiplicative (ZMod 2)` needs a packaging lemma).
  @paper_math_status: candidate (WSG-num substrate-owner-of-origin). -/
  | galois_q_i
  /-- **R-22 Klein four / Sylow-2 component.** Sylow-2 subgroup
  decomposition of the Klein four group V_4 = ℤ/2 × ℤ/2 has each
  factor a ℤ/2. Substrate: WSG-geom polytope-symmetry substrate +
  Sylow theory. Atlas v0.1 cell ID: R-22.

  @blocker: LMIL-Mathlib-KleinFour-Sylow2 (Mathlib4 has the Klein
  four-group; surfacing the per-factor ℤ/2 witness as a Lean theorem
  needs a packaging lemma).
  @paper_math_status: candidate (WSG-geom substrate-owner-of-origin). -/
  | klein_four_sylow_two
  deriving DecidableEq

/-! ## `Fintype` instance for the registry

The `deriving Fintype` handler is not available for inductive types
in the current Lean/Mathlib state. We supply the `Fintype` instance
explicitly via `Fintype.ofList` against an exhaustive enumeration. -/

namespace PendingZTwoRoute

/-- Exhaustive list of all 16 pending-route constructors. The
`Nodup` + `mem_univ` proofs supply the `Fintype` instance below. -/
def all : List PendingZTwoRoute :=
  [.steenrod_sq1_coeff,
   .cayley_dickson_conjugation,
   .framed_cobordism_arf,
   .pontryagin_thom_omega_one,
   .ko_pi_one,
   .legendre_symbol_z2,
   .bernoulli_denom_b1,
   .adams_j_pi_one,
   .rp_infty_pi_one,
   .spin_so_covering,
   .sphere_cofiber_mod_two,
   .f1_f2_units,
   .zmod_three_units,
   .hopf_invariant_mod_two,
   .galois_q_i,
   .klein_four_sylow_two]

theorem all_nodup : List.Nodup all := by decide

theorem mem_all (r : PendingZTwoRoute) : r ∈ all := by
  cases r <;> decide

end PendingZTwoRoute

/-- `Fintype` instance for `PendingZTwoRoute`, supplied via
`Fintype.ofList` against the exhaustive constructor list. -/
instance : Fintype PendingZTwoRoute :=
  Fintype.ofList PendingZTwoRoute.all PendingZTwoRoute.mem_all

/-! ## Per-cell metadata -/

/-- The named Mathlib4 gap blocking each pending cell. Returned as a
string atom so downstream tooling can pattern-match without parsing
docstrings. -/
def mathlibGap : PendingZTwoRoute → String
  | .steenrod_sq1_coeff           => "LMIL-Mathlib-SteenrodAlgebra-coeff"
  | .cayley_dickson_conjugation   => "LMIL-Mathlib-CayleyDickson-conjugation"
  | .framed_cobordism_arf         => "LMIL-Mathlib-FramedCobordism-Arf"
  | .pontryagin_thom_omega_one    => "LMIL-Mathlib-PontryaginThom-Omega1"
  | .ko_pi_one                    => "LMIL-Mathlib-KO-spectrum-pi1"
  | .legendre_symbol_z2           => "LMIL-Mathlib-LegendreSymbol-ZMod2"
  | .bernoulli_denom_b1           => "LMIL-Mathlib-Bernoulli-denom-ZMod2"
  | .adams_j_pi_one               => "LMIL-Mathlib-Adams-J-pi1"
  | .rp_infty_pi_one              => "LMIL-Mathlib-RPInfty-pi1"
  | .spin_so_covering             => "LMIL-Mathlib-Spin-SO-covering"
  | .sphere_cofiber_mod_two       => "LMIL-Mathlib-SphereCofiber-mod2"
  | .f1_f2_units                  => "LMIL-Mathlib-F1-program"
  | .zmod_three_units             => "LMIL-Mathlib-ZMod3-units-cardinality"
  | .hopf_invariant_mod_two       => "LMIL-Mathlib-Hopf-invariant-mod2"
  | .galois_q_i                   => "LMIL-Mathlib-Galois-Qi-cardinality"
  | .klein_four_sylow_two         => "LMIL-Mathlib-KleinFour-Sylow2"

/-- The substrate-owner-of-origin paper-math status for each pending
substrate-owner WS-of-origin module; this honest-fails registry does
NOT advance any of these floors. -/
def paperMathStatus : PendingZTwoRoute → String
  | .steenrod_sq1_coeff           => "candidate (WS3)"
  | .cayley_dickson_conjugation   => "candidate (WS9v2)"
  | .framed_cobordism_arf         => "candidate (WS3)"
  | .pontryagin_thom_omega_one    => "closure-candidate (WS3 T1)"
  | .ko_pi_one                    => "candidate (WS7v2)"
  | .legendre_symbol_z2           => "candidate (WSG-num)"
  | .bernoulli_denom_b1           => "candidate (WSG-num)"
  | .adams_j_pi_one               => "candidate (WS3)"
  | .rp_infty_pi_one              => "candidate (WSG-geom)"
  | .spin_so_covering             => "candidate (WS7v2)"
  | .sphere_cofiber_mod_two       => "candidate (WS3)"
  | .f1_f2_units                  => "candidate (WSG-num)"
  | .zmod_three_units             => "candidate (WSG-num)"
  | .hopf_invariant_mod_two       => "candidate (WS3+WSG-num joint)"
  | .galois_q_i                   => "candidate (WSG-num)"
  | .klein_four_sylow_two         => "candidate (WSG-geom)"

/-- The substrate-owner-of-origin WS for each pending cell. Used by
downstream tooling to route re-attempt notifications when the named
Mathlib4 gap resolves. -/
def substrateOwner : PendingZTwoRoute → String
  | .steenrod_sq1_coeff           => "WS3"
  | .cayley_dickson_conjugation   => "WS9v2"
  | .framed_cobordism_arf         => "WS3"
  | .pontryagin_thom_omega_one    => "WS3"
  | .ko_pi_one                    => "WS7v2"
  | .legendre_symbol_z2           => "WSG-num"
  | .bernoulli_denom_b1           => "WSG-num"
  | .adams_j_pi_one               => "WS3"
  | .rp_infty_pi_one              => "WSG-geom"
  | .spin_so_covering             => "WS7v2"
  | .sphere_cofiber_mod_two       => "WS3"
  | .f1_f2_units                  => "WSG-num"
  | .zmod_three_units             => "WSG-num"
  | .hopf_invariant_mod_two       => "WS3+WSG-num"
  | .galois_q_i                   => "WSG-num"
  | .klein_four_sylow_two         => "WSG-geom"

/-! ## Headline theorem -/

/-- **Pending-route count at honest-fails registry.** The pending-cell
registry holds exactly 16 cells at S132. Combined with
`RET.Convergence.ZTwoMultiRoute.multi_route_convergence_count = 6`,
this matches the atlas-v0.1 ~22-route total. -/
theorem pending_route_count_eq_16 :
    (Fintype.elems : Finset PendingZTwoRoute).card = 16 := by
  decide

/-- **Pending-route lower bound.** At least 16 atlas-v0.1 ℤ/2 cells
await Mathlib4 infrastructure landing. As cells migrate from this
registry to `RET.Convergence.ZTwoMultiRoute` upon Mathlib4 upstream
resolution, this lower bound decreases (and the convergence-module
upper bound grows correspondingly). -/
theorem pending_route_count_geq_16 :
    (Fintype.elems : Finset PendingZTwoRoute).card ≥ 16 := by
  rw [pending_route_count_eq_16]

/-! ## Decoding remark

This module supplies, at WS13-of-origin Lean shipping floor:

1. A **declarative inventory** of 16 atlas-v0.1 ℤ/2 cells awaiting
   Mathlib4 infrastructure (`PendingZTwoRoute` inductive type).
2. **Per-cell metadata functions** `mathlibGap`, `paperMathStatus`,
   `substrateOwner` exposing the named gap and substrate-owner-of-origin
   information machine-readably.
3. A **headline theorem** `pending_route_count_eq_16` machine-verifying
   the registry's cardinality matches the atlas-v0.1 pending-cell count.

The module is **0-sorry on the registry itself** per the
`RET.HonestFails.README` discipline. The "honest-fails" character of
the module is at the *content layer* (the 16 cells have no Lean witness
for their ℤ/2 emergence), not at the registry layer (the registry
itself proves only what it claims about its own cardinality). This
separation is the canonical pattern for HonestFails deposits per
spec §10.

Forward-binding: each Mathlib4 gap landing triggers the re-attempt
cycle per `RET.HonestFails.README` §"Re-attempt cycle"; the affected
constructor migrates to `RET.Convergence.ZTwoMultiRoute.ZTwoRoute` and
the headline theorems on both sides update.

## References

* `drafts/2026-05-20_overdetermination-atlas/ATLAS_V0.1.md` lines 111-134.
* `RET.HonestFails.README` (namespace discipline).
* `RET.Convergence.ZTwoMultiRoute` (companion 6-cell convergence module).
* WS13 LMIL §60 ledger v0.2 (Mathlib4 gap tracking).
* WS13_findings.md §615 (S131 forward-binding); §616 (this deposit).
-/

end RET.HonestFails.ZTwoMultiRoute
