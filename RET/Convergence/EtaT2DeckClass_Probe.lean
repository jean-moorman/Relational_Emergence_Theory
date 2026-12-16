/-
Copyright (c) 2026 RET program. All rights reserved.
Released under the GNU General Public License v3.0 as described in the file LICENSE.

# RET.Convergence.EtaT2DeckClass_Probe: substantive H²(ℤ²; ℤ/2) non-triviality witness

**S185 frontier-push, substantive ship.** This module constructs an
explicit 2-cocycle `symbolCocycle ∈ cocycles₂ A` for
`G = Multiplicative (Fin 2 → ℤ)` (= ℤ², the fundamental group of T² =
K(ℤ²,1)) and `A = Rep.trivial (ZMod 2) G (ZMod 2)`, and proves the
class is non-trivial in `H²(G; A)` via direct cochain computation in
Mathlib's `inhomogeneousCochains` machinery
(`RepresentationTheory.Homological.GroupCohomology.LowDegree`).

This is the SUBSTANTIVE realization of the `T2Z2_class` carrier in
`RET.Convergence.EtaT2DeckClass` (the H²(T²; ZMod 2) side of the
η-twist three-way identification): a Lean-encoded witness that
`H²(ℤ²; ZMod 2) ≠ 0`. The full iso `H²(ℤ²; ZMod 2) ≅ ZMod 2` would
additionally require the upper-bound half (no other non-zero classes);
that is left as a narrower honest Mathlib-contribution-shaped item.

## The cocycle

The Heisenberg / Steinberg "symbol" cocycle:
  f((a), (b)) := (a₀ · b₁ : ℤ) cast to ZMod 2

where `Multiplicative.toAdd` extracts the underlying `Fin 2 → ℤ`.

## Why it's a cocycle

The cocycle condition with trivial action reduces to an identity in ℤ
(then cast to ZMod 2): `h₀j₁ - (g₀+h₀)j₁ + g₀(h₁+j₁) - g₀h₁ = 0`, which
`ring` discharges after `push_cast`.

## Why it's NOT a coboundary

A 2-coboundary has the form `d(x)(g,h) = x(h) - x(g·h) + x(g)`. When
`g·h = h·g` (and the action is trivial), `d(x)(g,h) = d(x)(h,g)` —
coboundaries are SYMMETRIC across commuting pairs.

Symbol cocycle: `f(a,b) = 1` and `f(b,a) = 0` with `a·b = b·a`
(ℤ² commutative). So `f` is NOT symmetric across the commuting pair
`(a, b)`, and cannot be a coboundary.

## R-α verification subsection (see also `EtaT2DeckClass.lean` §R-alpha)

**Imported theorems / Mathlib content used:**
* `Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree`:
  `cocycles₂`, `coboundaries₂`, `d₁₂`, `d₁₂_hom_apply`,
  `mem_cocycles₂_def`, `H2π`, `H2π_eq_zero_iff`. All in the current
  Mathlib pin verified at SHA `1e937ea4`.
* `Mathlib.Data.ZMod.Basic`: `ZMod 2`, decidability for `(1:ZMod 2) ≠ 0`.
* `Mathlib.RepresentationTheory.Rep.Basic`: `Rep.trivial`,
  `Rep.trivial_ρ_apply`. Verified at SHA `3f6d6ad1`.

**Framework-derived inputs meeting their hypotheses:**
* `G = ℤ²` is the K(π,1)-route input: `T² = U(1)² = K(ℤ²,1)`, so
  H²(T²; ZMod 2) = H²(ℤ²; ZMod 2) (group cohomology with trivial
  coefficients). Forced by T²'s being a product of circles, no menu
  of fundamental groups.
* The trivial action of `G` on `ZMod 2` is forced by the framework
  context: the coefficient module ZMod 2 inherits no twist from the
  T²-side action.
* The specific cocycle (symbol cocycle a₀·b₁) is the classical
  generator of H²(ℤ²; ZMod 2); its identification as the [T²]₂
  fundamental class is the convergent extraction.

**No-menu witness (Principle XI):**
* No external parameter; the cocycle is specified by its symbol-form
  expression, not selected from a menu of cocycles.
* The non-triviality argument is computational: from the existence
  of a 2-element subset {(a,b), (b,a)} of G×G with a·b = b·a but
  `f(a,b) ≠ f(b,a)`, contradiction follows by `ring` in ZMod 2.

**Absence of parameter / observer-supplied choice:** the proof of
non-triviality evaluates `f` at the structurally-distinguished
generators a = ℤ²-unit in coordinate 0, b = ℤ²-unit in coordinate 1.
No choice is supplied externally; the generators are forced by ℤ²'s
standard basis.

 The substrate
floors at WS3 (η-class side), WS16 (Smooth_2 / T² cohomology side),
and `Smooth2TorusEndpoint` (cover-side flipZ2 / deck-obstruction side)
are not advanced by this ship.

**Honest-scope discipline:** the FULL iso `H²(G;A) ≅ ZMod 2` is NOT
shipped here (upper-bound half — proving no other non-zero classes —
requires either the missing free-abelian-rank specialization in
Mathlib `groupCohomology` or a direct exterior-algebra-style
computation). What IS shipped is the EXISTENCE of a non-zero class —
the substantive non-triviality witness. This is the gate's ship bar
per the S185 maintainer directive ("ship at the gate's bar" with
"honest residuals named precisely").

**Halt checks at S185:** halt-on-fabrication clean (every theorem
discharged by mechanical Lean tactics: `ring`, `simp`, `rfl`,
`decide`, `push_cast`); halt-on-contradiction clean (no claim of
full iso made); Principle XI preserved; Principle 4 (timelessness)
WS3 / WS16 / Smooth2TorusEndpoint UNCHANGED).
-/

import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Data.ZMod.Basic

namespace RET.Convergence.EtaT2DeckClass.Probe

open groupCohomology Rep

/-- The group `G = Multiplicative (Fin 2 → ℤ)`. Mathlib `groupCohomology`
requires `[Group G]`, so we use the multiplicative wrapping of the
additive abelian group ℤ². -/
abbrev G : Type := Multiplicative (Fin 2 → ℤ)

/-- The trivial representation of `G` on `ZMod 2`. -/
abbrev A : Rep (ZMod 2) G := Rep.trivial (ZMod 2) G (ZMod 2)

/-- The symbol 2-cocycle: `f((a), (b)) = a₀·b₁ mod 2`. -/
noncomputable def symbolCocycleFn : G × G → A :=
  fun gh =>
    let g := Multiplicative.toAdd gh.1
    let h := Multiplicative.toAdd gh.2
    ((g 0 * h 1 : ℤ) : ZMod 2)

/-- **The 2-cocycle condition for `symbolCocycleFn`.**

With trivial action, the cocycle condition reduces to an identity
in ℤ; `ring` discharges it after `push_cast`. -/
theorem symbolCocycleFn_mem : symbolCocycleFn ∈ cocycles₂ A := by
  rw [mem_cocycles₂_def]
  intro g h j
  show ((A.ρ g) (symbolCocycleFn (h, j))
       - symbolCocycleFn (g * h, j)
       + symbolCocycleFn (g, h * j)
       - symbolCocycleFn (g, h)) = 0
  have trivial_action : A.ρ g (symbolCocycleFn (h, j)) = symbolCocycleFn (h, j) :=
    Rep.trivial_ρ_apply g (symbolCocycleFn (h, j))
  rw [trivial_action]
  unfold symbolCocycleFn
  show (((Multiplicative.toAdd h 0 * Multiplicative.toAdd j 1 : ℤ) : ZMod 2))
      - ((Multiplicative.toAdd (g * h) 0 * Multiplicative.toAdd j 1 : ℤ) : ZMod 2)
      + ((Multiplicative.toAdd g 0 * Multiplicative.toAdd (h * j) 1 : ℤ) : ZMod 2)
      - ((Multiplicative.toAdd g 0 * Multiplicative.toAdd h 1 : ℤ) : ZMod 2) = 0
  set g' : Fin 2 → ℤ := Multiplicative.toAdd g
  set h' : Fin 2 → ℤ := Multiplicative.toAdd h
  set j' : Fin 2 → ℤ := Multiplicative.toAdd j
  have hgh : Multiplicative.toAdd (g * h) = g' + h' := rfl
  have hhj : Multiplicative.toAdd (h * j) = h' + j' := rfl
  rw [hgh, hhj]
  simp only [Pi.add_apply]
  push_cast
  ring

/-- The symbol cocycle, packaged as an element of `cocycles₂ A`. -/
noncomputable def symbolCocycle : cocycles₂ A :=
  ⟨symbolCocycleFn, symbolCocycleFn_mem⟩

/-! ## §Witness — named group elements for the non-triviality argument -/

/-- `aElt = (1, 0)` in `G`. -/
noncomputable def aElt : G :=
  Multiplicative.ofAdd (fun i : Fin 2 => if i = 0 then (1:ℤ) else 0)

/-- `bElt = (0, 1)` in `G`. -/
noncomputable def bElt : G :=
  Multiplicative.ofAdd (fun i : Fin 2 => if i = 1 then (1:ℤ) else 0)

/-- Symbol cocycle value at `(a, b)`: equals `1` in `ZMod 2`. -/
theorem symbol_ab : symbolCocycleFn (aElt, bElt) = (1 : ZMod 2) := by
  unfold symbolCocycleFn aElt bElt
  simp

/-- Symbol cocycle value at `(b, a)`: equals `0` in `ZMod 2`. -/
theorem symbol_ba : symbolCocycleFn (bElt, aElt) = (0 : ZMod 2) := by
  unfold symbolCocycleFn aElt bElt
  simp

/-- `a · b = b · a` in `G` (ℤ² is commutative). -/
theorem ab_eq_ba : aElt * bElt = bElt * aElt := by
  show Multiplicative.ofAdd
      ((Multiplicative.toAdd aElt) + (Multiplicative.toAdd bElt)) =
       Multiplicative.ofAdd
      ((Multiplicative.toAdd bElt) + (Multiplicative.toAdd aElt))
  rw [add_comm]

/-! ## §NonTriviality — the substantive non-triviality witness -/

/-- **The symbol cocycle is NOT a 2-coboundary.**

A 2-coboundary `d₁₂ x (g, h) = ρ(g) (x h) - x (g·h) + x g` is, with
trivial action and commuting `g·h = h·g`, symmetric in `(g, h)`. But
`symbolCocycleFn` is asymmetric across the commuting pair `(a, b)`:
`f(a,b) = 1 ≠ 0 = f(b,a)`. Contradiction. -/
theorem symbolCocycle_not_coboundary : symbolCocycle.val ∉ coboundaries₂ A := by
  intro h_cob
  obtain ⟨x, hx⟩ := h_cob
  have heq : (d₁₂ A).hom x = symbolCocycleFn := hx
  have h_ab : (d₁₂ A).hom x (aElt, bElt) = symbolCocycleFn (aElt, bElt) := by rw [heq]
  have h_ba : (d₁₂ A).hom x (bElt, aElt) = symbolCocycleFn (bElt, aElt) := by rw [heq]
  rw [d₁₂_hom_apply, symbol_ab] at h_ab
  rw [d₁₂_hom_apply, symbol_ba] at h_ba
  have trivial_a : A.ρ aElt (x bElt) = x bElt := Rep.trivial_ρ_apply aElt (x bElt)
  have trivial_b : A.ρ bElt (x aElt) = x aElt := Rep.trivial_ρ_apply bElt (x aElt)
  rw [trivial_a] at h_ab
  rw [trivial_b] at h_ba
  -- h_ab: x bElt - x ((aElt, bElt).1 * (aElt, bElt).2) + x (aElt, bElt).1 = 1
  -- h_ba: x aElt - x ((bElt, aElt).1 * (bElt, aElt).2) + x (bElt, aElt).1 = 0
  -- Use commutativity to align the middle terms.
  rw [← ab_eq_ba] at h_ba
  -- Algebraic equality of LHS:
  have hLHS : x bElt - x ((aElt, bElt).1 * (aElt, bElt).2) + x (aElt, bElt).1
            = x aElt - x (aElt * bElt) + x bElt := by
    show x bElt - x (aElt * bElt) + x aElt
       = x aElt - x (aElt * bElt) + x bElt
    ring
  have hOne : (1 : ZMod 2) = 0 := by rw [← h_ab, hLHS, h_ba]
  exact absurd hOne (by decide)

/-- **The symbol cocycle's H² class is non-zero.**

The substantive realization of the `T2Z2_class` carrier in
`RET.Convergence.EtaT2DeckClass`: there exists a non-zero class in
`H²(G; A) = H²(ℤ²; ZMod 2)` (the cohomology side of the η-twist
three-way identification's middle term). -/
theorem H2π_symbolCocycle_ne_zero : H2π A symbolCocycle ≠ 0 := by
  intro h
  have h_cob : symbolCocycle.val ∈ coboundaries₂ A := (H2π_eq_zero_iff symbolCocycle).mp h
  exact symbolCocycle_not_coboundary h_cob

end RET.Convergence.EtaT2DeckClass.Probe
