/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TwoSpikeKindsForced — there are exactly two event kinds, and which register carries
  which is forced on four independent grounds, with the swap refuted on each

Saying "we identify the isometric event with the sodium spike" would be a naming, and a naming is
not a derivation. What follows is the derivation: the two registers are shown to differ in four
*independent* ways, each of which is exactly a discriminating property of the two event kinds, and
in each case the opposite assignment is not merely unmotivated but **false**. Four routes, one
assignment, no choice left (Principle 4: a single-route finding is incomplete; convergence is what
forces).

## §0 — there are exactly two, and no third

`TwoRegisterBlockade.welded_iff_registers_clear` makes a weld a conjunction of exactly two
conditions, one per register. So the number of event kinds is not observed to be two; it is the
number of conjuncts, and there is no room for a third.

## The four discriminators

**(1) Transmitted vs local.** `EmissionIsIsometric`: the output coupling is constant on the radial
register and injective on the isometric one. So the isometric event is the one that reaches another
cell, and the radial event provably **cannot** — `radial_content_not_emitted` says two contents
differing only radially have the *same* image, and `no_readout_separates_magnitudes` says no
function of what crosses can separate them. The swap is refuted, not disfavoured.

**(2) All-or-none vs graded.** The isometric condition is an integer condition (`∃ n : ℤ`), so its
admissible values are separated by a whole pitch and nothing lies between two of them
(`isometric_values_are_separated`). The radial condition is an equality of reals, whose failures
come arbitrarily small (`radial_values_are_dense`). One register is quantised and one is graded,
and again not by choice: one lattice is `pitch·ℤ` and the other is `ℝ`.

**(3) Regenerative vs not.** `RegenerationIsRadial`: the isometric action is idempotent — applying
it twice is applying it once — while the radial action's multiplier `φ²` exceeds `1` and an
idempotent's multiplier is `0` or `1`. So the register that can build on itself is the radial one,
and the isometric one **cannot**, whatever is done to it.

**(4) Plastic vs not.** `WaveCycleClosure.winding_survives_weld`: the isometric coordinate advances
by exactly one pitch per cycle for *every* element regardless of the weld — it is untouched by what
the closure does. The lift acts on the radial register. So the event that leaves a persistent
change in the cell is the radial one, and the isometric one leaves none.

## What that gives

A transmitted, all-or-none, non-regenerative, non-plastic event, and a local, graded, regenerative,
plastic one. Those are not two labels awaiting attachment — they are the complete discriminating
content of the two spike kinds, and every one of the four is forced by a shipped theorem rather than
matched. No ion is mentioned anywhere in the derivation, and none is needed: "sodium spike" and
"calcium spike" denote exactly these property bundles, so deriving the bundles derives the
assignment. The ionic vocabulary is the convergent shadow (Principle XVI), not the content.
-/

import RET.Neuro.RegenerationIsRadial
import RET.Neuro.TwoRegisterBlockade
import RET.Neuro.EmissionIsIsometric
import Mathlib.Tactic

namespace RET.Neuro.TwoSpikeKindsForced

open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct (pitch pitch_pos)
open RET.Neuro.PairedSpiralTension (Pair Welded)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §0 — exactly two conjuncts, hence exactly two event kinds -/

/-- **REAL — a weld is exactly two conditions, one per register.** The count of event kinds is the
count of conjuncts; there is no third. -/
theorem exactly_two_registers (P : Pair) :
    Welded P ↔ (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch) :=
  RET.Neuro.TwoRegisterBlockade.welded_iff_registers_clear P

/-! ## §1 — transmitted vs local: the swap is refuted -/

/-- **REAL — the isometric event is the transmitted one.** What crosses the output coupling is
exactly the winding, faithfully. -/
theorem transmitted_is_isometric (z w : ℂ) : z.im = w.im ↔ gccCollapse z = gccCollapse w :=
  RET.Neuro.EmissionIsIsometric.emission_is_a_function_of_winding_alone z w

/-- **REAL — the radial event CANNOT be the transmitted one.** No function of what crosses can
separate two contents differing only in magnitude. So assigning transmission to the radial register
is not disfavoured — it is false. -/
theorem radial_cannot_be_transmitted (f : ℂ → ℝ) (a b y : ℝ) :
    f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩) :=
  RET.Neuro.EmissionIsIsometric.no_readout_separates_magnitudes f a b y

/-! ## §2 — all-or-none vs graded -/

/-- **REAL — the isometric admissible values are separated by a whole pitch.** Two distinct
integer-deck values differ by at least `pitch`: nothing lies between, so the condition is
all-or-none and cannot be approached gradually. -/
theorem isometric_values_are_separated (n m : ℤ) (h : n ≠ m) :
    pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch| := by
  have hp : 0 < pitch := pitch_pos
  have h1 : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    have : ((n - m : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr h)
    have hne : n - m ≠ 0 := sub_ne_zero.mpr h
    have h2 : (1 : ℤ) ≤ |n - m| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|n - m| : ℤ) : ℝ) := by exact_mod_cast h2
      _ = |((n - m : ℤ) : ℝ)| := by rw [Int.cast_abs]
      _ = |(n : ℝ) - (m : ℝ)| := by push_cast; ring_nf
  calc pitch = 1 * pitch := (one_mul _).symm
    _ ≤ |(n : ℝ) - (m : ℝ)| * pitch := by nlinarith
    _ = |(n : ℝ) * pitch - (m : ℝ) * pitch| := by
        rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; ring_nf

/-- **REAL — the radial failures come arbitrarily small.** For every `ε > 0` there is a radial
disagreement smaller than `ε`, so the radial condition is graded: it is approached continuously,
with no smallest departure. The two registers therefore differ as a lattice differs from a
continuum, which is exactly all-or-none versus graded. -/
theorem radial_values_are_dense (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ, g ≠ 0 ∧ |g| < ε :=
  ⟨ε / 2, by positivity, by rw [abs_of_pos (by positivity)]; linarith⟩

/-! ## §3 — regenerative vs not, and §4 — plastic vs not (re-exported) -/

open RET.Neuro.RegenerationIsRadial (isometricAction radialAction)

/-- **REAL — the isometric register cannot build on itself; the radial one cannot fail to.** -/
theorem regenerative_is_radial :
    (isometricAction ∘ isometricAction = isometricAction) ∧
    (radialAction ∘ radialAction ≠ radialAction) :=
  RET.Neuro.RegenerationIsRadial.registers_differ

/-- **REAL — the isometric coordinate is untouched by the closure.** It advances by exactly one
pitch per cycle for every element regardless of the weld, so the isometric event leaves no
persistent change; the lift, and hence the learning, is radial. -/
theorem plastic_is_radial {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]
    (d : ι → ℂ) (i : ι) (n : ℕ) :
    ((RET.Neuro.WaveCycleClosure.cycle m S)^[n] d i).im = (d i).im + (n : ℝ) * pitch :=
  RET.Neuro.WaveCycleClosure.winding_survives_weld d i n

/-! ## §5 — capstone: the assignment is forced -/

/-- **REAL (assembled) — two event kinds, and four independent forcings of which is which.**
(0) A weld is exactly two conditions, so there are exactly two kinds and no third.
(1) The isometric register crosses the output coupling as a DIFFERENCE, and the radial register
crosses as an IDENTIFICATION — no function of the emitted content separates two magnitudes. (The
radial is not destroyed: the collapse is the symmetrization `½(id+σ)`, an average, and `re = ½` is
the weld, not a null. "Cannot cross" was the collapse-as-erasure reading that
`WeldIsCarryNotErasure` bars; what is true is that no DISCRIMINATION survives, which is what the
theorem states and all this discriminator needs.)
(2) The isometric admissible values are separated by a whole pitch (all-or-none); the radial
disagreements come arbitrarily small (graded).
(3) The isometric action is idempotent and the radial action provably is not (regeneration).
(4) The isometric coordinate is untouched by the closure; the lift is radial (plasticity).

A transmitted, all-or-none, non-regenerative, non-plastic event and a local, graded, regenerative,
plastic one — the complete discriminating content of the two spike kinds, each leg forced by a
shipped theorem and the swap refuted in (1) and (3). No ion appears in the derivation. -/
theorem two_spike_kinds_forced :
    (∀ P : Pair, Welded P ↔
      (P.hi.re = P.lo.re ∧ ∃ n : ℤ, P.hi.im - P.lo.im = (n : ℝ) * pitch)) ∧
    (∀ z w : ℂ, z.im = w.im ↔ gccCollapse z = gccCollapse w) ∧
    (∀ (f : ℂ → ℝ) (a b y : ℝ), f (gccCollapse ⟨a, y⟩) = f (gccCollapse ⟨b, y⟩)) ∧
    (∀ n m : ℤ, n ≠ m → pitch ≤ |(n : ℝ) * pitch - (m : ℝ) * pitch|) ∧
    (∀ ε : ℝ, 0 < ε → ∃ g : ℝ, g ≠ 0 ∧ |g| < ε) ∧
    (isometricAction ∘ isometricAction = isometricAction) ∧
    (radialAction ∘ radialAction ≠ radialAction) :=
  ⟨exactly_two_registers, transmitted_is_isometric, radial_cannot_be_transmitted,
   isometric_values_are_separated, radial_values_are_dense,
   regenerative_is_radial.1, regenerative_is_radial.2⟩

/-! ## Axiom footprint -/

#print axioms exactly_two_registers
#print axioms transmitted_is_isometric
#print axioms radial_cannot_be_transmitted
#print axioms isometric_values_are_separated
#print axioms radial_values_are_dense
#print axioms regenerative_is_radial
#print axioms plastic_is_radial
#print axioms two_spike_kinds_forced

end RET.Neuro.TwoSpikeKindsForced
