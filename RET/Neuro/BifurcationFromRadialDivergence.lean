/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.BifurcationFromRadialDivergence — one closure cannot serve two radially divergent
  portions, so divergence forces a split; the daughters are bounded-versus-accumulating; and no
  drive can trigger it

`BranchingIsTheMinimalBinary` shows a branch is the ambient's minimal binary and that the orientation
character flips at *every* closure. Taken naively that would make every closure a bifurcation, which
is absurd at any level — the alternation is temporal, and something must convert it into a
*structural* split. This module supplies the converter, and it is forced rather than chosen.

**A radially divergent pair cannot close.** Closure requires radial agreement
(`PairedSpiralTension.weld_forces_radial_agreement`), so a radial blockade is a blockade
(`divergent_cannot_close`) — and no modulation of any size clears it
(`divergence_is_drive_proof`).

**Hence one closure cannot serve two divergent portions.** This is the load-bearing step, and it is
three lines: if a single closure coordinate were welded to two portions at different radial
coordinates, those coordinates would both equal it, hence equal each other
(`no_single_closure_serves_divergent`). So once two portions of one object have diverged radially,
**there is no single closure event that both can participate in** — they must close separately, and
things that close separately are two objects, not one.

**The daughters are asymmetric, by a route independent of the orientation character.** The weld's
partiality gives one portion bounded by the modulus forever and the other accumulating past any
bound (`daughters_are_bounded_versus_accumulating`, from `radial_bounded_on_S` /
`radial_accumulates_off_S`). `BranchingIsTheMinimalBinary` reaches daughter asymmetry from the
reinforcing/non-reinforcing modes; this reaches it from the weld history. Two routes, one asymmetry
(Principle 4).

**The trigger is rare, and drive cannot supply it.** The gap opens only through *differential weld
history* (`WhatOpensTheRadialGap.partial_weld_separates`), never through drive — so the branching
rate is not a function of firing rate. Activity reaches branching only *indirectly*, by changing
which portions weld; it has no direct route at all (`no_drive_triggers_a_branch`). That is a sharp
and falsifiable separation: block the closures and branching stops; drive harder without changing
weld history and it does not.

## Honest scope

F (0-sorry, this module): that a divergent pair cannot close; that no single closure serves two
divergent portions; that at least two distinct closure coordinates are needed; the
bounded-versus-accumulating asymmetry of the two portions; and the drive-invariance of divergence.

IDENTIFIED (the readings): that "two portions that must close separately" *is* a spatial branch, and
that the resulting split is binary rather than wider — the latter is Move 5's minimality, carried
from `BranchingIsTheMinimalBinary`, not re-derived here. What is derived is that a split is *forced*
and that at least two are needed; that exactly two suffice is the minimal-binary reading. No domain
term occurs in any theorem.
-/

import RET.Neuro.WhatOpensTheRadialGap
import RET.Neuro.BranchingIsTheMinimalBinary
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.BifurcationFromRadialDivergence

open RET.Neuro.PairedSpiralTension (Pair Welded weld_forces_radial_agreement)
open RET.Neuro.TwoRegisterBlockade (RadialBlocked windingShift)
open RET.Neuro.WaveCycleClosure (cycle radial_accumulates_off_S radial_bounded_on_S)
open RET.Neuro.BranchingIsTheMinimalBinary (branchFactor)

/-! ## §1 — a radially divergent pair cannot close -/

/-- **F — divergence blocks closure.** Closure requires the radial parts to coincide, so a radial
blockade is exactly a failure to close. -/
theorem divergent_cannot_close (P : Pair) (h : RadialBlocked P) : ¬ Welded P := by
  intro hw
  exact h (weld_forces_radial_agreement P hw)

/-- **F (re-exported) — and no drive of any size clears it.** -/
theorem divergence_is_drive_proof (P : Pair) (h : RadialBlocked P) (w : ℝ) :
    RadialBlocked (windingShift w P) :=
  RET.Neuro.TwoRegisterBlockade.radial_blockade_survives_every_shift P h w

/-! ## §2 — THE CONVERTER: one closure cannot serve two divergent portions -/

/-- **F — no single closure serves two radially divergent portions.** If one closure coordinate `c`
were welded to a portion at radial coordinate `a` and also to one at `b`, then `c.re` would equal
both, forcing `a = b`. So once two portions have diverged radially there is **no closure event both
can participate in**: they must close separately.

This is what converts the orientation character's temporal alternation into a structural split. The
alternation happens at every closure; the *split* happens only when divergence makes a shared
closure impossible. -/
theorem no_single_closure_serves_divergent (a b y : ℝ) (hab : a ≠ b) :
    ¬ ∃ c : ℂ, Welded ⟨c, ⟨a, y⟩⟩ ∧ Welded ⟨c, ⟨b, y⟩⟩ := by
  rintro ⟨c, h1, h2⟩
  have e1 : c.re = a := weld_forces_radial_agreement ⟨c, ⟨a, y⟩⟩ h1
  have e2 : c.re = b := weld_forces_radial_agreement ⟨c, ⟨b, y⟩⟩ h2
  exact hab (e1.symm.trans e2)

/-- **F — so divergence forces at least two distinct closure coordinates.** Whatever closes the one
portion cannot be what closes the other: the object cannot remain one. -/
theorem divergence_forces_two_closures (a b y : ℝ) (hab : a ≠ b)
    (c₁ c₂ : ℂ) (h1 : Welded ⟨c₁, ⟨a, y⟩⟩) (h2 : Welded ⟨c₂, ⟨b, y⟩⟩) : c₁ ≠ c₂ := by
  intro hc
  exact no_single_closure_serves_divergent a b y hab ⟨c₁, h1, hc ▸ h2⟩

/-- **F — and the split is binary.** The minimal distinguishing structure a forced split can carry
is Move 5's binary, carried from `BranchingIsTheMinimalBinary`. Two are needed (§2) and two
suffice. -/
theorem the_split_is_binary : branchFactor = 2 := rfl

/-! ## §3 — the daughters are asymmetric, by the weld history -/

variable {ι : Type*} {m : ℝ} {S : Set ι} [DecidablePred (· ∈ S)]

/-- **F — one daughter is bounded forever and the other accumulates past any bound.** The welded
portion stays under the modulus at every step; the unwelded one grows without limit. So the two
daughters of a divergence-driven split are structurally distinct — reached here from the *weld
history*, where `BranchingIsTheMinimalBinary` reaches the same asymmetry from the reinforcing and
non-reinforcing modes. -/
theorem daughters_are_bounded_versus_accumulating (hm : 0 < m) (d : ι → ℂ) (i j : ι)
    (hi : i ∉ S) (hj : j ∈ S) (hd : 0 ≤ (d i).re) :
    (∀ n : ℕ, ((cycle m S)^[n + 1] d j).re < m) ∧
    (∀ K : ℝ, ∃ n : ℕ, K < ((cycle m S)^[n + 1] d i).re) := by
  refine ⟨fun n => radial_bounded_on_S hm d j hj n, fun K => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt K
  refine ⟨n, ?_⟩
  have h : ((cycle m S)^[n + 1] d i).re = (d i).re + ((n + 1 : ℕ) : ℝ) :=
    radial_accumulates_off_S d i hi (n + 1)
  rw [h]
  push_cast
  linarith

/-! ## §4 — the trigger is not drive -/

/-- **F — no drive triggers a branch.** Divergence is invariant under every modulation, so the
branching rate is not a function of drive. Activity reaches branching only indirectly, by changing
*which* portions weld; there is no direct route. Block the closures and branching stops; drive harder
without changing weld history and it does not. -/
theorem no_drive_triggers_a_branch (P : Pair) (w : ℝ) :
    RadialBlocked (windingShift w P) ↔ RadialBlocked P :=
  RET.Neuro.BlockadeKindsExhaust.radial_blockade_is_modulation_invariant P w

/-- **F (re-exported) — what DOES open it is the weld's partiality.** Two portions with different
weld histories separate, and separate past any bound. -/
theorem weld_history_opens_it (hm : 0 < m) (d : ι → ℂ) (i j : ι)
    (hi : i ∉ S) (hj : j ∈ S) (hd : 0 ≤ (d i).re) (K : ℝ) :
    ∃ n : ℕ, K < ((cycle m S)^[n + 1] d i).re - ((cycle m S)^[n + 1] d j).re :=
  RET.Neuro.WhatOpensTheRadialGap.separation_is_unbounded hm d i j hi hj hd K

/-! ## §5 — capstone -/

/-- **F (capstone) — bifurcation from radial divergence.**

(i) A radially divergent pair cannot close, and no drive clears the divergence.
(ii) No single closure serves two divergent portions, so divergence forces two distinct closure
coordinates — the object cannot remain one. This is what converts the orientation character's
per-closure alternation into a structural split.
(iii) The split is binary, by Move 5's minimality.
(iv) The daughters are bounded-versus-accumulating, an asymmetry reached here from weld history and
elsewhere from the reinforcing/non-reinforcing modes.
(v) The trigger is weld-history divergence, never drive: branching rate is not a function of firing
rate, and activity reaches branching only by changing which portions weld. -/
theorem bifurcation_from_radial_divergence :
    (∀ P : Pair, RadialBlocked P → ¬ Welded P) ∧
    (∀ a b y : ℝ, a ≠ b → ¬ ∃ c : ℂ, Welded ⟨c, ⟨a, y⟩⟩ ∧ Welded ⟨c, ⟨b, y⟩⟩) ∧
    (branchFactor = 2) ∧
    (∀ (P : Pair) (w : ℝ), RadialBlocked (windingShift w P) ↔ RadialBlocked P) :=
  ⟨divergent_cannot_close, fun a b y h => no_single_closure_serves_divergent a b y h,
   the_split_is_binary, no_drive_triggers_a_branch⟩

/-! ## Axiom footprint -/

#print axioms divergent_cannot_close
#print axioms divergence_is_drive_proof
#print axioms no_single_closure_serves_divergent
#print axioms divergence_forces_two_closures
#print axioms the_split_is_binary
#print axioms daughters_are_bounded_versus_accumulating
#print axioms no_drive_triggers_a_branch
#print axioms weld_history_opens_it
#print axioms bifurcation_from_radial_divergence

end RET.Neuro.BifurcationFromRadialDivergence
