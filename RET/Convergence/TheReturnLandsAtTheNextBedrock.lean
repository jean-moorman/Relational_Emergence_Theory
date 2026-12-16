/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnLandsAtTheNextBedrock — the return from a stage is the forced advance carried to the end of
  the rung: every return from rung `n` lands at the bedrock of rung `n + 1`, while each return's length
  differs and the count is conserved, so the landing is shared and no content is erased; the bedrock
  reads `1` at every depth, where the twelve-point body is in equilibrium; every generated term, under
  a realization reading the integration cascade's output at the landing of its argument's return,
  lands there; and in the span-end realization the collapse's output reads `φ` within its rung

## §1 — the return from a stage

The passage's advance is forced to be the carry's step (`TheCarryAndTheGluingAreForced.the_advance_is_the_carry`).
From a stage `x` at depth `k`, `returnLength k x = 2^k − x.cell` advances reach the bedrock of the next
rung (`the_return_lands_at_the_next_bedrock`), and the count is conserved: the landing's count is the
start's count plus the length (`the_return_conserves_the_count`). Returns from one rung share their
landing (`returns_from_one_rung_share_the_landing`), and two different stages of one rung have returns
of different lengths (`the_returns_are_distinct`).

## §2 — the return from a placed position

A placed position's **return landing** is the bedrock of the next rung (`returnLanding`). At every depth,
the return from the position's reading lands at the reading of its return landing
(`the_placed_return_lands_at_every_depth`). The family of return lengths over all depths determines the
stream (`the_lengths_determine_the_position`). On the line a rung's sink end is the next rung's bedrock
and differs from its own rung's bedrock (`the_sink_end_is_the_next_bedrock`,
`the_sink_end_is_not_its_own_rungs_bedrock`); within a rung the forward leg's end and the return leg's
start are one point (`the_legs_meet_at_one_point`).

## §3 — the readings

A placed position's within-rung scale reading at depth `k` is `scaleAddress (cell / 2^k)`
(`withinRungScale`). A bedrock reads `1` at every depth (`the_bedrock_reads_one`); the return leg's start
reads `φ` at every positive depth (`the_return_legs_start_reads_phi`). At `1` the body is in equilibrium
and the lifted reversal carries it into itself (`the_bedrock_is_the_equilibrium`); at `φ` neither
(`the_weld_is_not_the_equilibrium`).

## §4 — generated terms land at the next bedrock

A realization **lands the return** when it reads the integration cascade's output, on the line, at the
return landing of its argument (`LandsTheReturn`). Under any such realization every generated term is,
on the line, the bedrock of the next rung, reading `1` at every depth, in equilibrium and fixed by the
lifted reversal (`generated_terms_land_at_the_next_bedrock`). Two arguments in one rung whose returns
share that landing have returns of different lengths at some depth
(`the_landing_is_shared_and_the_returns_are_not`).

## §5 — the realization by span ends

`spanEnd c` is defined by one rule from the profile's sending bit: the return leg's start when the
coupling's position sends within the passage, the rung's sink end when it does not. `lineQ` reads every
coupling's output at its span end and keeps the argument's rung; the raw seeds are read at the sink end
of rung `0`. The span ends are `highStart` at IRC, GCC, granular, phase, internal and cross-view and
`sinkBits` at the integration cascade (`the_placements_are_the_span_ends`). `lineQ` descends through
every clause of the coupling relation (`lineOn_respects`) and lands the return
(`lineQ_lands_the_return`). The collapse's output reads `φ` within its rung at every positive depth,
while the integration's output lands at the next rung's bedrock
(`the_collapse_reads_the_weld_and_the_return_lands_at_the_next_bedrock`). The bedrock term, IRC's
output, is read at its own span end, the return leg's start (`the_bedrock_term_is_read_at_its_span_end`):
it reads `φ` and lies on no rung's bedrock, while every generated term lands at a bedrock
(`lineQ_separates`).

0-sorry, no `native_decide`.
-/

import RET.Convergence.TheClosedTowerIsTheLine
import RET.Convergence.TheReversalLiftsToTheBridgeProduct
import RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
import RET.Convergence.CanonicalCouplingOrder
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheReturnLandsAtTheNextBedrock

open RET.Convergence.TheCarryAndTheGluingAreForced
  (Bits Stage cellIndex cellIndex_succ cellIndex_bedrock cellIndex_eq_iff cellIndex_lt bedrockBits
   sinkBits bedrockAt next count count_injective count_next read ForcedAdvance
   the_advance_is_the_carry)
open RET.Convergence.TheCarryClosesTheDoublingTower
  (pt pt_eq_iff jump_iff_carry the_bare_limit_has_jumps lowEnd highStart)
open RET.Convergence.TheClosedTowerIsTheLine (Line lpt lpt_eq_iff same_bedrock_iff)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress phi one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half)
open RET.Convergence.ThePositionsAreTheAnticommutingUnits (body)
open RET.Convergence.TheReversalLiftsToTheBridgeProduct (swapIJ swapIJ_preserves_the_body_iff)
open RET.Convergence.JitterbugHalfSystolePassage (Equilibrium equilibrium_iff)
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws
  (FullCouplingRel GenF gccF granularF internalF integrationF)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.CanonicalCouplingOrder (Coupling Position site profile)

/-! ## §1 — the return from a stage -/

/-- **F — `m` forced advances add `m` to the count.** -/
theorem count_iterate_next {k : ℕ} (s : Stage k) (m : ℕ) :
    count (next^[m] s) = count s + m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', count_next, ih]; push_cast; ring

/-- The **length of the return** from a stage: the advances to the end of its rung. -/
def returnLength (k : ℕ) (x : Stage k) : ℕ := 2 ^ k - x.cell

theorem returnLength_pos {k : ℕ} (x : Stage k) : 0 < returnLength k x := by
  have := x.lt; unfold returnLength; omega

/-- **F — THE RETURN LANDS AT THE NEXT BEDROCK.** -/
theorem the_return_lands_at_the_next_bedrock {k : ℕ} (x : Stage k) :
    next^[returnLength k x] x = bedrockAt k (x.rung + 1) := by
  apply count_injective
  rw [count_iterate_next]
  have hle : x.cell ≤ 2 ^ k := x.lt.le
  unfold count returnLength bedrockAt
  push_cast [Nat.cast_sub hle]
  ring

/-- **F — the return conserves the count**: the landing's count is the start's plus the length. -/
theorem the_return_conserves_the_count {k : ℕ} (x : Stage k) :
    count (next^[returnLength k x] x) = count x + returnLength k x :=
  count_iterate_next x _

/-- **F — returns from one rung share their landing.** -/
theorem returns_from_one_rung_share_the_landing {k : ℕ} (x y : Stage k) (h : x.rung = y.rung) :
    next^[returnLength k x] x = next^[returnLength k y] y := by
  rw [the_return_lands_at_the_next_bedrock, the_return_lands_at_the_next_bedrock, h]

/-- **F — AND THE RETURNS ARE DISTINCT.** Two different stages of one rung have returns of different
lengths. -/
theorem the_returns_are_distinct {k : ℕ} (x y : Stage k) (h : x.rung = y.rung) (hne : x ≠ y) :
    returnLength k x ≠ returnLength k y := by
  intro hl
  apply hne
  have hx := x.lt
  have hy := y.lt
  unfold returnLength at hl
  ext
  · exact h
  · omega

/-- **F (re-exported) — every forced advance is the carry's step**, so the return is forced. -/
theorem every_forced_advance_is_the_carry {E : Type}
    {adv : (k : ℕ) → Stage k → Option (Stage k ⊕ E)} (h : ForcedAdvance E adv) (k : ℕ)
    (x : Stage k) : adv k x = some (Sum.inl (next x)) :=
  the_advance_is_the_carry h k x

/-! ## §2 — the return from a placed position -/

/-- A placed position's **return landing**: the bedrock of the next rung. -/
def returnLanding (x : ℤ × Bits) : ℤ × Bits := (x.1 + 1, bedrockBits)

theorem read_returnLanding (k : ℕ) (x : ℤ × Bits) :
    read k (returnLanding x) = bedrockAt k (x.1 + 1) := by
  ext
  · rfl
  · simp [RET.Convergence.TheCarryAndTheGluingAreForced.read, returnLanding, bedrockAt, cellIndex_bedrock]

/-- **F — at every depth, the return from the reading lands at the reading of the return landing.** -/
theorem the_placed_return_lands_at_every_depth (x : ℤ × Bits) (k : ℕ) :
    next^[returnLength k (read k x)] (read k x) = read k (returnLanding x) := by
  rw [the_return_lands_at_the_next_bedrock, read_returnLanding]
  rfl

/-- **F — THE RETURN LENGTHS DETERMINE THE POSITION.** Two streams whose returns have equal lengths at
every depth are equal. -/
theorem the_lengths_determine_the_position (n : ℤ) (s s' : Bits)
    (h : ∀ k, returnLength k (read k (n, s)) = returnLength k (read k (n, s'))) : s = s' := by
  funext i
  have hcell : cellIndex s (i + 1) = cellIndex s' (i + 1) := by
    have hl := h (i + 1)
    have h1 := cellIndex_lt s (i + 1)
    have h2 := cellIndex_lt s' (i + 1)
    simp only [returnLength, RET.Convergence.TheCarryAndTheGluingAreForced.read] at hl
    omega
  exact (cellIndex_eq_iff s s' (i + 1)).mp hcell i (by omega)

/-- **F (re-exported) — on the line a rung's sink end is the next rung's bedrock.** -/
theorem the_sink_end_is_the_next_bedrock (n : ℤ) : lpt (n, sinkBits) = lpt (n + 1, bedrockBits) :=
  RET.Convergence.TheClosedTowerIsTheLine.the_sink_end_is_the_next_bedrock n

/-- **F — a rung's sink end is not that rung's bedrock.** -/
theorem the_sink_end_is_not_its_own_rungs_bedrock (n : ℤ) :
    lpt (n, sinkBits) ≠ lpt (n, bedrockBits) := by
  rw [Ne, lpt_eq_iff]
  rintro (⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩)
  · have := congrFun ((same_bedrock_iff sinkBits).mp h) 0
    simp [sinkBits, bedrockBits] at this
  · simp at h
  · simp at h

/-- **F — within a rung, the forward leg's end and the return leg's start are one point.** -/
theorem the_legs_meet_at_one_point : pt lowEnd = pt highStart :=
  (pt_eq_iff _ _).mpr (Or.inr (Or.inl ((jump_iff_carry _ _).mp the_bare_limit_has_jumps)))

/-! ## §3 — the readings -/

/-- A placed position's **within-rung scale reading** at depth `k`. -/
noncomputable def withinRungScale (x : ℤ × Bits) (k : ℕ) : ℝ :=
  scaleAddress ((cellIndex x.2 k : ℝ) / 2 ^ k)

/-- **F — a bedrock reads `1` at every depth.** -/
theorem the_bedrock_reads_one (n : ℤ) (k : ℕ) : withinRungScale (n, bedrockBits) k = 1 := by
  simp [withinRungScale, cellIndex_bedrock, scaleAddress_zero']

theorem cellIndex_highStart (k : ℕ) : cellIndex highStart (k + 1) = 2 ^ k := by
  induction k with
  | zero => simp [cellIndex, highStart]
  | succ k ih =>
    rw [cellIndex_succ, ih, pow_succ]
    simp [highStart]
    ring

/-- **F — the return leg's start reads `φ` at every positive depth.** -/
theorem the_return_legs_start_reads_phi (n : ℤ) (k : ℕ) :
    withinRungScale (n, highStart) (k + 1) = phi := by
  unfold withinRungScale
  simp only
  rw [cellIndex_highStart]
  have h : ((2 ^ k : ℕ) : ℝ) / 2 ^ (k + 1) = 1 / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [h, scaleAddress_half]

/-- **F — at the bedrock's reading the body is in equilibrium, and the lifted reversal fixes it.** -/
theorem the_bedrock_is_the_equilibrium : Equilibrium 1 ∧ ∀ x ∈ body 1, swapIJ x ∈ body 1 :=
  ⟨(equilibrium_iff 1).mpr rfl, (swapIJ_preserves_the_body_iff 1 one_pos).mpr rfl⟩

/-- **F — at the weld's reading it is not.** -/
theorem the_weld_is_not_the_equilibrium :
    ¬ Equilibrium phi ∧ ¬ ∀ x ∈ body phi, swapIJ x ∈ body phi := by
  have hne : phi ≠ 1 := ne_of_gt one_lt_phi
  have hpos : (0 : ℝ) < phi := lt_trans one_pos one_lt_phi
  exact ⟨fun h => hne ((equilibrium_iff phi).mp h),
    fun h => hne ((swapIJ_preserves_the_body_iff phi hpos).mp h)⟩

/-! ## §4 — generated terms land at the next bedrock -/

/-- A realization **lands the return** when it reads the integration cascade's output, on the line, at
the return landing of its argument. -/
def LandsTheReturn {α : Type} (R : GenF α → ℤ × Bits) : Prop :=
  ∀ q : GenF α, lpt (R (integrationF q)) = lpt (returnLanding (R q))

/-- **F — GENERATED TERMS LAND AT THE NEXT BEDROCK.** -/
theorem generated_terms_land_at_the_next_bedrock {α : Type} (R : GenF α → ℤ × Bits)
    (hR : LandsTheReturn R) {q : GenF α} (hq : GeneratedTerm q) :
    ∃ n : ℤ, lpt (R q) = lpt (n, bedrockBits) ∧ (∀ k, withinRungScale (n, bedrockBits) k = 1) ∧
      Equilibrium 1 ∧ (∀ x ∈ body 1, swapIJ x ∈ body 1) := by
  obtain ⟨p, rfl⟩ := hq
  exact ⟨(R p).1 + 1, hR p, the_bedrock_reads_one _, the_bedrock_is_the_equilibrium⟩

/-- **F — THE LANDING IS SHARED AND THE RETURNS ARE NOT.** Two arguments in one rung land, as generated
terms, at the same point; if they are different positions, their returns have different lengths at some
depth. -/
theorem the_landing_is_shared_and_the_returns_are_not {α : Type} (R : GenF α → ℤ × Bits)
    (hR : LandsTheReturn R) (p p' : GenF α) (hrung : (R p).1 = (R p').1) (hne : R p ≠ R p') :
    lpt (R (integrationF p)) = lpt (R (integrationF p')) ∧
    ∃ k, returnLength k (read k (R p)) ≠ returnLength k (read k (R p')) := by
  refine ⟨by rw [hR, hR]; unfold returnLanding; rw [hrung], ?_⟩
  by_contra hc
  push Not at hc
  apply hne
  have h2 : (R p).2 = (R p').2 := by
    apply the_lengths_determine_the_position (R p).1
    intro k
    have := hc k
    simpa [RET.Convergence.TheCarryAndTheGluingAreForced.read, hrung] using this
  exact Prod.ext hrung h2

/-! ## §5 — the realization by span ends -/

/-- A coupling's **span end** on the rung (a definition), read off its profile's sending bit: the
return leg's start when its position sends within the passage, the rung's sink end when it does not. -/
def spanEnd (c : Coupling) : Bits := if (profile (site c)).2 then highStart else sinkBits

/-- The **line realization** on cascade terms (a definition): each coupling keeps its argument's rung
and reads its output at its span end; the bedrock term is on rung `0`, and a raw seed at rung `0`'s sink
end. -/
def lineOn {α : Type} : Gen α → ℤ × Bits
  | .irc => (0, spanEnd .irc)
  | .raw _ => (0, sinkBits)
  | .gcc x => ((lineOn x).1, spanEnd .gcc)
  | .internal x => ((lineOn x).1, spanEnd .internal)
  | .crossView x => ((lineOn x).1, spanEnd .crossView)
  | .phase x => ((lineOn x).1, spanEnd .phase)
  | .granular x => ((lineOn x).1, spanEnd .granular)
  | .integration x => ((lineOn x).1, spanEnd .integration)

/-- **F — the placements are the span ends.** IRC, GCC, granular, phase, internal and cross-view send
within the passage, so their span end is the return leg's start; the integration cascade does not, so
its span end is the rung's sink end. -/
theorem the_placements_are_the_span_ends :
    spanEnd .irc = highStart ∧ spanEnd .gcc = highStart ∧ spanEnd .granular = highStart ∧
    spanEnd .phase = highStart ∧ spanEnd .internal = highStart ∧
    spanEnd .crossView = highStart ∧ spanEnd .integration = sinkBits := by
  have h : ∀ c : Coupling, c ≠ .integration → (profile (site c)).2 = true := by decide
  have hi : (profile (site Coupling.integration)).2 = false := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | simp only [spanEnd, h _ (by decide), if_true]
    | simp only [spanEnd, hi]; rfl

/-- **F — it descends through every clause of the coupling relation.** -/
theorem lineOn_respects {α : Type} {a b : Gen α} (h : FullCouplingRel a b) :
    lineOn a = lineOn b := by
  induction h with
  | gcc_idem x => rfl
  | phase_idem x => rfl
  | gcc_congr h ih => simp only [lineOn, ih]
  | internal_congr h ih => simp only [lineOn, ih]
  | phase_congr h ih => simp only [lineOn, ih]
  | granular_congr h ih => simp only [lineOn, ih]
  | integration_congr h ih => simp only [lineOn, ih]
  | crossView_congr h ih => simp only [lineOn, ih]

/-- The line realization on the coupling quotient. -/
def lineQ {α : Type} : GenF α → ℤ × Bits :=
  Quot.lift lineOn (fun _ _ h => lineOn_respects h)

theorem lineQ_integration {α : Type} (q : GenF α) :
    lineQ (integrationF q) = ((lineQ q).1, sinkBits) := by
  rw [← the_placements_are_the_span_ends.2.2.2.2.2.2]
  exact Quot.inductionOn q (fun _ => rfl)

theorem lineQ_gcc {α : Type} (q : GenF α) :
    lineQ (gccF q) = ((lineQ q).1, highStart) := by
  rw [← the_placements_are_the_span_ends.2.1]
  exact Quot.inductionOn q (fun _ => rfl)

theorem lineQ_internal {α : Type} (q : GenF α) :
    lineQ (internalF q) = ((lineQ q).1, highStart) := by
  rw [← the_placements_are_the_span_ends.2.2.2.2.1]
  exact Quot.inductionOn q (fun _ => rfl)

/-- **F — it lands the return.** -/
theorem lineQ_lands_the_return {α : Type} : LandsTheReturn (lineQ (α := α)) := by
  intro q
  rw [lineQ_integration]
  exact the_sink_end_is_the_next_bedrock _

/-- **F — THE COLLAPSE READS THE WELD AND THE RETURN LANDS AT THE NEXT BEDROCK.** In the span-end
realization the collapse's output reads `φ` within its argument's rung at every positive depth, and the
integration's output lands at the bedrock of the next rung. -/
theorem the_collapse_reads_the_weld_and_the_return_lands_at_the_next_bedrock {α : Type} (q : GenF α)
    (k : ℕ) :
    withinRungScale (lineQ (gccF q)) (k + 1) = phi ∧
    lpt (lineQ (integrationF q)) = lpt ((lineQ q).1 + 1, bedrockBits) := by
  refine ⟨?_, ?_⟩
  · rw [lineQ_gcc]; exact the_return_legs_start_reads_phi _ k
  · rw [lineQ_integration]; exact the_sink_end_is_the_next_bedrock _

/-- **F — THE BEDROCK TERM IS READ AT ITS SPAN END.** IRC's profile sends within the passage, so its
output — the bedrock term — is read at the return leg's start, on rung `0`. -/
theorem the_bedrock_term_is_read_at_its_span_end {α : Type} :
    (profile Position.irc).2 = true ∧ lineQ (α := α) (GenF.mk Gen.irc) = (0, highStart) :=
  ⟨by decide, by
    show ((0 : ℤ), spanEnd Coupling.irc) = (0, highStart)
    rw [the_placements_are_the_span_ends.1]⟩

/-- **F — THE REALIZATION SEPARATES.** The bedrock term reads `φ` and lies on no rung's bedrock; every
generated term lands at a bedrock. -/
theorem lineQ_separates {α : Type} :
    (∀ k, withinRungScale (lineQ (α := α) (GenF.mk Gen.irc)) (k + 1) = phi) ∧
    (∀ m : ℤ, lpt (lineQ (α := α) (GenF.mk Gen.irc)) ≠ lpt (m, bedrockBits)) ∧
    (∀ q : GenF α, GeneratedTerm q → ∃ n : ℤ, lpt (lineQ q) = lpt (n, bedrockBits)) := by
  refine ⟨fun k => ?_, fun m => ?_, fun q hq => ?_⟩
  · rw [the_bedrock_term_is_read_at_its_span_end.2]
    exact the_return_legs_start_reads_phi 0 k
  · rw [the_bedrock_term_is_read_at_its_span_end.2]
    rw [Ne, lpt_eq_iff]
    rintro (⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩)
    · have := congrFun ((same_bedrock_iff highStart).mp h) 0
      simp [highStart, bedrockBits] at this
    · have := congrFun h 1
      simp [highStart, sinkBits] at this
    · have := congrFun h 0
      simp [highStart, bedrockBits] at this
  · obtain ⟨n, h, -⟩ := generated_terms_land_at_the_next_bedrock _ lineQ_lands_the_return hq
    exact ⟨n, h⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — the return lands at the next bedrock.**

(i) From a stage, the forced advance reaches the next rung's bedrock after `2^k − cell` steps, and the
count is conserved; returns from one rung share their landing, and different stages have returns of
different lengths.
(ii) From a placed position, the return lands at the next rung's bedrock at every depth, and the return
lengths over all depths determine the position. On the line a rung's sink end is the next rung's bedrock
and not its own; within a rung the forward leg's end and the return leg's start are one point.
(iii) A bedrock reads `1` at every depth, where the body is in equilibrium and fixed by the lifted
reversal; the return leg's start reads `φ`, where it is not.
(iv) Under any realization reading the integration cascade's output at its argument's return landing,
every generated term lands at the next rung's bedrock, and returns sharing that landing from different
positions differ in length.
(v) The span-end realization places every coupling's output by one rule from its profile, descends,
lands the return, reads the collapse's output at `φ` within its rung, reads its bedrock term at IRC's own
span end, the return leg's start, and separates it from the generated terms. -/
theorem the_return_lands_at_the_next_bedrock_capstone :
    (∀ (k : ℕ) (x : Stage k), next^[returnLength k x] x = bedrockAt k (x.rung + 1)) ∧
    (∀ (k : ℕ) (x : Stage k), count (next^[returnLength k x] x) = count x + returnLength k x) ∧
    (∀ (k : ℕ) (x y : Stage k), x.rung = y.rung → x ≠ y → returnLength k x ≠ returnLength k y) ∧
    (∀ (x : ℤ × Bits) (k : ℕ),
      next^[returnLength k (read k x)] (read k x) = read k (returnLanding x)) ∧
    (∀ (n : ℤ) (s s' : Bits),
      (∀ k, returnLength k (read k (n, s)) = returnLength k (read k (n, s'))) → s = s') ∧
    (∀ n : ℤ, lpt (n, sinkBits) = lpt (n + 1, bedrockBits)) ∧
    (∀ n : ℤ, lpt (n, sinkBits) ≠ lpt (n, bedrockBits)) ∧
    (pt lowEnd = pt highStart) ∧
    (∀ (n : ℤ) (k : ℕ), withinRungScale (n, bedrockBits) k = 1) ∧
    (∀ (n : ℤ) (k : ℕ), withinRungScale (n, highStart) (k + 1) = phi) ∧
    (Equilibrium 1 ∧ ∀ x ∈ body 1, swapIJ x ∈ body 1) ∧
    (¬ Equilibrium phi) ∧
    (∀ {α : Type} (R : GenF α → ℤ × Bits), LandsTheReturn R →
      ∀ q : GenF α, GeneratedTerm q → ∃ n : ℤ, lpt (R q) = lpt (n, bedrockBits) ∧
        (∀ k, withinRungScale (n, bedrockBits) k = 1) ∧
        Equilibrium 1 ∧ (∀ x ∈ body 1, swapIJ x ∈ body 1)) ∧
    (spanEnd .irc = highStart ∧ spanEnd .gcc = highStart ∧ spanEnd .granular = highStart ∧
      spanEnd .phase = highStart ∧ spanEnd .internal = highStart ∧
      spanEnd .crossView = highStart ∧ spanEnd .integration = sinkBits) ∧
    (∀ {α : Type}, LandsTheReturn (lineQ (α := α))) ∧
    (∀ {α : Type} (q : GenF α) (k : ℕ), withinRungScale (lineQ (gccF q)) (k + 1) = phi ∧
      lpt (lineQ (integrationF q)) = lpt ((lineQ q).1 + 1, bedrockBits)) ∧
    (∀ {α : Type} (m : ℤ), lpt (lineQ (α := α) (GenF.mk Gen.irc)) ≠ lpt (m, bedrockBits)) :=
  ⟨fun _ x => the_return_lands_at_the_next_bedrock x,
   fun _ x => the_return_conserves_the_count x,
   fun _ x y h hne => the_returns_are_distinct x y h hne,
   the_placed_return_lands_at_every_depth, the_lengths_determine_the_position,
   the_sink_end_is_the_next_bedrock, the_sink_end_is_not_its_own_rungs_bedrock,
   the_legs_meet_at_one_point, the_bedrock_reads_one, the_return_legs_start_reads_phi,
   the_bedrock_is_the_equilibrium, the_weld_is_not_the_equilibrium.1,
   fun R hR q hq => generated_terms_land_at_the_next_bedrock R hR hq,
   the_placements_are_the_span_ends, lineQ_lands_the_return,
   the_collapse_reads_the_weld_and_the_return_lands_at_the_next_bedrock,
   fun m => lineQ_separates.2.1 m⟩

/-! ## Axiom footprint -/

#print axioms the_return_lands_at_the_next_bedrock
#print axioms the_return_conserves_the_count
#print axioms the_returns_are_distinct
#print axioms the_placed_return_lands_at_every_depth
#print axioms the_lengths_determine_the_position
#print axioms the_sink_end_is_not_its_own_rungs_bedrock
#print axioms the_legs_meet_at_one_point
#print axioms the_bedrock_reads_one
#print axioms the_return_legs_start_reads_phi
#print axioms the_bedrock_is_the_equilibrium
#print axioms the_weld_is_not_the_equilibrium
#print axioms generated_terms_land_at_the_next_bedrock
#print axioms the_landing_is_shared_and_the_returns_are_not
#print axioms the_placements_are_the_span_ends
#print axioms lineOn_respects
#print axioms lineQ_lands_the_return
#print axioms the_collapse_reads_the_weld_and_the_return_lands_at_the_next_bedrock
#print axioms the_bedrock_term_is_read_at_its_span_end
#print axioms lineQ_separates
#print axioms the_return_lands_at_the_next_bedrock_capstone

end RET.Convergence.TheReturnLandsAtTheNextBedrock
