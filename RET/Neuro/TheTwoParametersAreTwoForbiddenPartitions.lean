/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions — the equilibrium and the regularity are
  No-Privileged-Selection applied to the level's TWO kinds of otherness; they have no common
  solution, so no configuration rests and the passage is forced; and the two parameters they force
  are the two presentations, carrying lift values `1` and `φ` exactly one half-systole apart

`RegularityIsNoPrivilegedSelection` derived φ by forbidding one partition — the within-view against
between-view split of the neighbour relation. This module adds the other condition and finds that
the two together say something neither says alone.

## §3 — the equilibrium is the AMBIENT partition (C4)

A content at a level stands in two kinds of outward relation: to the **ambient** — the centre every
content is equidistant from (`arena_concyclic`) — and to a **peer in another view**. That is a
genuine two-block partition of its outward relations, hence privileged
(`the_ambient_partition_is_privileged`), and the configuration realizes it exactly when its grading
tells the two apart:

  > `ambient_grade` — a relation to the centre has squared extent `1 + t²`;
  > `peer_grade` — a relation to a peer across views has `2t² − 2t + 2`;
  > `realizes_ambient_iff_not_unity` — the grading tells them apart **iff `t ≠ 1`**.

So `equilibrium_is_the_ambient_partition`: the shipped `Equilibrium` **is** the demand that the
ambient not be readable off the level's own content, and it forces `t = 1`. The ambient is not a
privileged position; where it is one, the principle is violated.

## §5 — the two demands have no common solution, so the flex is forced

`the_two_conditions_are_incompatible` — no parameter satisfies both, because equilibrium forces
`t = 1` and regularity forces `t² = t + 1`, and `1 ≠ 2`. Hence

  > `every_parameter_realizes_a_forbidden_partition` — at **every** `t`, at least one of the two
  > forbidden distinctions is readable.

There is therefore no admissible resting configuration. The level cannot sit anywhere; it can only
satisfy one demand at a time, at `t = 1` and at `t = φ`, and it must traverse between them. **The
flex is not an option the level has — it is what the principle leaves it.** This is the geometric
arc's "the equilibrium is not a resting state, it flexes", derived rather than described, and it is
what `equilibrium_still_realizes_the_partition` was half of.

## §6 — and the two parameters are the two presentations (C2)

On the rung carrier the radial coordinate counts **half-systoles**, so
`the_presentation_ratio_is_phi`: one radial half-turn multiplies the lift by exactly `φ`. Hence the
two presentation classes carry lift values `1` and `φ` (`ground_lift_is_one`,
`antipodal_lift_is_phi`) and are separated by exactly one half-systole
(`passage_is_half_systole`, re-exported) — which is what a parity on a depth coordinate cannot say,
and what the neural pair has been missing.

Both classes are inhabited (`both_presentations_are_inhabited`), and the reason is structural: the
carrier counts half-systoles, so the second presentation is an integer step away. A carrier counting
**whole** systoles cannot reach it at all (`the_second_presentation_needs_the_continuum`,
re-exported) — which is exactly the failure mode of halving a whole-period count.

## Honest scope

F (0-sorry, no `native_decide`): every theorem below. The No-Privileged-Selection template of §1 is
proved generically here (any type with decidable equality) rather than re-derived per arena.

IDENTIFIED (named, and the only step not proved): that `Unprivileged` — invariance under the arena's
permutations — is the faithful encoding of No-Privileged-Selection for a figure. The same single
identification `CompleteFigureIsTheBridgePrinciple` names, carried unchanged.

NOT claimed: that a level occupies any particular parameter, or that the traversal has a rate. What
is shown is that no parameter satisfies both demands and that the two it satisfies singly are the
passage's endpoints.

No domain term occurs in any statement.
-/

import RET.Neuro.RegularityIsNoPrivilegedSelection
import RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
import Mathlib

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions

open RET.Convergence.JitterbugHalfSystolePassage
  (Equilibrium AllEdgesEqual equilibrium_iff allEdgesEqual_iff_golden allEdgesEqual_iff_phi
   passage_is_half_systole)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (phi systole systole_pos scaleAddress one_lt_phi)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection (phi_pos)
open RET.Neuro.RegularityIsNoPrivilegedSelection
  (V view px py pz sqd nbr arena_concyclic within_grade cross_grade
   MetricRealizesTheViewPartition realizes_iff_not_golden no_privileged_partition_forces_golden)
open RET.Neuro.TheCycleInstantiatedAtTheInnerLevels
  (Rung flexRung dualRung cls cls_surjective rungToCover the_level_carries_the_cycle)
open RET.Neuro.ClosureCycleIsForcedAtEveryLevel
  (flexLift the_second_presentation_needs_the_continuum)

/-! ## §1 — the No-Privileged-Selection template, generically -/

/-- **A figure is UNPRIVILEGED** when no pair is distinguished: invariant under every permutation of
the arena. The encoding of No-Privileged-Selection for a figure, and the one identification here. -/
def Unprivileged {α : Type} (R : α → α → Prop) : Prop :=
  ∀ (σ : Equiv.Perm α) (u v : α), R (σ u) (σ v) ↔ R u v

/-- **A partition figure** — related exactly when the labels agree. -/
def partitionFigure {α β : Type} [DecidableEq β] (f : α → β) : α → α → Prop := fun u v => f u = f v

/-- **F — the permutations of any arena are 2-transitive**, constructed as a composite of two
transpositions. Generic: no cardinality and no decidability of the arena is used. -/
theorem perm_two_transitive {α : Type} [DecidableEq α] (u v u' v' : α)
    (huv : u ≠ v) (huv' : u' ≠ v') :
    ∃ σ : Equiv.Perm α, σ u = u' ∧ σ v = v' := by
  classical
  refine ⟨(Equiv.swap u u').trans (Equiv.swap (Equiv.swap u u' v) v'), ?_, ?_⟩
  · have h1 : (Equiv.swap u u') u = u' := Equiv.swap_apply_left u u'
    have hne : (Equiv.swap u u') v ≠ u' := by
      intro hc
      apply huv
      have : (Equiv.swap u u') v = (Equiv.swap u u') u := by rw [hc, h1]
      exact ((Equiv.swap u u').injective this).symm
    simp only [Equiv.trans_apply, h1]
    exact Equiv.swap_apply_of_ne_of_ne (fun hc => hne hc.symm) huv'
  · simp only [Equiv.trans_apply]
    exact Equiv.swap_apply_left _ _

/-- **F — the dichotomy.** An unprivileged figure relates every distinct pair, or none. -/
theorem unprivileged_is_empty_or_complete {α : Type} [DecidableEq α]
    (R : α → α → Prop) (hU : Unprivileged R) :
    (∀ u v : α, u ≠ v → R u v) ∨ (∀ u v : α, u ≠ v → ¬ R u v) := by
  classical
  by_cases h : ∃ a b : α, a ≠ b ∧ R a b
  · left
    obtain ⟨a, b, hab, hR⟩ := h
    intro u v huv
    obtain ⟨σ, hσu, hσv⟩ := perm_two_transitive a b u v hab huv
    have hinv := hU σ a b
    rw [hσu, hσv] at hinv
    exact hinv.mpr hR
  · right
    intro u v huv hR
    exact h ⟨u, v, huv, hR⟩

/-- **F — so only the degenerate partitions are unprivileged.** -/
theorem only_trivial_partitions_are_unprivileged {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hU : Unprivileged (partitionFigure f)) :
    (∀ u v : α, f u = f v) ∨ (∀ u v : α, u ≠ v → f u ≠ f v) := by
  rcases unprivileged_is_empty_or_complete (partitionFigure f) hU with h | h
  · left
    intro u v
    by_cases huv : u = v
    · rw [huv]
    · exact h u v huv
  · right
    intro u v huv
    exact h u v huv

/-- **F — a partition with genuine block structure is PRIVILEGED**: it carries a distinction with no
source. -/
theorem genuine_partition_is_privileged {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β)
    (h1 : ∃ u v : α, u ≠ v ∧ f u = f v) (h2 : ∃ u v : α, f u ≠ f v) :
    ¬ Unprivileged (partitionFigure f) := by
  intro hU
  rcases only_trivial_partitions_are_unprivileged f hU with h | h
  · obtain ⟨u, v, huv⟩ := h2; exact huv (h u v)
  · obtain ⟨u, v, huv, hfe⟩ := h1; exact h u v huv hfe

/-! ## §2 — the arena extended by its centre -/

/-- The arena together with the point every content is equidistant from. -/
inductive Point
  /-- The centre. -/
  | ctr
  /-- A content of the arena. -/
  | pt (v : V)
deriving DecidableEq, Repr

/-- The first coordinate, with the centre at the origin. -/
def qx (t : ℝ) : Point → ℝ
  | .ctr => 0
  | .pt v => px t v

/-- The second. -/
def qy (t : ℝ) : Point → ℝ
  | .ctr => 0
  | .pt v => py t v

/-- The third. -/
def qz (t : ℝ) : Point → ℝ
  | .ctr => 0
  | .pt v => pz t v

/-- The squared extent between two points of the extended arena. -/
def sqdP (t : ℝ) (p q : Point) : ℝ :=
  (qx t p - qx t q) ^ 2 + (qy t p - qy t q) ^ 2 + (qz t p - qz t q) ^ 2

/-- **F — the extent from the centre to any content is `1 + t²`, the same for all of them.** This is
`arena_concyclic`: the centre is not near some contents and far from others. -/
theorem centre_to_content (t : ℝ) (v : V) : sqdP t .ctr (.pt v) = 1 + t ^ 2 := by
  have h := arena_concyclic t v
  simp only [sqdP, qx, qy, qz]
  linear_combination h

/-- **F — and it is symmetric.** -/
theorem content_to_centre (t : ℝ) (v : V) : sqdP t (.pt v) .ctr = 1 + t ^ 2 := by
  have h := arena_concyclic t v
  simp only [sqdP, qx, qy, qz]
  linear_combination h

/-- **F — between two contents the extended grading is the arena's own.** -/
theorem content_to_content (t : ℝ) (u v : V) : sqdP t (.pt u) (.pt v) = sqd t u v := rfl

/-! ## §3 — the AMBIENT partition, and the equilibrium (C4) -/

/-- The label separating the centre from the contents. -/
def isContent : Point → ℕ
  | .ctr => 0
  | .pt _ => 1

/-- An outward relation **to the ambient**. -/
def AmbientPair (p q : Point) : Prop :=
  (p = Point.ctr ∧ q ≠ Point.ctr) ∨ (q = Point.ctr ∧ p ≠ Point.ctr)

/-- An outward relation **to a peer in another view**. -/
def PeerPair (p q : Point) : Prop :=
  ∃ u v : V, p = .pt u ∧ q = .pt v ∧ nbr u v = true ∧ view u ≠ view v

/-- **F — a relation to the ambient has squared extent `1 + t²`.** -/
theorem ambient_grade (t : ℝ) {p q : Point} (h : AmbientPair p q) : sqdP t p q = 1 + t ^ 2 := by
  rcases h with ⟨hp, hq⟩ | ⟨hq, hp⟩
  · subst hp
    cases q with
    | ctr => exact absurd rfl hq
    | pt v => exact centre_to_content t v
  · subst hq
    cases p with
    | ctr => exact absurd rfl hp
    | pt v => exact content_to_centre t v

/-- **F — a relation to a peer across views has squared extent `2t² − 2t + 2`.** -/
theorem peer_grade (t : ℝ) {p q : Point} (h : PeerPair p q) :
    sqdP t p q = 2 * t ^ 2 - 2 * t + 2 := by
  obtain ⟨u, v, rfl, rfl, hn, hv⟩ := h
  rw [content_to_content]
  exact cross_grade t u v hn hv

/-- **F — THE AMBIENT PARTITION IS GENUINE, HENCE PRIVILEGED.** Two contents share the label and the
centre does not, so the split carries a distinction with no source — the kind the principle
forbids. -/
theorem the_ambient_partition_is_privileged : ¬ Unprivileged (partitionFigure isContent) := by
  refine genuine_partition_is_privileged isContent
    ⟨Point.pt V.a0, Point.pt V.a1, by decide, by decide⟩ ⟨Point.ctr, Point.pt V.a0, by decide⟩

/-- The configuration **realizes** the ambient partition when its grading tells a relation to the
ambient from a relation to a peer. -/
def MetricRealizesTheAmbientPartition (t : ℝ) : Prop :=
  ∃ p q p' q' : Point, AmbientPair p q ∧ PeerPair p' q' ∧ sqdP t p q ≠ sqdP t p' q'

/-- **F — the grading realizes the ambient partition exactly when `t ≠ 1`.** -/
theorem realizes_ambient_iff_not_unity (t : ℝ) :
    MetricRealizesTheAmbientPartition t ↔ t ≠ 1 := by
  constructor
  · rintro ⟨p, q, p', q', ha, hb, hne⟩ ht
    apply hne
    rw [ambient_grade t ha, peer_grade t hb, ht]
    norm_num
  · intro ht
    refine ⟨Point.ctr, Point.pt V.a0, Point.pt V.a0, Point.pt V.b0,
      Or.inl ⟨rfl, by decide⟩, ⟨V.a0, V.b0, rfl, rfl, by decide, by decide⟩, ?_⟩
    rw [ambient_grade t (Or.inl ⟨rfl, by decide⟩),
      peer_grade t ⟨V.a0, V.b0, rfl, rfl, by decide, by decide⟩]
    intro hc
    apply ht
    nlinarith [sq_nonneg (t - 1), hc]

/-- **F — THE FORCING (C4). A configuration realizing no ambient partition has `t = 1`.** -/
theorem no_privileged_ambient_forces_unity (t : ℝ)
    (h : ¬ MetricRealizesTheAmbientPartition t) : t = 1 := by
  by_contra hc
  exact h ((realizes_ambient_iff_not_unity t).mpr hc)

/-- **F — and the condition IS the shipped equilibrium.** So `Equilibrium` is not an aesthetic
preference for a symmetric figure: it is the demand that the ambient not be readable off the level's
own content. -/
theorem equilibrium_is_the_ambient_partition (t : ℝ) :
    ¬ MetricRealizesTheAmbientPartition t ↔ Equilibrium t := by
  rw [equilibrium_iff]
  constructor
  · exact no_privileged_ambient_forces_unity t
  · intro ht hr
    exact (realizes_ambient_iff_not_unity t).mp hr ht

/-! ## §4 — the view partition, and the regularity (C3), re-exported -/

/-- **F (re-exported) — the grading realizes the within-against-between-view partition exactly when
the parameter is not golden.** -/
theorem realizes_view_iff_not_golden (t : ℝ) :
    MetricRealizesTheViewPartition t ↔ t ^ 2 ≠ t + 1 :=
  realizes_iff_not_golden t

/-- **F (re-exported) — so a configuration realizing no view partition is golden.** -/
theorem no_privileged_view_forces_golden (t : ℝ)
    (h : ¬ MetricRealizesTheViewPartition t) : t ^ 2 = t + 1 :=
  no_privileged_partition_forces_golden t h

/-! ## §5 — the two demands have no common solution, so the passage is forced -/

/-- **F — the two conditions are incompatible.** Equilibrium forces `t = 1` and regularity forces
`t² = t + 1`; at `t = 1` that reads `1 = 2`. -/
theorem the_two_conditions_are_incompatible :
    ¬ ∃ t : ℝ, Equilibrium t ∧ AllEdgesEqual t := by
  rintro ⟨t, he, ha⟩
  rw [equilibrium_iff] at he
  rw [allEdgesEqual_iff_golden] at ha
  rw [he] at ha
  norm_num at ha

/-- **F — SO AT EVERY PARAMETER AT LEAST ONE FORBIDDEN DISTINCTION IS READABLE.** There is no
admissible resting configuration: whatever `t` is, the level's own grading realizes either the
ambient partition or the view partition. -/
theorem every_parameter_realizes_a_forbidden_partition (t : ℝ) :
    MetricRealizesTheAmbientPartition t ∨ MetricRealizesTheViewPartition t := by
  by_contra hc
  push_neg at hc
  obtain ⟨h1, h2⟩ := hc
  have e1 : t = 1 := no_privileged_ambient_forces_unity t h1
  have e2 : t ^ 2 = t + 1 := no_privileged_view_forces_golden t h2
  rw [e1] at e2
  norm_num at e2

/-- **F — THE PASSAGE IS FORCED.** The two demands are satisfied at two different parameters and at
no common one, and at every parameter at least one is violated. So the level cannot rest: it can
meet the principle only one demand at a time, at the two ends, and the traverse between them is what
the principle leaves it rather than a motion added to it. -/
theorem the_passage_is_forced :
    (¬ ∃ t : ℝ, Equilibrium t ∧ AllEdgesEqual t) ∧
    (∀ t : ℝ, MetricRealizesTheAmbientPartition t ∨ MetricRealizesTheViewPartition t) ∧
    (¬ MetricRealizesTheAmbientPartition 1) ∧
    (¬ MetricRealizesTheViewPartition phi) := by
  refine ⟨the_two_conditions_are_incompatible, every_parameter_realizes_a_forbidden_partition,
    ?_, ?_⟩
  · rw [realizes_ambient_iff_not_unity]; simp
  · rw [realizes_view_iff_not_golden]
    simp only [ne_eq, not_not]
    exact RET.Convergence.MutualForcingNoSelfMediation.phi_sq'

/-- **F — and the separation between the two parameters is exactly one half-systole**, re-exported:
the traverse the principle forces is the half-systole passage and not some other displacement. -/
theorem the_separation_is_a_half_systole :
    Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2 :=
  passage_is_half_systole

/-! ## §6 — the two parameters are the two presentations, carrying `1` and `φ` (C2) -/

/-- **F — a half-systole exponentiates to `φ`.** -/
theorem half_systole_exponentiates_to_phi : Real.exp (systole / 2) = phi := by
  have h : systole / 2 = Real.log phi := by
    show 2 * Real.log phi / 2 = Real.log phi
    ring
  rw [h, Real.exp_log phi_pos]

/-- **F — THE PRESENTATION RATIO IS φ.** One radial half-turn multiplies the level's lift by exactly
`φ`. This is what a parity on a depth coordinate cannot say: the two presentation classes are not
merely two, they are separated by the golden factor. -/
theorem the_presentation_ratio_is_phi (x : Rung) :
    Real.exp ((rungToCover (flexRung x)).re) = phi * Real.exp ((rungToCover x).re) := by
  have hre : (rungToCover (flexRung x)).re = (rungToCover x).re + systole / 2 := by
    simp only [rungToCover, flexRung]
    push_cast
    ring
  rw [hre, Real.exp_add, half_systole_exponentiates_to_phi, mul_comm]

/-- **F — the ground presentation carries lift value `1`.** -/
theorem ground_lift_is_one (k : ℤ) : Real.exp ((rungToCover (0, k)).re) = 1 := by
  simp [rungToCover]

/-- **F — and the antipodal presentation carries `φ`.** -/
theorem antipodal_lift_is_phi (k : ℤ) : Real.exp ((rungToCover (1, k)).re) = phi := by
  have h : (rungToCover ((1 : ℤ), k)).re = systole / 2 := by
    simp [rungToCover]
  rw [h, half_systole_exponentiates_to_phi]

/-- **F (assembled) — the two presentations carry `1` and `φ`, one half-turn apart.** -/
theorem the_two_presentations_carry_one_and_phi :
    (∀ k : ℤ, Real.exp ((rungToCover (0, k)).re) = 1) ∧
    (∀ k : ℤ, Real.exp ((rungToCover (1, k)).re) = phi) ∧
    (∀ x : Rung, Real.exp ((rungToCover (flexRung x)).re)
      = phi * Real.exp ((rungToCover x).re)) :=
  ⟨ground_lift_is_one, antipodal_lift_is_phi, the_presentation_ratio_is_phi⟩

/-- **F — both presentations are inhabited at the level.** All four corner classes occur, so neither
presentation is a class the carrier cannot reach. -/
theorem both_presentations_are_inhabited (p : ZMod 2 × ZMod 2) : ∃ x : Rung, cls x = p :=
  cls_surjective p

/-- **F (re-exported) — and the reason: the carrier counts HALF-systoles.** A half-systole is not an
integer multiple of a systole, so a carrier counting whole systoles cannot reach the second
presentation at all — which is the failure mode of halving a whole-period count. -/
theorem the_second_presentation_needs_the_half_systole_lattice :
    ∀ n : ℤ, systole / 2 ≠ (n : ℝ) * systole :=
  the_second_presentation_needs_the_continuum

/-! ## §7 — false variants, refuted -/

/-- **F — the equilibrium is not the regularity.** Their parameters differ, so the two demands are
two and not one restated. -/
theorem refutes_one_condition : (1 : ℝ) ≠ phi := by
  have := one_lt_phi; linarith

/-- **F — the ambient partition is not vacuous.** The centre and a content differ in label while two
contents agree, so `genuine_partition_is_privileged` genuinely applies. -/
theorem refutes_trivial_ambient_partition :
    (isContent Point.ctr ≠ isContent (Point.pt V.a0)) ∧
    (isContent (Point.pt V.a0) = isContent (Point.pt V.a1)) := by decide

/-- **F — the equilibrium parameter still realizes the view partition**, so `t = 1` is not a resting
state. -/
theorem refutes_equilibrium_as_a_resting_state : MetricRealizesTheViewPartition 1 :=
  RET.Neuro.RegularityIsNoPrivilegedSelection.equilibrium_still_realizes_the_partition

/-- **F — and the golden parameter still realizes the ambient partition**, so neither end rests.
Together with the line above, this is why the passage is a passage. -/
theorem refutes_golden_as_a_resting_state : MetricRealizesTheAmbientPartition phi := by
  rw [realizes_ambient_iff_not_unity]
  intro hc
  have := one_lt_phi
  rw [hc] at this
  exact lt_irrefl 1 this

/-- **F — the presentation ratio is not `1`.** A parity carrying no factor would give ratio `1`;
this one gives `φ`. -/
theorem refutes_ratio_one : phi ≠ 1 := by
  have := one_lt_phi; linarith

/-! ## §8 — capstone -/

/-- **F (capstone) — two kinds of otherness, two forbidden partitions, two parameters, and a
passage.**

(i) A content stands in two kinds of outward relation — to the ambient and to a peer in another
view — and that split is a genuine partition, hence privileged.
(ii) The grading realizes it exactly when `t ≠ 1`, so the demand that the ambient not be readable
forces `t = 1`: the shipped `Equilibrium` is that demand.
(iii) The other partition — within-view against between-view — forces `t² = t + 1`, hence `φ`.
(iv) The two have **no common solution**, and at every parameter at least one forbidden distinction
is readable. So no configuration rests, and the traverse between the two ends is what the principle
leaves the level rather than a motion added to it.
(v) The separation between the two parameters is exactly one half-systole.
(vi) On the level's own carrier one radial half-turn multiplies the lift by `φ`, so the two
presentations carry `1` and `φ`; both are inhabited, and they are reachable because the carrier
counts half-systoles rather than whole ones. -/
theorem the_two_parameters_are_two_forbidden_partitions :
    (¬ Unprivileged (partitionFigure isContent)) ∧
    (∀ t : ℝ, MetricRealizesTheAmbientPartition t ↔ t ≠ 1) ∧
    (∀ t : ℝ, ¬ MetricRealizesTheAmbientPartition t ↔ Equilibrium t) ∧
    (∀ t : ℝ, MetricRealizesTheViewPartition t ↔ t ^ 2 ≠ t + 1) ∧
    (¬ ∃ t : ℝ, Equilibrium t ∧ AllEdgesEqual t) ∧
    (∀ t : ℝ, MetricRealizesTheAmbientPartition t ∨ MetricRealizesTheViewPartition t) ∧
    (Real.log (scaleAddress (1 / 2)) - Real.log (scaleAddress 0) = systole / 2) ∧
    Real.exp (systole / 2) = phi ∧
    (∀ x : Rung, Real.exp ((rungToCover (flexRung x)).re)
      = phi * Real.exp ((rungToCover x).re)) ∧
    (∀ k : ℤ, Real.exp ((rungToCover (0, k)).re) = 1) ∧
    (∀ k : ℤ, Real.exp ((rungToCover (1, k)).re) = phi) :=
  ⟨the_ambient_partition_is_privileged, realizes_ambient_iff_not_unity,
   equilibrium_is_the_ambient_partition, realizes_view_iff_not_golden,
   the_two_conditions_are_incompatible, every_parameter_realizes_a_forbidden_partition,
   the_separation_is_a_half_systole, half_systole_exponentiates_to_phi,
   the_presentation_ratio_is_phi, ground_lift_is_one, antipodal_lift_is_phi⟩

/-! ## Axiom footprint -/

#print axioms perm_two_transitive
#print axioms unprivileged_is_empty_or_complete
#print axioms only_trivial_partitions_are_unprivileged
#print axioms genuine_partition_is_privileged
#print axioms centre_to_content
#print axioms content_to_centre
#print axioms content_to_content
#print axioms ambient_grade
#print axioms peer_grade
#print axioms the_ambient_partition_is_privileged
#print axioms realizes_ambient_iff_not_unity
#print axioms no_privileged_ambient_forces_unity
#print axioms equilibrium_is_the_ambient_partition
#print axioms realizes_view_iff_not_golden
#print axioms no_privileged_view_forces_golden
#print axioms the_two_conditions_are_incompatible
#print axioms every_parameter_realizes_a_forbidden_partition
#print axioms the_passage_is_forced
#print axioms the_separation_is_a_half_systole
#print axioms half_systole_exponentiates_to_phi
#print axioms the_presentation_ratio_is_phi
#print axioms ground_lift_is_one
#print axioms antipodal_lift_is_phi
#print axioms the_two_presentations_carry_one_and_phi
#print axioms both_presentations_are_inhabited
#print axioms the_second_presentation_needs_the_half_systole_lattice
#print axioms refutes_one_condition
#print axioms refutes_trivial_ambient_partition
#print axioms refutes_equilibrium_as_a_resting_state
#print axioms refutes_golden_as_a_resting_state
#print axioms refutes_ratio_one
#print axioms the_two_parameters_are_two_forbidden_partitions

end RET.Neuro.TheTwoParametersAreTwoForbiddenPartitions
