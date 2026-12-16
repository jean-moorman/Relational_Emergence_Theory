/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.GenerationIsNonCollinearity — a triple of channels generates exactly when it is not
  collinear, and what it generates sits on one determined fourth channel

`SevenChannelsCarryTheFanoPlane` puts a projective incidence on the seven channels and shows it is
the octonion's. This module reads the associator through it, and the reading corrects a bound and
sharpens a claim.

**The criterion, complete.** `assoc_zero_iff` decides every one of the `7³` ordered triples: the
associator vanishes **exactly** when two of the three channels coincide or the three are
collinear. Nothing else vanishes and nothing else generates. So:

  * **B2 is necessary and not sufficient.** "Generation needs three distinct channels" counts all
    `35` triples; only `28` generate (`generating_count`), because the seven lines glue
    (`gluing_count`). `three_distinct_is_not_sufficient` exhibits the failure on the three
    coordinate channels — which is also the one line `ν` cannot see, and the sector
    `ArborCarriesOnlyTheAspect` independently proves cannot carry.
  * **Generation is channel-combinatorial, never headcount.** A repeated channel gives zero
    (`repeated_channel_never_generates`) — so a cluster of afferents on one channel contributes
    nothing generative at any multiplicity, exactly as `commutes_iff_parallel` makes co-axial
    contributions commute at `ν`. Convergence, not restatement: one is alternativity in `𝕆`, the
    other is parallelism in `2T`.
  * **Any three vertex channels generate** (`vertex_triples_all_generate`). The four vertex
    channels are the CA-0 skeleton's own — the three views with the ambient — and no three of them
    are collinear, so the ambient never has to be excluded and never has to be insisted on: it is
    one of the four and none of them.

**What is generated is not diffuse.** `generated_channel_is_the_fourth` — the associator of a
non-collinear triple is supported on a *single* channel, the one completing the triple to a
four-arc, with coefficient exactly `±2`, the minimal binary. Three channels do not generate
"content"; they generate content **there**. And `fourth_closes_the_four` shows the completion is
symmetric: each of the four is the fourth of the other three, so the four are one object with no
privileged member — which is what "purely relational" means for the ambient, made arithmetic.

`the_four_admit_no_line` closes it: the completed four contain no line at all, so **all four of
its triples generate**, into each other. A generative quadruple is a closed relational unit.

## Honest scope

F (0-sorry, this module): every statement above, decided over the shipped integral octonion.

IDENTIFIED (the reading, not proved here): that a contribution to a circuit is typed by its
channel, so that the criterion on channels is the criterion on contributions. The vanishing for
arbitrary *multiples* on one channel is the associator's trilinearity, which is not formalized
here; what is proved is the exact criterion on the seven channel directions themselves. No domain
term occurs in any theorem.
-/

import RET.Neuro.SevenChannelsCarryTheFanoPlane
import Mathlib

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace RET.Neuro.GenerationIsNonCollinearity

open RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator
  (OO e1 e2 eL)
open RET.Foundations.GroundedRoutes.Correspondences.CA0FanoIncidence (e3 e5 e6 e7)
open RET.Neuro.SevenChannelsCarryTheFanoPlane
  (Collinear tetraLines pairingLine vertexChannels pairingChannels)

/-! ## §0 — the seven channels as the seven imaginary directions

Index `0,1,2` are the pairing (coordinate) channels and `3,4,5,6` the vertex (body-diagonal)
channels, exactly as in `SevenChannelsCarryTheFanoPlane`; the octonion units are
`CA0FanoIncidence`'s, so `3 ↦ eL` is the doubling unit — the ambient's own direction. -/

/-- The octonion associator, named unambiguously: `Mathlib`'s categorical `associator` is in
scope through the root namespace and would shadow it. -/
abbrev assoc (x y z : OO) : OO :=
  RET.Foundations.GroundedRoutes.Correspondences.OctonionGeneratedAssociator.associator x y z

/-- The imaginary direction carried by a channel. -/
def chan : Fin 7 → OO
  | 0 => e1
  | 1 => e2
  | 2 => e3
  | 3 => eL
  | 4 => e5
  | 5 => e6
  | _ => e7

/-- **F — distinct channels are distinct directions.** -/
theorem chan_injective : ∀ i j : Fin 7, chan i = chan j → i = j := by decide

/-- A triple **generates** when its associator does not vanish — the irreducibly three-way
content, not assemblable from the pairwise products. -/
def Generates (i j k : Fin 7) : Prop := assoc (chan i) (chan j) (chan k) ≠ 0

instance (i j k : Fin 7) : Decidable (Generates i j k) := by unfold Generates; infer_instance

/-! ## §1 — the criterion, complete over every ordered triple -/

/-- **F — THE CRITERION.** The associator vanishes exactly when two channels coincide or the three
are collinear. Decided over all `343` ordered triples, so it is the whole story: there is no third
way to fail to generate and no exception to generating. -/
theorem assoc_zero_iff :
    ∀ i j k : Fin 7,
      assoc (chan i) (chan j) (chan k) = 0 ↔
        (i = j ∨ j = k ∨ i = k ∨ Collinear i j k) := by decide

/-- **F — generation is exactly non-collinearity among distinct channels.** -/
theorem generates_iff_not_collinear :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k →
      (Generates i j k ↔ ¬ Collinear i j k) := by decide

/-- **F — a repeated channel never generates**, whatever the other two are. Generation is a
property of the *set* of channels, so no multiplicity of contributions on one channel can produce
it. -/
theorem repeated_channel_never_generates :
    ∀ i k : Fin 7, ¬ Generates i i k ∧ ¬ Generates i k i ∧ ¬ Generates k i i := by decide

/-- **F — collinear channels never generate.** -/
theorem collinear_never_generates :
    ∀ i j k : Fin 7, Collinear i j k → ¬ Generates i j k := by decide

/-! ## §2 — the counts, and the correction to B2 -/

/-- The unordered triples of distinct channels. -/
def channelTriples : Finset (Finset (Fin 7)) := Finset.univ.filter (fun s => s.card = 3)

/-- **F — thirty-five triples.** -/
theorem triple_count : channelTriples.card = 35 := by decide

/-- **F — seven of them glue.** -/
theorem gluing_count : (channelTriples.filter (fun s => s ∈ tetraLines)).card = 7 := by decide

/-- **F — twenty-eight generate.** -/
theorem generating_count :
    (channelTriples.filter (fun s => s ∉ tetraLines)).card = 28 := by decide

/-- **F — B2 CORRECTED: three distinct channels are necessary and not sufficient.** The three
coordinate channels are pairwise distinct and do not generate. A criterion reading "≥ 3 distinct
axes" admits all thirty-five triples where only twenty-eight generate. -/
theorem three_distinct_is_not_sufficient :
    ∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k :=
  ⟨0, 1, 2, by decide, by decide, by decide, by decide⟩

/-- **F — and the failure is exactly on the pairing line.** Among distinct triples, the coordinate
channels are the only all-pairing one, and it is a line. -/
theorem the_coordinate_triple_is_the_line :
    ({0, 1, 2} : Finset (Fin 7)) = pairingLine ∧ Collinear 0 1 2 := by decide

/-! ## §3 — the vertex channels: the CA-0 skeleton generates -/

/-- **F — any three of the four vertex channels generate.** No three are collinear, so the four
views-with-ambient of the CA-0 skeleton produce irreducibly three-way content in every
combination — and the ambient is not singled out to make it happen. -/
theorem vertex_triples_all_generate :
    ∀ i ∈ vertexChannels, ∀ j ∈ vertexChannels, ∀ k ∈ vertexChannels,
      i ≠ j → j ≠ k → i ≠ k → Generates i j k := by decide

/-- **F — and the vertex family carries no line at all.** -/
theorem vertex_family_is_an_arc :
    ∀ L ∈ tetraLines, ∃ c ∈ L, c ∈ pairingChannels := by decide

/-! ## §4 — what is generated: the fourth channel -/

/-- Doubling — the minimal binary, applied to a direction. -/
def double (x : OO) : OO := x + x

/-- The **completion** of a triple: the unique channel making the four a four-arc. Written as the
`XOR` of the three channel indices in the octonion's own numbering `eₙ ↦ n − 1`, which is the
Fano plane's point arithmetic. -/
def fourth (i j k : Fin 7) : Fin 7 :=
  ⟨((((i.val + 1) ^^^ (j.val + 1)) ^^^ (k.val + 1)) + 6) % 7, Nat.mod_lt _ (by norm_num)⟩

/-- **F — THE GENERATED CHANNEL.** The associator of a non-collinear triple is supported on
exactly one channel — the completion — with coefficient exactly `±2`. Generation is not diffuse:
three channels generate content **there**, and the factor is the minimal binary. -/
theorem generated_channel_is_the_fourth :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (assoc (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       assoc (chan i) (chan j) (chan k) = - double (chan (fourth i j k))) := by decide

/-- **F — the completion is off the triple.** What is generated is genuinely elsewhere: no
generative triple generates onto one of its own channels. -/
theorem fourth_is_new :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i j k ≠ i ∧ fourth i j k ≠ j ∧ fourth i j k ≠ k := by decide

/-- **F — the four close on each other.** Replacing any member of the completed quadruple by the
other three's completion returns the member: each of the four is the closure of the other three,
so the four are one object and no member is privileged. -/
theorem fourth_closes_the_four :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth j k (fourth i j k) = i := by decide

/-- **F — and symmetrically in the other two slots.** -/
theorem fourth_closes_the_four' :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i k (fourth i j k) = j := by decide

/-- **F — third slot.** -/
theorem fourth_closes_the_four'' :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth i j (fourth i j k) = k := by decide

/-- **F — the completed four contain no line.** So every one of its four triples generates, into
the remaining member: a generative quadruple is a closed relational unit, not a chain that has to
be extended. -/
theorem the_four_admit_no_line :
    ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      ∀ L ∈ tetraLines, ¬ L ⊆ ({i, j, k, fourth i j k} : Finset (Fin 7)) := by decide

/-- **F — the four-arcs are the vertex family's own shape.** The vertex channels are one such
quadruple: any three of them complete to the fourth. -/
theorem vertex_family_is_such_a_quadruple :
    fourth 3 4 5 = 6 ∧ fourth 3 4 6 = 5 ∧ fourth 3 5 6 = 4 ∧ fourth 4 5 6 = 3 := by decide

/-! ## §5 — capstone -/

/-- **F (capstone) — generation is non-collinearity, and it lands on the fourth channel.**

(i) The associator vanishes exactly on repeated or collinear channels — complete over all `343`
ordered triples.
(ii) So of the `35` distinct triples, `7` glue and `28` generate: "three distinct channels" is
necessary and not sufficient, and the failure is exactly the coordinate/commutator line.
(iii) A repeated channel never generates, so generation is combinatorial in the channels and
never a matter of how many contributions arrive.
(iv) Any three of the four vertex channels generate; the vertex family carries no line.
(v) What is generated sits on one determined channel, the four-arc completion, with coefficient
`±2`; the completion is off the triple, and it is symmetric — each of the four is the closure of
the other three.
(vi) The completed four contain no line, so all four of its triples generate. -/
theorem generation_is_non_collinearity :
    (∀ i j k : Fin 7,
      assoc (chan i) (chan j) (chan k) = 0 ↔
        (i = j ∨ j = k ∨ i = k ∨ Collinear i j k)) ∧
    channelTriples.card = 35 ∧
    (channelTriples.filter (fun s => s ∈ tetraLines)).card = 7 ∧
    (channelTriples.filter (fun s => s ∉ tetraLines)).card = 28 ∧
    (∃ i j k : Fin 7, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ ¬ Generates i j k) ∧
    (∀ i k : Fin 7, ¬ Generates i i k) ∧
    (∀ i ∈ vertexChannels, ∀ j ∈ vertexChannels, ∀ k ∈ vertexChannels,
      i ≠ j → j ≠ k → i ≠ k → Generates i j k) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      (assoc (chan i) (chan j) (chan k) = double (chan (fourth i j k)) ∨
       assoc (chan i) (chan j) (chan k) = - double (chan (fourth i j k)))) ∧
    (∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → ¬ Collinear i j k →
      fourth j k (fourth i j k) = i) :=
  ⟨assoc_zero_iff, triple_count, gluing_count, generating_count,
   three_distinct_is_not_sufficient,
   fun i k => (repeated_channel_never_generates i k).1,
   vertex_triples_all_generate, generated_channel_is_the_fourth,
   fourth_closes_the_four⟩

/-! ## Axiom footprint -/

#print axioms chan_injective
#print axioms assoc_zero_iff
#print axioms generates_iff_not_collinear
#print axioms repeated_channel_never_generates
#print axioms collinear_never_generates
#print axioms triple_count
#print axioms gluing_count
#print axioms generating_count
#print axioms three_distinct_is_not_sufficient
#print axioms the_coordinate_triple_is_the_line
#print axioms vertex_triples_all_generate
#print axioms vertex_family_is_an_arc
#print axioms generated_channel_is_the_fourth
#print axioms fourth_is_new
#print axioms fourth_closes_the_four
#print axioms fourth_closes_the_four'
#print axioms fourth_closes_the_four''
#print axioms the_four_admit_no_line
#print axioms vertex_family_is_such_a_quadruple
#print axioms generation_is_non_collinearity

end RET.Neuro.GenerationIsNonCollinearity
