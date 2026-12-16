/-
Copyright (c) 2026 RET program. GPL-3.0.

# OnlyTheCascadeGenerates — the generative coupling's uniqueness, as a theorem quantified over the
  seven: a coupling generates exactly when its forward output leaves the passage, and exactly one
  does

## The two halves

* **Generation is the return.** `GenerationIsReinforcing.generation_iff_reinforcing` —
  `Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix`: a generative pointing into the realized fixed
  locus exists **iff** the relation returns, and `nonReinforcing_no_generation` gives the
  contrapositive (`generation_is_reinforcing`, `no_return_no_generation`).
* **Exactly one coupling's output leaves the passage.** `CanonicalCouplingOrder` forces the order and
  its within-relation, whose `≠ ambient` clause is the one the CA-0 skeleton uses. Under it the bedrock
  receives nothing within and the terminal cascade sends nothing within — its only outbound leg is the
  return into the ambient, which lands outside the passage (`the_return_leaves_the_passage`).

## The predicate

`Generative c := ActsOnArrivals c ∧ DepositsOutside c ∧ LimitOnly c` is built from the passage graph and
the shipped `scopeOfProfile`. It names no coupling, rank or position. Then:

* `generative_iff_integration` — it holds exactly at the integration cascade, also in the
  `∀ c ≠ integration` form (`only_the_cascade_generates`) and the `∃!` form (`exactly_one_generative`);
* `deposit_alone_is_decisive` — the deposit clause alone picks out the cascade;
  `limitOnly_follows` — the scope clause is a consequence of the two graph clauses;
  `arrivals_excludes_only_the_bedrock` — the arrivals clause separates only the bedrock, which fails
  for its own reason (`the_bedrock_does_not_generate`);
* `the_poles_fail_different_clauses` — the bedrock lacks arrivals, each interior coupling sends its
  output on within the passage.

`DepositsOutside` is `¬ SendsWithin (site c)`, and `SendsWithin` is defined from `Step`, hence from
`rank`: this predicate locates the generator on the forced order and does not ground that order.

## The collapse and the section, and the generator on the cover

The section conserves everything (`the_section_conserves`) and the collapse annihilates the radial
(`the_collapse_annihilates`: `radialDisp (gccCollapse s) = 0 * radialDisp s`). On the cover realization
`TheReturnIsRealizedOnTheCover.coverQ b` the generator's output is the collapse of the section's output
(`TheReturnIsRealizedOnTheCover.the_radial_presentation_on_the_cover`). Assembled as
`the_composite_spans_the_contrast`.

0-sorry, no `native_decide`.
-/

import RET.Convergence.CanonicalCouplingOrder
import RET.Convergence.GenerationIsReinforcing
import RET.Convergence.GPNStrongFullCouplingLaws
import RET.Convergence.TheIdentificationIsTheCollapse
import RET.Convergence.TheReturnIsRealizedOnTheCover
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.OnlyTheCascadeGenerates

open RET.Convergence.CanonicalCouplingOrder
  (Coupling Position site rank ReceivesWithin SendsWithin scopeAtPosition
   irc_receives_nothing_within integration_sends_nothing_within no_isolated_position
   ambient_is_not_a_coupling ReturnLeg return_lands_outside_the_passage)
open RET.Neuro.ScopeIsIndexedByTheVertex (Scope)
open RET.Convergence.GenerationIsReinforcing
  (Reinforcing GenerativePointing generation_iff_reinforcing nonReinforcing_no_generation)
open RET.Convergence.GPNStrongFullCouplingLaws (GenF gccF granularF integrationF)
open RET.Convergence.TheReturnIsRealizedOnTheCover (coverQ the_radial_presentation_on_the_cover)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful radialDisp)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)

/-! ## §1 — the three clauses, none of which names a coupling -/

/-- A coupling **acts on arrivals** when some other coupling of the passage steps into it. The
`≠ ambient` clause is the within-relation's own, so the ambient's step into the bedrock does not
count. -/
def ActsOnArrivals (c : Coupling) : Prop := ReceivesWithin (site c)

/-- A coupling **deposits outside** when no coupling of the passage receives its forward step — so
whatever it produces leaves the passage, and its only outbound leg is the return into the ambient.
This is the positional form of *pointing into the realized locus*. -/
def DepositsOutside (c : Coupling) : Prop := ¬ SendsWithin (site c)

/-- A coupling's content is **limit-only** when the shipped `scopeOfProfile`, applied to its two
position bits, returns the spectral pole's scope: determined by the whole family of readings and by
no bounded stage. -/
def LimitOnly (c : Coupling) : Prop := scopeAtPosition (site c) = Scope.limitOnly

/-- **Generative**: the coupling acts on what arrives, deposits what it produces outside the
passage, and its content is limit-only. No coupling, rank or position is named. -/
def Generative (c : Coupling) : Prop :=
  ActsOnArrivals c ∧ DepositsOutside c ∧ LimitOnly c

instance (c : Coupling) : Decidable (ActsOnArrivals c) := by
  unfold ActsOnArrivals; infer_instance
instance (c : Coupling) : Decidable (DepositsOutside c) := by
  unfold DepositsOutside; infer_instance
instance (c : Coupling) : Decidable (LimitOnly c) := by
  unfold LimitOnly; infer_instance
instance (c : Coupling) : Decidable (Generative c) := by
  unfold Generative; infer_instance

/-! ## §2 — the uniqueness -/

/-- **F — the cascade is generative.** -/
theorem the_cascade_generates : Generative Coupling.integration := by decide

/-- **F — THE UNIQUENESS, as an equivalence over the seven.** A coupling satisfies the predicate
exactly when it is the terminal cascade. Decided over the whole type from the passage graph and the
shipped scope function; the predicate mentions no coupling. -/
theorem generative_iff_integration (c : Coupling) :
    Generative c ↔ c = Coupling.integration := by
  revert c; decide

/-- **F — the uniqueness, in the `∀ c ≠` form.** No coupling other than the integration
cascade is generative. -/
theorem only_the_cascade_generates (c : Coupling) (h : c ≠ Coupling.integration) :
    ¬ Generative c :=
  fun hg => h ((generative_iff_integration c).mp hg)

/-- **F — and it is a genuine `∃!`.** Exactly one coupling of the seven is generative. -/
theorem exactly_one_generative : ∃! c : Coupling, Generative c := by
  refine ⟨Coupling.integration, the_cascade_generates, ?_⟩
  intro y hy
  exact (generative_iff_integration y).mp hy

/-! ## §3 — which clause carries it, and what the others are -/

/-- **F — THE DEPOSIT CLAUSE ALONE IS DECISIVE.** Leaving the passage already picks out the
cascade; the conjunction is not an intersection of three independent conditions and should not be
read as one. -/
theorem deposit_alone_is_decisive (c : Coupling) :
    DepositsOutside c ↔ c = Coupling.integration := by
  revert c; decide

/-- **F — the scope clause is a CONSEQUENCE of the two graph clauses**, not a third condition. The
shipped `scopeOfProfile` reads the two position bits, so a coupling that receives within and sends
nothing within already has the spectral pole's scope. -/
theorem limitOnly_follows (c : Coupling)
    (h1 : ActsOnArrivals c) (h2 : DepositsOutside c) : LimitOnly c := by
  revert c; decide

/-- **F — and the arrivals clause separates only the bedrock**, which the deposit clause has
already excluded. So of the three, one does the work and two describe what the sink is. -/
theorem arrivals_excludes_only_the_bedrock (c : Coupling) :
    ¬ ActsOnArrivals c ↔ c = Coupling.irc := by
  revert c; decide

/-- **F — the two poles fail different clauses.** The bedrock has nothing arriving to act on; each
of the five interior couplings sends its output on within the passage. So the exclusions are not one
fact applied seven times. -/
theorem the_poles_fail_different_clauses :
    (¬ ActsOnArrivals Coupling.irc) ∧
    (¬ DepositsOutside Coupling.gcc) ∧
    (¬ DepositsOutside Coupling.granular) ∧
    (¬ DepositsOutside Coupling.phase) ∧
    (¬ DepositsOutside Coupling.internal) ∧
    (¬ DepositsOutside Coupling.crossView) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **F — the bedrock is not generative, and it fails for its own reason.** It is the pure source:
what it lacks is arrivals, not a deposit. Stated separately because the bedrock is the one coupling
whose exclusion is *not* the deposit clause's doing. -/
theorem the_bedrock_does_not_generate :
    ¬ Generative Coupling.irc ∧ ¬ ActsOnArrivals Coupling.irc := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ## §4 — generation is the return -/

/-- **F (re-exported) — GENERATION EXISTS IFF THE RELATION RETURNS.** A generative pointing into the
realized fixed locus exists exactly when that locus is nonempty — the reinforcing mode, the arrow
coming back. This is the half of the uniqueness that says *what* generation is. -/
theorem generation_is_reinforcing (Fix : Type) :
    Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix :=
  generation_iff_reinforcing Fix

/-- **F (re-exported) — and nothing generates where nothing returns.** -/
theorem no_return_no_generation (Fix : Type) (h : IsEmpty Fix) :
    IsEmpty (GenerativePointing Fix) :=
  nonReinforcing_no_generation Fix h

/-- **F (re-exported) — the return lands outside the passage**, at the ambient, which is not a
coupling. So the unique coupling that deposits outside deposits *there*, and the positional clause
and the reinforcing characterisation are about the same leg. -/
theorem the_return_leaves_the_passage :
    ReturnLeg Position.integration Position.ambient ∧
    ∀ c : Coupling, site c ≠ Position.ambient :=
  return_lands_outside_the_passage

/-- **F (assembled) — the two halves, joined.** Exactly one coupling deposits outside the passage,
and generation exists exactly when the return does. -/
theorem generation_is_the_return :
    (∀ c : Coupling, Generative c ↔ c = Coupling.integration) ∧
    (∀ Fix : Type, Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix) ∧
    (∀ Fix : Type, IsEmpty Fix → IsEmpty (GenerativePointing Fix)) :=
  ⟨generative_iff_integration, generation_iff_reinforcing, nonReinforcing_no_generation⟩

/-! ## §5 — the conservation contrast -/

/-- **F (re-exported) — the section conserves.** It transmits its argument unchanged, so it carries
no quotient law and loses no distinction. -/
theorem the_section_conserves (s : ℂ) : transmit s = s := transmit_faithful s

/-- **F (re-exported) — while the collapse annihilates the radial displacement.** Its multiplier is
`0`: it does not scale the radial, it destroys it. This is the non-conservation the composite runs
the section into. -/
theorem the_collapse_annihilates (s : ℂ) : radialDisp (gccCollapse s) = 0 * radialDisp s :=
  RET.Convergence.TheIdentificationIsTheCollapse.gccCollapse_multiplier s

/-- **F (assembled) — the contrast the composite spans.** The section conserves everything and the
collapse annihilates the radial; on the cover realization the generator's output is the collapse of
the section's output. -/
theorem the_composite_spans_the_contrast :
    (∀ s : ℂ, transmit s = s) ∧
    (∀ s : ℂ, radialDisp (gccCollapse s) = 0 * radialDisp s) ∧
    (∀ {α : Type} (b : ℂ) (q : GenF α), coverQ b (integrationF q) = coverQ b (gccF (granularF q))) :=
  ⟨the_section_conserves, the_collapse_annihilates, fun b q => the_radial_presentation_on_the_cover b q⟩

/-! ## §6 — capstone -/

/-- **F (capstone) — only the cascade generates.**

(i) `Generative` is built from the passage graph and the shipped scope function and names no
coupling: it asks whether content arrives, whether anything in the passage receives what leaves,
and what `scopeOfProfile` returns at the two position bits.
(ii) Exactly one coupling of the seven satisfies it, and it is the integration cascade — in the
`↔`, the `∀ c ≠ …` and the `∃!` forms.
(iii) The deposit clause alone is decisive; the scope clause is a consequence of the two graph
clauses and the arrivals clause separates only the bedrock.
(iv) The bedrock fails for its own reason — it is the pure source, lacking arrivals, not a deposit.
(v) Generation exists iff the relation returns (`generation_iff_reinforcing`), and the return lands
outside the passage at the ambient — so the positional clause and the reinforcing characterisation
are about one leg.
(vi) On the cover realization the generator's output is the collapse of the section's output. -/
theorem only_the_cascade_generates_capstone :
    Generative Coupling.integration ∧
    (∀ c : Coupling, Generative c ↔ c = Coupling.integration) ∧
    (∀ c : Coupling, c ≠ Coupling.integration → ¬ Generative c) ∧
    (∃! c : Coupling, Generative c) ∧
    (∀ c : Coupling, DepositsOutside c ↔ c = Coupling.integration) ∧
    (∀ c : Coupling, ActsOnArrivals c → DepositsOutside c → LimitOnly c) ∧
    (¬ ActsOnArrivals Coupling.irc) ∧
    (∀ Fix : Type, Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix) ∧
    (∀ c : Coupling, site c ≠ Position.ambient) ∧
    (∀ {α : Type} (b : ℂ) (q : GenF α), coverQ b (integrationF q) = coverQ b (gccF (granularF q))) :=
  ⟨the_cascade_generates, generative_iff_integration, only_the_cascade_generates,
   exactly_one_generative, deposit_alone_is_decisive, limitOnly_follows,
   irc_receives_nothing_within, generation_iff_reinforcing,
   ambient_is_not_a_coupling, fun b q => the_radial_presentation_on_the_cover b q⟩

/-! ## Axiom footprint -/

#print axioms the_cascade_generates
#print axioms generative_iff_integration
#print axioms only_the_cascade_generates
#print axioms exactly_one_generative
#print axioms deposit_alone_is_decisive
#print axioms limitOnly_follows
#print axioms arrivals_excludes_only_the_bedrock
#print axioms the_poles_fail_different_clauses
#print axioms the_bedrock_does_not_generate
#print axioms generation_is_reinforcing
#print axioms no_return_no_generation
#print axioms the_return_leaves_the_passage
#print axioms generation_is_the_return
#print axioms the_section_conserves
#print axioms the_collapse_annihilates
#print axioms the_composite_spans_the_contrast
#print axioms only_the_cascade_generates_capstone

end RET.Convergence.OnlyTheCascadeGenerates
