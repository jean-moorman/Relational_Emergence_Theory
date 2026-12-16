/-
Copyright (c) 2026 RET program. GPL-3.0.

# GPNStrongSevenCouplingGeneration — the intrinsic generation, one constructor per CA-0 coupling

`GPNStrongIntrinsicGeneration` made the generation intrinsic with a generic self-relation step. This
module refines it so the inductive carries **one constructor per named coupling**, every one of them
unary. It fixes the generative *shape* — which couplings there are and the arity of each. The order in
which they compose is forced at `CanonicalCouplingOrder` (`unique_linearization`), cited by name because
importing it would cycle; `canonicalCascade` is built in that order.

## The constructors

  * `irc`         — **IRC**: the intrinsic recursive coupling of the ambient to itself (nullary);
  * `raw`         — the raw ambient content seed;
  * `gcc`         — **GCC**: the global collapsed coupling, prior = posterior;
  * `internal`    — **internal**: the self-relation `x(x)=x` within a trinary view;
  * `crossView`   — **cross-view**: a coupling between two registers, each of whose legs is unary
    (`CrossViewLegsAreASectionRetraction`, `TrinaryRegistersAndTheCrossViewLegs`: the legs are a
    section/retraction pair, and their non-degeneracy is their asymmetry);
  * `phase`       — **phase**: the discrete↔spectral reconciliation;
  * `granular`    — **granular**: each trinary view coupled to the ambient;
  * `integration` — **integration**: the cascade from the ambient through granular to the views.

`stage` maps each constructor to its `TowerLevel` label, which carries no order.

## Everything from Nothing, brute-free, literal identity

Even when `α` is empty the cascade is nonempty (`everythingFromNothing`, via the intrinsic `irc`
bedrock) and reaches the full integration coupling (`canonicalCascade`, `cascade_nontrivial`). A
distinction is brute iff it distinguishes raw-ambient elements; `α` empty makes that vacuous
(`gen_brute_free`), so the literal identity holds (`sevenCouplingSelfRelation`).

The laws of each coupling live in `GPNStrongFullCouplingLaws` and the couplings' dedicated modules.

0-sorry / 0-new-axiom; no `native_decide`.
-/

import RET.Convergence.GPNStrongLiteralIdentity
import RET.Convergence.SevenCouplingTowerLevels
import Mathlib.Logic.Equiv.Basic

set_option linter.unusedVariables false

namespace RET.Convergence.GPNStrongSevenCouplingGeneration

open RET.Philosophy.Q1ImpossibilityOfAbsenceTyped
  (DistinguishingStructure no_DistinguishingStructure_of_empty)
open RET.Convergence.GPNStrongLiteralIdentity (BruteDistinction NothingsSelfRelation)
open RET.Convergence.SevenCouplingTower (TowerLevel)

universe u

/-! ## §1 — the seven couplings as constructors -/

/-- The intrinsic self-relation cascade: one constructor per CA-0 coupling. The declaration order
carries nothing; the order in which the couplings are *applied* is `CanonicalCouplingOrder.rank`, and
`canonicalCascade` builds it. -/
inductive Gen (α : Type u) where
  | irc         : Gen α                       -- IRC — intrinsic bedrock self-relation
  | raw         : α → Gen α                   -- raw ambient seed
  | gcc         : Gen α → Gen α               -- GCC — prior=posterior weld
  | internal    : Gen α → Gen α               -- internal — x(x)=x within a view
  | crossView   : Gen α → Gen α               -- cross-view — correspondence between two registers
  | phase       : Gen α → Gen α               -- phase — discrete↔spectral reconcile
  | granular    : Gen α → Gen α               -- granular — view↔ambient
  | integration : Gen α → Gen α               -- integration — the cascade

/-- Each constructor's CA-0 coupling level (`SevenCouplingTower.TowerLevel`). -/
def stage {α : Type u} : Gen α → TowerLevel
  | .irc          => .irc
  | .raw _        => .irc
  | .gcc _        => .source
  | .internal _   => .structural
  | .crossView _  => .crossView
  | .phase _      => .phase
  | .granular _   => .granular
  | .integration _ => .integration

/-! ## §2 — the cascade, built in the FORCED order -/

/-- The canonical cascade: the couplings applied in the order `CanonicalCouplingOrder.rank` forces —
IRC → GCC → granular → phase → internal → cross-view → integration. -/
def canonicalCascade {α : Type u} : Gen α :=
  Gen.integration (Gen.crossView
    (Gen.internal (Gen.phase (Gen.granular (Gen.gcc Gen.irc)))))

/-- **F — the canonical cascade tops out at the integration coupling.** -/
theorem stage_canonicalCascade {α : Type u} :
    stage (canonicalCascade : Gen α) = TowerLevel.integration := rfl

/-- **F — the full cascade is a genuine deep element.** `canonicalCascade ≠ irc`: applying the seven
couplings in sequence generates content strictly past the bedrock (their stages differ). -/
theorem cascade_nontrivial {α : Type u} : (canonicalCascade : Gen α) ≠ Gen.irc := by
  intro h
  have hs : stage (canonicalCascade : Gen α) = stage (Gen.irc : Gen α) := congrArg stage h
  rw [stage_canonicalCascade, show stage (Gen.irc : Gen α) = TowerLevel.irc from rfl] at hs
  exact absurd hs (by decide)

/-! ## §3 — Everything from Nothing -/

/-- **F — Everything emerges from Nothing.** `Gen α` is nonempty even when `α` is empty: the intrinsic
`irc` bedrock (the ambient's self-coupling) is generated by the self-relation alone. -/
theorem everythingFromNothing {α : Type u} : Nonempty (Gen α) := ⟨Gen.irc⟩

/-! ## §4 — brute-free via α's emptiness, and the literal identity -/

/-- A distinction on `Gen α` is **derived** iff it does not distinguish raw-ambient elements — it
discriminates only via the generated coupling structure. A *brute* one distinguishes `raw a`, `raw b`. -/
def GenDerived {α : Type u} (P : Gen α → Prop) : Prop :=
  ∀ a b : α, P (Gen.raw a) ↔ P (Gen.raw b)

/-- **F — brute-free via α's emptiness (axiom-free).** When `α` is empty, no raw-ambient elements exist,
so `GenDerived` is vacuous and `Gen α` carries no underived distinction: the entire seven-coupling cascade
is derived, the only underived layer the (empty) raw ambient. -/
theorem gen_brute_free {α : Type u} (hα : α → False) :
    IsEmpty (BruteDistinction (Gen α) (@GenDerived α)) :=
  ⟨fun b => b.2 (fun a _ => (hα a).elim)⟩

/-- A derived distinction: "is the IRC bedrock." Witnesses that the cascade differentiates by derived
structure. -/
def ircDistinction (α : Type u) : DistinguishingStructure (Gen α) where
  predicate := fun z => z = Gen.irc
  yes_witness := ⟨Gen.irc, rfl⟩
  no_witness := ⟨Gen.gcc Gen.irc, by intro h; cases h⟩

/-- **F — the coupling structure is derived.** The IRC-vs-rest distinction does not distinguish
raw-ambient elements, so it is derived: the seven couplings are genuine derived structure. -/
theorem irc_is_derived (α : Type u) : GenDerived (ircDistinction α).predicate := by
  intro a b
  constructor <;> intro h <;> cases h

/-- **F — the literal identity over the seven-coupling cascade.** A genuine
`NothingsSelfRelation α (Gen α)`: the identity Equiv is the canonical `equivOfIsEmpty` between the
(proved-empty) brute distinctions and the (empty) `DistinguishingStructure α` — DERIVED, not posited. The
generated content is constructed by the seven named couplings, in sequence. -/
def sevenCouplingSelfRelation {α : Type u} (hα : α → False) : NothingsSelfRelation α (Gen α) where
  Derived := GenDerived
  identity :=
    haveI : IsEmpty (BruteDistinction (Gen α) (@GenDerived α)) := gen_brute_free hα
    haveI : IsEmpty (DistinguishingStructure α) :=
      ⟨fun d => no_DistinguishingStructure_of_empty hα ⟨d⟩⟩
    Equiv.equivOfIsEmpty _ _

#print axioms cascade_nontrivial
#print axioms everythingFromNothing
#print axioms gen_brute_free
#print axioms sevenCouplingSelfRelation

end RET.Convergence.GPNStrongSevenCouplingGeneration
