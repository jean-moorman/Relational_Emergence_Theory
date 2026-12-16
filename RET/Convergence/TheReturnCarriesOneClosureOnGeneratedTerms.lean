/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheReturnCarriesOneClosureOnGeneratedTerms — on the lifted realization `liftQ b`, an integration
  output and the collapse of the carry's output on the same argument have one real part, `½`, and differ
  by exactly one closure's winding `windGen`; so they are distinct on the cover, one point on the closed
  register, and read alike by `spiralRead`; every generated term has real part `½` and sits at the
  bedrock's point of the closed register

## §1 — the lifted realization

The closure of the two legs less its rung is `windGen` (`the_closures_winding`).

**The return, located by the forced order.** `returnStep c` is defined as `1` when the position of
`c` has no `CanonicalCouplingOrder.Step` into another coupling's position and `0` otherwise; it is
`1` exactly at `integration` (`returnStep_eq_one_iff`, from
`OnlyTheCascadeGenerates.deposit_alone_is_decisive`). `returnsOf g` is defined as the sum of the
return steps of `g`'s constructors' couplings, and it is `returnCount g`
(`returnsOf_eq_returnCount`). `passageFrom x` is defined as the six couplings after the bedrock's
applied to `x` in the forced order, and `passages n` as `n` of them from the bedrock; one is the
canonical cascade (`passages_one`), and `n` of them have taken `n` returns (`returnsOf_passages`).

**The position of `n` passages.** `passagePosition b n` is defined as the cover realization of `n`
passages plus the cover position after `closingLength · n` legs of the traversal,
`depth (closingLength · n) · pitch · i`. The carried part of that depth is the number of returns the
traversal has taken over those legs (`ThePassageCountIsTheReturnCount.returnsTaken`, counted by the
legs' alternation), and it is `n` (`the_carried_count_of_n_passages`). `n` passages sit at `b.im`
plus those returns in pitches (`passagePosition_im`), and one more passage advances the position by
one pitch (`one_more_passage_advances_one_pitch`). In `passagePosition` and these three theorems the
count of returns is the traversal's; it is not read off any constructor or coupling name.

**The carry realization.** `carryOn b g` is defined as `coverOn b g`, which sits at `b.im` on the
isometric axis (`coverOn_im`), plus `depth (closingLength · returnsOf g) · pitch · i`. It is defined
through `returnsOf`, whose constructor-to-coupling match is by name, and so are `liftOn` and `liftQ`
and every statement about them below. Its
`integration` term is `reconcile zUnifier` of its argument's plus `depth closingLength · pitch · i`
(`carryOn_integration`); its `gcc`, `granular`, `internal`, `crossView` and `phase` terms are its
argument's under `gccCollapse`, `transmit` and `reconcile zUnifier`, with nothing added
(`carryOn_gcc`, `carryOn_sections`, `carryOn_phase`). `n` passages from the bedrock sit at
`b.im + depth (2n) · pitch` (`carryOn_passages_im`). `depth 2 · pitch · i` is `deckHom 1`
(`TheLiftIsTheDepth.deckHom_one_is_one_passages_cover_position`) and `windGen`
(`one_passages_cover_position_eq_windGen`); `deckHom 1 = windGen` (`deckHom_one_eq_windGen`).

**The lifted realization** `liftOn b` is defined as `carryOn b` (`carryOn_eq_liftOn`). On `n`
passages it is their position (`liftOn_passages`); among the statements about `passagePosition`,
that agreement is the only one that goes through `returnsOf`. On terms that are not
passages in the forced order, `liftOn` is the free cascade's extension of `passagePosition`. It is
`coverOn b` plus `returnCount` windings (`liftOn_eq`), that is `coverOn b` plus `deckHom` of the
return count (`liftOn_eq_coverOn_add_deckHom`), so it respects every clause of the coupling relation
(`liftOn_respects`) and descends to `liftQ b` on `GenF`. `gccCollapse` keeps a winding
(`gccCollapse_add_windGen`).

**A second route: the depth.** `passageWinding` is defined as `depth closingLength` times `windGen`.
The closing length is computed, not supplied:
`TheFourPiIsTheEnergyOfTheTwoLegClosure.closingLength` is the least positive number of legs after
which every leg returns to itself, found by `Nat.find` over `legSwap` and equal to `2`
(`closingLength_eq_two`); the depth after it is `1` (`depth_closingLength`), so
`passageWinding = windGen` (`the_passage_winds_exactly_once`) and `passageWinding = deckHom 1`
(`passageWinding_eq_deckHom_one`): the depth route and the deck route give one value. Its image on
the phase circle is the phase after the closing traversal, which is `0`
(`the_passage_winding_closes_on_the_circle`). After the closing traversal the within-rung residue of
the depth is `0` and its carried part is `1`, while the cover advances by one `windGen`
(`the_two_views_of_one_passage`).

## §2 — the radial presentation, and the cover

For every `q`, `liftQ b (integrationF q)` and `liftQ b (gccF (granularF q))` have one real part, `½`
(`radially_the_return_is_the_collapse_after_the_carry`), and the first is the second plus `windGen`
(`on_the_cover_the_return_carries_one_winding`). `windGen ≠ 0`
(`ArenaIsTheTwoRegisterLattice.windGen_ne_zero`), so the two are distinct
(`the_two_collapses_separate_on_the_cover`).

## §3 — the closed register and `spiralRead`

Every value of `liftQ b` has its imaginary part at `b.im` in `IsometricRegister = AddCircle pitch`
(`every_term_sits_at_the_bedrocks_point_of_the_closed_register`): GCC outputs as well as integration
outputs, so the closed register does not separate the two collapses; the cover does. On the closed
register the integration output and the collapse of the carry's output are one point
(`on_the_closed_register_the_return_is_the_collapse_after_the_carry`), and `spiralRead` reads them alike
(`at_the_sink_the_return_reads_as_the_collapse_after_the_carry`). A step added to a content is read
alike by `spiralRead` exactly when it is a whole multiple of `windGen`
(`a_step_reads_alike_at_the_sink_iff_whole_windings`).

## §4 — generated terms

Every generated term (`GeneratedTermsAreRealizedOnTheWeld.GeneratedTerm`) has, under `liftQ b`, real
part `½` and its imaginary part at `b.im` in `IsometricRegister`
(`every_generated_term_is_fully_closed`).

0-sorry, standard trio, no `native_decide`.
-/

import RET.Convergence.TheReturnIsRealizedOnTheCover
import RET.Convergence.GeneratedTermsAreRealizedOnTheWeld
import RET.Convergence.TheSinksDistinctionsAreTheGenerators
import RET.Convergence.TheArenaIsTheReturnDoubling
import RET.Convergence.TheReturnClosesTheIsometricRegister
import RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
import RET.Convergence.TheLiftIsTheDepth
import Mathlib

namespace RET.Convergence.TheReturnCarriesOneClosureOnGeneratedTerms

open Complex
open RET.Convergence.GPNStrongSevenCouplingGeneration (Gen)
open RET.Convergence.GPNStrongFullCouplingLaws (FullCouplingRel GenF gccF granularF integrationF)
open RET.Convergence.GCCSpectralCollapse (gccCollapse)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful)
open RET.Convergence.RHConverterFixedPointAssembly (zUnifier)
open RET.Convergence.MirrorFaceReconciliation (reconcile reconcile_FE_eq_gccCollapse)
open RET.Convergence.TheReturnIsRealizedOnTheCover (coverOn coverOn_respects)
open RET.Convergence.GeneratedTermsAreRealizedOnTheWeld (GeneratedTerm)
open RET.Convergence.TheSinksDistinctionsAreTheGenerators (returnCount returnCount_respects)
open RET.Convergence.ArenaIsTheTwoRegisterLattice (rungGen windGen windGen_ne_zero windGen_is_the_deck)
open RET.Convergence.TheArrowsEndsForceTheReflection (legStep two_legs_are_one_closure)
open RET.Convergence.TheArenaIsTheReturnDoubling (the_winding_reads_one)
open RET.Convergence.TheReturnClosesTheIsometricRegister (IsometricRegister)
open RET.Foundations.GroundedRoutes.Correspondences.BridgeCompositionIsProduct
  (pitch spiralRead spiralRead_add deckHom)
open RET.Convergence.RotationFlowEigenvalue (PhaseCircle)
open RET.Convergence.ThePassageCountIsTheReturnCount (depth the_carry_after_the_return_leg)
open RET.Convergence.TheLandingsAreThePassageCount
  (phase phase_is_the_depth_on_the_circle phase_eq_zero_iff)
open RET.Convergence.TheFourPiIsTheEnergyOfTheTwoLegClosure
  (closingLength closingLength_eq_two depth_closingLength)
open RET.Neuro.WeldIsCarryNotErasure (residue carried)
open RET.Convergence.GPNStrongSevenCouplingGeneration (canonicalCascade)
open RET.Convergence.CanonicalCouplingOrder (Coupling site SendsWithin)
open RET.Convergence.OnlyTheCascadeGenerates (deposit_alone_is_decisive)
open RET.Convergence.ThePassageCountIsTheReturnCount
  (depth_eq returnsTaken returnsTaken_even the_passage_count_is_the_return_count)

/-! ## §1 — the lifted realization -/

/-- **F — the closure of the two legs less its rung is `windGen`.** -/
theorem the_closures_winding : (legStep + legStep) - rungGen = windGen := by
  rw [two_legs_are_one_closure]; simp [rungGen, windGen]

/-- **F — `deckHom` at one return is `windGen`.** -/
theorem deckHom_one_eq_windGen : deckHom 1 = windGen := by
  simp [deckHom, windGen]

/-- **F — the cover position after one passage is `windGen`.** -/
theorem one_passages_cover_position_eq_windGen : ((depth 2 * pitch : ℝ) : ℂ) * I = windGen := by
  rw [← RET.Convergence.TheLiftIsTheDepth.deckHom_one_is_one_passages_cover_position,
    deckHom_one_eq_windGen]

/-- **Definition — a passage's winding on the cover by its depth**: the depth after the closing
traversal, `depth closingLength`, times `windGen`. Each leg advances the depth by `½`
(`ThePassageCountIsTheReturnCount.depth_eq`) and the phase by the half-turn
(`TheLandingsAreThePassageCount.the_legs_phase_step_is_forced`). Its agreement with `deckHom 1` is
`passageWinding_eq_deckHom_one`. -/
noncomputable def passageWinding : ℂ := ((depth closingLength : ℝ) : ℂ) * windGen

/-- **F — THE PASSAGE WINDS EXACTLY ONCE.** `passageWinding = windGen`: the closing length is computed
as the least positive length closing every leg, and the depth after it is `1`. -/
theorem the_passage_winds_exactly_once : passageWinding = windGen := by
  rw [passageWinding, depth_closingLength]; simp

/-- **F — the depth route and the deck route agree**: `passageWinding = deckHom 1`. -/
theorem passageWinding_eq_deckHom_one : passageWinding = deckHom 1 := by
  rw [the_passage_winds_exactly_once, deckHom_one_eq_windGen]

/-- **F — the passage's winding closes on the circle**: the depth after the closing traversal, read on
the phase circle, is the phase after it, and that phase is `0`. -/
theorem the_passage_winding_closes_on_the_circle :
    ((depth closingLength : ℝ) : PhaseCircle) = phase closingLength ∧ phase closingLength = 0 := by
  refine ⟨(phase_is_the_depth_on_the_circle _).symm, ?_⟩
  rw [phase_eq_zero_iff, closingLength_eq_two]; exact even_two

/-- **F — the two views of one passage**: after the closing traversal the within-rung residue of the
depth is `0` and its carried part is `1`, and `passageWinding` is one `windGen`. -/
theorem the_two_views_of_one_passage :
    residue 1 (depth closingLength) = 0 ∧ carried 1 (depth closingLength) = 1 ∧
      passageWinding = windGen := by
  have h := the_carry_after_the_return_leg 1
  rw [show 2 * 1 = closingLength by rw [closingLength_eq_two]] at h
  exact ⟨h.1, by exact_mod_cast h.2.1, the_passage_winds_exactly_once⟩

/-- **F — the cover realization keeps the bedrock's imaginary part.** -/
theorem coverOn_im {α : Type} (b : ℂ) (g : Gen α) : (coverOn b g).im = b.im := by
  induction g with
  | irc => rfl
  | raw _ => rfl
  | gcc x ih => simpa [coverOn, gccCollapse] using ih
  | internal x ih => simpa [coverOn] using ih
  | crossView x ih => simpa [coverOn] using ih
  | phase x ih => simp only [coverOn, reconcile_FE_eq_gccCollapse]; simpa [gccCollapse] using ih
  | granular x ih => simpa [coverOn, transmit_faithful] using ih
  | integration x ih =>
    simp only [coverOn, reconcile_FE_eq_gccCollapse]; simpa [gccCollapse] using ih

/-! ### the return, located by the forced order -/

/-- **Definition — a coupling's return step**: `1` when its position has no `Step` into another
coupling's position (`CanonicalCouplingOrder.SendsWithin`), `0` when it has one. -/
def returnStep (c : Coupling) : ℕ := if SendsWithin (site c) then 0 else 1

/-- **F — a coupling's return step is `1` exactly at `integration`**: `integration` is the one
coupling whose position steps into no other coupling's
(`OnlyTheCascadeGenerates.deposit_alone_is_decisive`). -/
theorem returnStep_eq_one_iff (c : Coupling) : returnStep c = 1 ↔ c = Coupling.integration := by
  rw [← deposit_alone_is_decisive]
  unfold returnStep RET.Convergence.OnlyTheCascadeGenerates.DepositsOutside
  split_ifs with h <;> simp [h]

/-- **F — and `0` at every other coupling.** -/
theorem returnStep_eq_zero (c : Coupling) (hc : c ≠ Coupling.integration) : returnStep c = 0 := by
  have h := (returnStep_eq_one_iff c).not.mpr hc
  unfold returnStep at h ⊢
  split_ifs at h ⊢ with h' <;> simp_all

/-- **Definition — the returns a cascade term has taken**: the sum, over its constructors, of their
couplings' return steps. -/
def returnsOf {α : Type} : Gen α → ℕ
  | .irc => 0
  | .raw _ => 0
  | .gcc x => returnStep Coupling.gcc + returnsOf x
  | .granular x => returnStep Coupling.granular + returnsOf x
  | .phase x => returnStep Coupling.phase + returnsOf x
  | .internal x => returnStep Coupling.internal + returnsOf x
  | .crossView x => returnStep Coupling.crossView + returnsOf x
  | .integration x => returnStep Coupling.integration + returnsOf x

/-- **F — the returns taken are `returnCount`.** -/
theorem returnsOf_eq_returnCount {α : Type} (g : Gen α) :
    (returnsOf g : ℤ) = returnCount g := by
  have hi : returnStep Coupling.integration = 1 := (returnStep_eq_one_iff _).mpr rfl
  induction g with
  | irc => rfl
  | raw _ => rfl
  | gcc x ih => simp [returnsOf, returnCount, returnStep_eq_zero Coupling.gcc (by decide), ih]
  | granular x ih =>
    simp [returnsOf, returnCount, returnStep_eq_zero Coupling.granular (by decide), ih]
  | phase x ih => simp [returnsOf, returnCount, returnStep_eq_zero Coupling.phase (by decide), ih]
  | internal x ih =>
    simp [returnsOf, returnCount, returnStep_eq_zero Coupling.internal (by decide), ih]
  | crossView x ih =>
    simp [returnsOf, returnCount, returnStep_eq_zero Coupling.crossView (by decide), ih]
  | integration x ih => simp [returnsOf, returnCount, hi, ih]; omega

/-- **Definition — one passage from a term**: the six couplings after the bedrock's, applied in the
order `CanonicalCouplingOrder.rank` forces, `gcc → granular → phase → internal → crossView →
integration`. -/
def passageFrom {α : Type} (x : Gen α) : Gen α :=
  .integration (.crossView (.internal (.phase (.granular (.gcc x)))))

/-- **Definition — `n` passages from the bedrock**, each starting where the last ended. -/
def passages {α : Type} : ℕ → Gen α
  | 0 => .irc
  | n + 1 => passageFrom (passages n)

/-- **F — one passage from the bedrock is the canonical cascade.** -/
theorem passages_one {α : Type} : (passages 1 : Gen α) = canonicalCascade := rfl

/-- **F — `n` passages have taken `n` returns.** -/
theorem returnsOf_passages {α : Type} (n : ℕ) : returnsOf (passages n : Gen α) = n := by
  have hi : returnStep Coupling.integration = 1 := (returnStep_eq_one_iff _).mpr rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [passages, passageFrom, returnsOf, hi, ih,
      returnStep_eq_zero Coupling.gcc (by decide), returnStep_eq_zero Coupling.granular (by decide),
      returnStep_eq_zero Coupling.phase (by decide),
      returnStep_eq_zero Coupling.internal (by decide),
      returnStep_eq_zero Coupling.crossView (by decide)]
    omega

/-! ### the cover realization by the carry -/

/-- **Definition — the carry realization** at bedrock `b`: the cover realization `coverOn b`, which
sits at `b.im` on the isometric axis (`coverOn_im`), plus `depth (closingLength · returnsOf g) ·
pitch · i`, with `returnsOf g` the sum of `g`'s constructors' return steps. -/
noncomputable def carryOn {α : Type} (b : ℂ) (g : Gen α) : ℂ :=
  coverOn b g + ((depth (closingLength * returnsOf g) * pitch : ℝ) : ℂ) * I

/-- **F — THE RETURN ADDS ONE PASSAGE'S COVER POSITION.** The carry realization of an `integration`
term is `reconcile zUnifier` of its argument's plus `depth closingLength · pitch · i`. -/
theorem carryOn_integration {α : Type} (b : ℂ) (x : Gen α) :
    carryOn b (.integration x) =
      reconcile zUnifier (carryOn b x) + ((depth closingLength * pitch : ℝ) : ℂ) * I := by
  have hi : returnStep Coupling.integration = 1 := (returnStep_eq_one_iff _).mpr rfl
  simp only [carryOn, coverOn, returnsOf, hi, reconcile_FE_eq_gccCollapse, closingLength_eq_two]
  apply Complex.ext <;> simp [gccCollapse, depth_eq]; ring

/-- **F — the collapse adds nothing**: the carry realization of a `gcc` term is `gccCollapse` of its
argument's. -/
theorem carryOn_gcc {α : Type} (b : ℂ) (x : Gen α) :
    carryOn b (.gcc x) = gccCollapse (carryOn b x) := by
  simp only [carryOn, coverOn, returnsOf, returnStep_eq_zero Coupling.gcc (by decide), zero_add]
  apply Complex.ext <;> simp [gccCollapse]

/-- **F — the sections add nothing**: the carry realization of a `granular`, `internal` or
`crossView` term is `transmit` of its argument's. -/
theorem carryOn_sections {α : Type} (b : ℂ) (x : Gen α) :
    carryOn b (.granular x) = transmit (carryOn b x) ∧
    carryOn b (.internal x) = transmit (carryOn b x) ∧
    carryOn b (.crossView x) = transmit (carryOn b x) := by
  simp only [carryOn, coverOn, returnsOf, returnStep_eq_zero Coupling.granular (by decide),
    returnStep_eq_zero Coupling.internal (by decide),
    returnStep_eq_zero Coupling.crossView (by decide), zero_add, transmit_faithful]
  exact ⟨trivial, trivial, trivial⟩

/-- **F — phase adds nothing**: the carry realization of a `phase` term is `reconcile zUnifier` of
its argument's. -/
theorem carryOn_phase {α : Type} (b : ℂ) (x : Gen α) :
    carryOn b (.phase x) = reconcile zUnifier (carryOn b x) := by
  simp only [carryOn, coverOn, returnsOf, returnStep_eq_zero Coupling.phase (by decide), zero_add,
    reconcile_FE_eq_gccCollapse]
  apply Complex.ext <;> simp [gccCollapse]

/-- **F — `n` passages from the bedrock sit at the bedrock's height plus the cover position after
`n` passages.** -/
theorem carryOn_passages_im {α : Type} (b : ℂ) (n : ℕ) :
    (carryOn b (passages n : Gen α)).im = b.im + depth (2 * n) * pitch := by
  simp [carryOn, coverOn_im, returnsOf_passages, closingLength_eq_two]

/-! ### the lifted realization -/

/-- **Definition — the lifted realization** on the free cascade, at bedrock `b`: the carry
realization `carryOn b`. Its equations at `gcc`, `granular`, `internal`, `crossView`, `phase` and
`integration` are `carryOn_gcc`, `carryOn_sections`, `carryOn_phase` and `carryOn_integration`. -/
noncomputable def liftOn {α : Type} (b : ℂ) : Gen α → ℂ := carryOn b

/-- **F — the carry realization is the lifted realization**: `carryOn b = liftOn b`. -/
theorem carryOn_eq_liftOn {α : Type} (b : ℂ) : carryOn (α := α) b = liftOn b := rfl

/-- **F — `gccCollapse` keeps a winding.** -/
theorem gccCollapse_add_windGen (s : ℂ) : gccCollapse (s + windGen) = gccCollapse s + windGen := by
  apply Complex.ext <;> simp [gccCollapse, windGen]

/-- **F — the lifted realization is the cover realization plus `returnCount` windings.** -/
theorem liftOn_eq {α : Type} (b : ℂ) (g : Gen α) :
    liftOn b g = coverOn b g + (returnCount g : ℂ) * windGen := by
  show carryOn b g = _
  rw [carryOn, ← returnsOf_eq_returnCount, depth_eq, closingLength_eq_two]
  simp [windGen]; ring

/-! ### the position of `n` passages, carried by the traversal's returns -/

/-- **Definition — the position of `n` passages at bedrock `b`**: the cover realization of `n`
passages plus the cover position after `closingLength · n` legs of the traversal,
`depth (closingLength · n) · pitch · i`. -/
noncomputable def passagePosition {α : Type} (b : ℂ) (n : ℕ) : ℂ :=
  coverOn b (passages n : Gen α) + ((depth (closingLength * n) * pitch : ℝ) : ℂ) * I

/-- **F — the carried part of the depth after `n` passages' legs is the number of returns the
traversal has taken over them, which is `n`.** -/
theorem the_carried_count_of_n_passages (n : ℕ) :
    carried 1 (depth (closingLength * n)) = (returnsTaken (closingLength * n) : ℤ) ∧
    returnsTaken (closingLength * n) = n := by
  refine ⟨the_passage_count_is_the_return_count _, ?_⟩
  rw [closingLength_eq_two, returnsTaken_even]

/-- **F — `n` passages sit at the bedrock's height plus the returns taken over their legs, in
pitches.** -/
theorem passagePosition_im {α : Type} (b : ℂ) (n : ℕ) :
    (passagePosition (α := α) b n).im =
      b.im + (returnsTaken (closingLength * n) : ℝ) * pitch := by
  have h := (the_carried_count_of_n_passages n).2
  rw [h]
  simp only [passagePosition, Complex.add_im, coverOn_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, depth_eq, closingLength_eq_two]
  push_cast; ring

/-- **F — one more passage advances the position by one pitch on the isometric axis.** -/
theorem one_more_passage_advances_one_pitch {α : Type} (b : ℂ) (n : ℕ) :
    (passagePosition (α := α) b (n + 1)).im - (passagePosition (α := α) b n).im = pitch := by
  rw [passagePosition_im, passagePosition_im, (the_carried_count_of_n_passages n).2,
    (the_carried_count_of_n_passages (n + 1)).2]
  push_cast; ring

/-- **F — the lifted realization of `n` passages is their position.** -/
theorem liftOn_passages {α : Type} (b : ℂ) (n : ℕ) :
    liftOn b (passages n : Gen α) = passagePosition (α := α) b n := by
  show carryOn b (passages n) = _
  rw [carryOn, passagePosition, returnsOf_passages]

/-- **F — the lifted realization is the cover realization plus `deckHom` of the return count.** -/
theorem liftOn_eq_coverOn_add_deckHom {α : Type} (b : ℂ) (g : Gen α) :
    liftOn b g = coverOn b g + deckHom (returnCount g) := by
  rw [liftOn_eq]; simp [deckHom, windGen]

/-- **F — the lifted realization respects every clause of the coupling relation.** -/
theorem liftOn_respects {α : Type} (b : ℂ) {x y : Gen α} (h : FullCouplingRel x y) :
    liftOn b x = liftOn b y := by
  rw [liftOn_eq, liftOn_eq, coverOn_respects b h, returnCount_respects h]

/-- The lifted realization on the coupling quotient, at bedrock `b` (a definition: `liftOn b`
descended through `liftOn_respects`). -/
noncomputable def liftQ {α : Type} (b : ℂ) : GenF α → ℂ :=
  Quot.lift (liftOn b) (fun _ _ h => liftOn_respects b h)

/-! ## §2 — the radial presentation, and the cover -/

/-- **F — RADIALLY THE RETURN IS THE COLLAPSE AFTER THE CARRY.** `liftQ b (integrationF q)` and
`liftQ b (gccF (granularF q))` have one real part, and it is `½`. -/
theorem radially_the_return_is_the_collapse_after_the_carry {α : Type} (b : ℂ) (q : GenF α) :
    (liftQ b (integrationF q)).re = (liftQ b (gccF (granularF q))).re ∧
      (liftQ b (integrationF q)).re = 1 / 2 := by
  induction q using Quot.inductionOn with
  | h g =>
    show (carryOn b (.integration g)).re = (carryOn b (.gcc (.granular g))).re ∧
      (carryOn b (.integration g)).re = 1 / 2
    rw [carryOn_integration, carryOn_gcc, (carryOn_sections b g).1, closingLength_eq_two,
      one_passages_cover_position_eq_windGen, reconcile_FE_eq_gccCollapse]
    simp [gccCollapse, windGen]

/-- **F — ON THE COVER THE RETURN CARRIES ONE WINDING**: `liftQ b (integrationF q)` is
`liftQ b (gccF (granularF q))` plus `windGen`. -/
theorem on_the_cover_the_return_carries_one_winding {α : Type} (b : ℂ) (q : GenF α) :
    liftQ b (integrationF q) = liftQ b (gccF (granularF q)) + windGen := by
  induction q using Quot.inductionOn with
  | h g =>
    show carryOn b (.integration g) = carryOn b (.gcc (.granular g)) + windGen
    rw [carryOn_integration, carryOn_gcc, (carryOn_sections b g).1, closingLength_eq_two,
      one_passages_cover_position_eq_windGen, reconcile_FE_eq_gccCollapse, transmit_faithful]

/-- **F — the two collapses separate on the cover**: `liftQ b (integrationF q)` is not
`liftQ b (gccF (granularF q))`. -/
theorem the_two_collapses_separate_on_the_cover {α : Type} (b : ℂ) (q : GenF α) :
    liftQ b (integrationF q) ≠ liftQ b (gccF (granularF q)) := by
  rw [on_the_cover_the_return_carries_one_winding]
  intro h
  exact windGen_ne_zero (by linear_combination h)

/-! ## §3 — the closed register and `spiralRead` -/

/-- **F — EVERY TERM SITS AT THE BEDROCK'S POINT OF THE CLOSED REGISTER**: the imaginary part of every
value of `liftQ b` is `b.im` in `IsometricRegister`. -/
theorem every_term_sits_at_the_bedrocks_point_of_the_closed_register {α : Type} (b : ℂ)
    (q : GenF α) :
    (((liftQ b q).im : ℝ) : IsometricRegister) = ((b.im : ℝ) : IsometricRegister) := by
  induction q using Quot.inductionOn with
  | h g =>
    show (((liftOn b g).im : ℝ) : IsometricRegister) = _
    have him : (liftOn b g).im = b.im + (returnCount g : ℝ) * pitch := by
      rw [liftOn_eq]; simp [windGen, coverOn_im]
    have hz : (((returnCount g : ℝ) * pitch : ℝ) : IsometricRegister) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨returnCount g, by simp [zsmul_eq_mul]⟩
    rw [him, AddCircle.coe_add, hz, add_zero]

/-- **F — on the closed register the return is the collapse after the carry**: the imaginary parts of
`liftQ b (integrationF q)` and `liftQ b (gccF (granularF q))` are one point of `IsometricRegister`. -/
theorem on_the_closed_register_the_return_is_the_collapse_after_the_carry {α : Type} (b : ℂ)
    (q : GenF α) :
    (((liftQ b (integrationF q)).im : ℝ) : IsometricRegister) =
      (((liftQ b (gccF (granularF q))).im : ℝ) : IsometricRegister) := by
  rw [every_term_sits_at_the_bedrocks_point_of_the_closed_register,
    every_term_sits_at_the_bedrocks_point_of_the_closed_register]

/-- **F — `spiralRead` reads the return as the collapse after the carry.** -/
theorem at_the_sink_the_return_reads_as_the_collapse_after_the_carry {α : Type} (b : ℂ)
    (q : GenF α) :
    spiralRead (liftQ b (integrationF q)) = spiralRead (liftQ b (gccF (granularF q))) := by
  rw [on_the_cover_the_return_carries_one_winding, spiralRead_add, the_winding_reads_one, mul_one]

/-- **F — a step added to a content is read alike by `spiralRead` exactly when it is a whole multiple
of `windGen`.** -/
theorem a_step_reads_alike_at_the_sink_iff_whole_windings (s w : ℂ) :
    spiralRead (s + w) = spiralRead s ↔ ∃ n : ℤ, w = (n : ℂ) * windGen := by
  rw [spiralRead_add, ← windGen_is_the_deck]
  have hne : spiralRead s ≠ 0 := by
    unfold spiralRead; exact Complex.exp_ne_zero _
  constructor
  · intro h; exact mul_left_cancel₀ hne (by rw [h, mul_one])
  · intro h; rw [h, mul_one]

/-! ## §4 — generated terms -/

/-- **F — EVERY GENERATED TERM IS FULLY CLOSED** under `liftQ b`: real part `½`, and its imaginary part
at `b.im` in `IsometricRegister`. -/
theorem every_generated_term_is_fully_closed {α : Type} (b : ℂ) {q : GenF α} (h : GeneratedTerm q) :
    (liftQ b q).re = 1 / 2 ∧
      (((liftQ b q).im : ℝ) : IsometricRegister) = ((b.im : ℝ) : IsometricRegister) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨(radially_the_return_is_the_collapse_after_the_carry b p).2,
    every_term_sits_at_the_bedrocks_point_of_the_closed_register b _⟩

/-! ## §5 — capstone -/

/-- **F (capstone) — the return carries one closure on generated terms.**
(i) The closure of the two legs less its rung is `windGen`.
(ii) The lifted realization (a definition: the carry realization) is the cover realization plus
`returnCount` windings;
`deckHom 1 = windGen`, and `passageWinding = deckHom 1`.
(iii) For every `q`, `liftQ b (integrationF q)` and `liftQ b (gccF (granularF q))` have real part `½`;
the first is the second plus `windGen`, so they are distinct.
(iv) Every value of `liftQ b` sits at `b.im` in `IsometricRegister`; there the two are one point, and
`spiralRead` reads them alike; a step is read alike by `spiralRead` exactly when it is a whole multiple
of `windGen`.
(v) Every generated term has real part `½` and sits at `b.im` in `IsometricRegister`. -/
theorem the_return_carries_one_closure_on_generated_terms {α : Type} :
    (legStep + legStep) - rungGen = windGen ∧
    (∀ (b : ℂ) (g : Gen α), liftOn b g = coverOn b g + (returnCount g : ℂ) * windGen) ∧
    deckHom 1 = windGen ∧ passageWinding = deckHom 1 ∧
    (∀ (b : ℂ) (q : GenF α),
      (liftQ b (integrationF q)).re = (liftQ b (gccF (granularF q))).re ∧
        (liftQ b (integrationF q)).re = 1 / 2) ∧
    (∀ (b : ℂ) (q : GenF α), liftQ b (integrationF q) = liftQ b (gccF (granularF q)) + windGen) ∧
    (∀ (b : ℂ) (q : GenF α), liftQ b (integrationF q) ≠ liftQ b (gccF (granularF q))) ∧
    (∀ (b : ℂ) (q : GenF α),
      (((liftQ b q).im : ℝ) : IsometricRegister) = ((b.im : ℝ) : IsometricRegister)) ∧
    (∀ (b : ℂ) (q : GenF α),
      (((liftQ b (integrationF q)).im : ℝ) : IsometricRegister) =
        (((liftQ b (gccF (granularF q))).im : ℝ) : IsometricRegister)) ∧
    (∀ (b : ℂ) (q : GenF α),
      spiralRead (liftQ b (integrationF q)) = spiralRead (liftQ b (gccF (granularF q)))) ∧
    (∀ s w : ℂ, spiralRead (s + w) = spiralRead s ↔ ∃ n : ℤ, w = (n : ℂ) * windGen) ∧
    (∀ (b : ℂ) (q : GenF α), GeneratedTerm q →
      (liftQ b q).re = 1 / 2 ∧
        (((liftQ b q).im : ℝ) : IsometricRegister) = ((b.im : ℝ) : IsometricRegister)) :=
  ⟨the_closures_winding, liftOn_eq, deckHom_one_eq_windGen, passageWinding_eq_deckHom_one,
   radially_the_return_is_the_collapse_after_the_carry,
   on_the_cover_the_return_carries_one_winding, the_two_collapses_separate_on_the_cover,
   every_term_sits_at_the_bedrocks_point_of_the_closed_register,
   on_the_closed_register_the_return_is_the_collapse_after_the_carry,
   at_the_sink_the_return_reads_as_the_collapse_after_the_carry,
   a_step_reads_alike_at_the_sink_iff_whole_windings,
   fun b _ h => every_generated_term_is_fully_closed b h⟩

/-! ## Axiom footprint -/

#print axioms the_closures_winding
#print axioms deckHom_one_eq_windGen
#print axioms one_passages_cover_position_eq_windGen
#print axioms the_passage_winds_exactly_once
#print axioms passageWinding_eq_deckHom_one
#print axioms the_passage_winding_closes_on_the_circle
#print axioms the_two_views_of_one_passage
#print axioms coverOn_im
#print axioms returnStep_eq_one_iff
#print axioms returnStep_eq_zero
#print axioms returnsOf_eq_returnCount
#print axioms passages_one
#print axioms returnsOf_passages
#print axioms carryOn_integration
#print axioms carryOn_gcc
#print axioms carryOn_sections
#print axioms carryOn_phase
#print axioms carryOn_passages_im
#print axioms carryOn_eq_liftOn
#print axioms the_carried_count_of_n_passages
#print axioms passagePosition_im
#print axioms one_more_passage_advances_one_pitch
#print axioms liftOn_passages
#print axioms gccCollapse_add_windGen
#print axioms liftOn_eq
#print axioms liftOn_eq_coverOn_add_deckHom
#print axioms liftOn_respects
#print axioms radially_the_return_is_the_collapse_after_the_carry
#print axioms on_the_cover_the_return_carries_one_winding
#print axioms the_two_collapses_separate_on_the_cover
#print axioms every_term_sits_at_the_bedrocks_point_of_the_closed_register
#print axioms on_the_closed_register_the_return_is_the_collapse_after_the_carry
#print axioms at_the_sink_the_return_reads_as_the_collapse_after_the_carry
#print axioms a_step_reads_alike_at_the_sink_iff_whole_windings
#print axioms every_generated_term_is_fully_closed
#print axioms the_return_carries_one_closure_on_generated_terms

end RET.Convergence.TheReturnCarriesOneClosureOnGeneratedTerms
