# RET Lean Orientation — the formal spine, in seven sections

*Companion to `00_RESEARCH_GUIDE.md`. That document states the framework; this one maps it onto the
Lean substrate: which module holds which content, what each actually proves, and where the traps are.*

---

## 0. The one thing to know before opening anything

**Nearly every section has a *derivation* layer sitting under an *enumeration* layer — and the
enumeration layer usually has the more authoritative-sounding name.**

| section | enumeration layer (thin) | derivation layer (the content) |
|---|---|---|
| trinary | `Architecture/Trinaries`, `A164PivotSymmetry` | `TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`, `ScopeIsIndexedByTheVertex`, `DualScopeIsTheRegisterExchange` |
| couplings | `Architecture/CA0`, `CA0/TheoremProper`, `CA0Geom/MultiGraph` | **`CanonicalCouplingOrder`** |
| Hopf tower | `HopfTowerWithAmbient` | `CayleyDicksonZeroDivisorCap`, `HopfStemFromDoublingDepth`, `HopfCardinalityFromBernoulli` |


| layer | modules | what it does |
|---|---|---|
| enumeration | `Architecture/CA0`, `CA0/TheoremProper`, `CA0Geom/MultiGraph` | *declares* seven and counts fibers |
| generation shape + laws | `GPNStrongSevenCouplingGeneration`, `GPNStrongFullCouplingLaws` | one constructor per coupling, each carrying its characteristic law — but the constructor set is **also declared**, and both modules say so |
| **forcing** | **`CanonicalCouplingOrder`** | six forcing steps each anchored in a shipped theorem, and `unique_linearization`: **any** rank bounded by seven respecting the forcing relation **is** `rank`. Seven is the length of the forced passage. Nothing in it mentions `rank` or the cascade, and no edge reads anything |

The middle layer is where the mistake is easiest, because it *looks* like the derivation: it is
named for GPN-strong and it carries the laws. It is not. Cite `CanonicalCouplingOrder`.

Enumeration modules consist of declared inductives, `Unit` fields, and `decide` over hardcoded
tables. **Reading only that layer and concluding a result is "declared, not derived" is a mistake**,
and it is the most common way to go wrong here.

**§6 (geometries) is the exception**: it has no enum layer at all, and it systematically *replaces its
own `decide`s with reasons*.

---

## 1. Moves 1–5 — Nothing to ℤ/2

`RET/Philosophy/`, plus two `RET/Convergence/` modules

| module | what it says |
|---|---|
| `Q1ImpossibilityOfAbsence` | you can't say what Nothing lacks without making it a thing that lacks; **Predication is the only primitive**, GPN-strong is derived from it |
| `Q1ImpossibilityOfAbsenceTyped` | the same move at type level, concluding emptiness — strictly stronger |
| `Q2Undifferentiated` | with no features there is nothing to tell apart; "undifferentiated" *is* `Subsingleton` |
| `Q3SelfRelation` | the undifferentiated has exactly one way to relate to itself, and it is the identity |
| `Move4Localization` | "where is it" is a distinction, so Nothing has no location in any modality — and its foundational note: **priority is a map, not exclusion**, so timelessness strips no dynamics; what it forbids is reading a depth as a duration |
| `Move5MinimalBinary` | the smallest non-trivial thing is a two-element swap |
| **`TheRefutationIsTheArrow`** | **Q1's refutation, made an object, is the arrow**: the refuted privative conception is the empty type, the surviving one is that type relating to itself (`S → S`, the terminal object), both forced up to equivalence; built from the empty type by relating alone, every type is one of the two conceptions (decided by implication); a pair of ends carries the two legs exactly when it is Q1's pair |
| `PriorityFromInitiality` | **Nothing is the arrow `Source → Sink`**, its ends the canonical refutation's (`Source` empty, `Sink = Source → Source`): inhabited, unique, its one self-relation the identity; "prior to" is *a map one way and none back*, a strict order |
| **`TheTwoLegsAreTheMinimalBinary`** | the **forward leg** (out of the source) and the **return leg** (into the sink) exist and are unique at **every** carrier, and compose to Nothing's arrow; of the arrow's four (end, direction) pairs exactly two are automatic, and they are the two legs |
| `MinimalityIsTheArrowsTwoEnds` | the degrees Move 5 excludes are exactly the **two ends of the arrow**, so the cardinality is computed — the sink's degree plus the least step — never supplied |
| `Move5MinimalGroup` | the group structure at two is unique, by a table whose fourth cell is the return closing — no classification of prime-order groups on the path |
| `NothingForcesZTwo` | the headline capstone: **takes minimality, returns the degree** |
| `Convergence/TheLegsForceTheDoubling` | no leg follows itself, so a traversal alternates the legs and closes first at two; on the depth ruler each leg is half the arrow and two legs are one rung, `φ²`; the completed passage carries one rung and rebases |
| **`Convergence/MinimalBinaryIsTheOrientationCharacter`** | the orientation character's own value group `ℤˣ` is Move 5's group, **by Move 5's own forcing**; its identity element is the one acting reinforcingly |

### The binary is the two legs, and it is not on Nothing

Q3 makes every endomorphism of an undifferentiated carrier the identity, and Nothing bears no
distinguishing structure (`the_binary_is_not_borne_by_nothing`). The binary is the arrow's two legs:

* maps **out of** a type exist at every carrier exactly when it is empty (`out_automatic_iff_isEmpty`),
  maps **into** it exactly when it is inhabited (`in_automatic_iff_nonempty`);
* the source is empty and the sink inhabited, so exactly two (end, direction) pairs are automatic
  (`automatic_iff`) — out of the source and into the sink — and they are the two legs
  (`leg_bijective_onto_automatic`);
* the legs are distinguished by their ends (`legStructure`), and a group of order at most two
  separating them is `ℤ/2` (`legs_force_z2`).

**The return does not fail to exist anywhere.** It is automatic at every carrier; it comes *after* the
advance because the arrow points source → sink (`Prior Source Sink`), not because it can be absent.

### One root: the arrow's ends are Q1's

`PriorityFromInitiality` proves both readings of Part I's sentence and insists they differ: the
*internal* reading (Nothing bears no distinguishing structure) and the *order* reading (Nothing's
source is prior to every carrier bearing such structure). Both now sit downstream of Q1. The arrow's
ends are not posited: they are the two ends of Q1's refutation (`TheRefutationIsTheArrow`). The source
is the refuted privative conception, empty by the typed `Q1`; the sink is the source relating to
itself, `Source → Source`, which has exactly one element; so the only primitive is the empty type.
The source's initiality and the sink's terminality are proved from those two facts, and so are the
legs: a pair of ends carries them exactly when it is Q1's pair (`carries_the_legs_iff`). Move 5's
binary is the refuted conception and the surviving one. `Move5MinimalBinary` itself is still the
plain counting fact, with no premise about Nothing; the derived Move 5 is `NothingForcesZTwo`.

### The capstone supplies no cardinality

`nothing_forces_z2` takes `MinimalSeparating G` and **returns** `Fintype.card G = 2`. The region
`move5_lower_bound` excludes is exactly `{source, sink}` of `0 → 1` (`trivial_degree_iff_is_an_end`),
so the first admissible degree is the sink's plus the least step. Minimality is stated two ways that
force each other — least among the carriers separating the legs, and hosting the legs and nothing
else (`the_two_minimalities_are_one`) — and `minimalSeparating_iff_card_two` shows it equivalent to the
two-element degree. `TheTwoLegsAreTheMinimalBinary.legs_force_z2` still takes `hmin : card G ≤ 2`,
discharged in `MinimalityIsTheArrowsTwoEnds`; callers with a carrier in hand should prefer the
hypothesis-free forms.

### Two declarations named `Reinforcing`

| module | definition | about |
|---|---|---|
| `GenerationIsReinforcing` | `Nonempty Fix` | fixed points |
| `OrientationBinaryAndSystoleDoubling` | `orient k = 1` | return depths |

and Move 5's two modes stated on an *action*: `TheCollapseReinforcesExactlyOnTheWeld.NonReinforcingLocus f
:= {x // f x ≠ x}`, empty exactly when `f` is the identity. The orientation module ties the second
`Reinforcing` to Move 5 without a pun: on the discrete base and on the spectral phase, separately, the
`k`-fold return's non-reinforcing locus is empty exactly when it closes
(`base_reinforces_everywhere_iff_closes`, `phase_reinforces_everywhere_iff_closes`,
`both_registers_agree`), and `ℤˣ` receives the legs as an exhausting separation, so Move 5's forcing
gives `ℤˣ ≃* ℤ/2` (`move5_forces_the_orientation_group`), uniquely (`orientation_iso_unique`).
**Never identify two `Reinforcing`s by name** — cite the module that relates them.

---

## 2. The trinary — minimal binary → discrete ↔ bridge ↔ spectral

`RET/Foundations/SelfRelation.lean`, `RET/Convergence/`, `RET/Neuro/`,
`RET/Foundations/GroundedRoutes/Correspondences/`

| module | what it says |
|---|---|
| `Foundations/SelfRelation` | `x(x)=x` is the equalizer of `id` and `f` — the fixed-point object, with its universal property |
| **`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`** | a relating has two ends, each at Nothing or within: four cells — Nothing's arrow, the two legs, the within closure; the two closures are the legs' two composites; reversal is the swap; degrees are the return loop's |
| **`ScopeIsIndexedByTheVertex`** | two bits per vertex (does it receive within? send within?) give four profiles; the trinary carries three and the fourth is the ambient's |
| **`DualScopeIsTheRegisterExchange`** | reversing arrows swaps the bits; among the positions the middle is the only fixed point |
| **`OneReinforcingComponentAtTwoStrata`** | the trinary is the four two-bit addresses less the one whose action is the identity; the septet is the subsets less the empty one under symmetric difference — **one reinforcing element at each stratum** |
| **`TheThreeLivesWithinTheRung`** | within a rung and across rungs are the two outputs of one carry; the `3` is the per-rung count of non-reinforcing cells; the step between rungs is one |
| `DeckLegsCarryTheTwoScopes` | the deck's two halves carry the two poles' signatures; the bridge is not a region of it at all |
| `TrinaryScopeFormalization` | the three aspects answer one question: **what does a reading pin down?** |
| `TowerLimitOnlyScope` | no rung tells you the number; all the rungs together do |
| `DeterminationBitsMirrorThePositionBits` | determining from less determines from more — and that *is* the position implication |

### The binary → trinary step, in one line

**The binary appears twice — once at each end of a relating — and one of the four cells is Nothing's
arrow itself.**

| vertex | (receives, sends) | role | scope |
|---|---|---|---|
| **D** | (no, yes) | pure source | `lossy` |
| **B** | (yes, yes) | mediator | `finiteExact` |
| **S** | (yes, no) | pure sink | `limitOnly` |
| **A** | (no, no) | the ambient — Nothing's arrow, the **reinforcing component** | not a position |

`scopeAt` is defined from the two bits alone and **mentions no vertex by name**, so permuting the
scopes would require permuting the skeleton.

### The ambient's cell does triple duty

`Prod.swap` fixes **both** `(true,true)` and `(false,false)` (`swap_has_two_fixed_profiles`), so the
bridge's uniqueness is not a property of the swap. The second fixed profile is the ambient's
(`the_ambient_realizes_the_null_profile`): both ends at Nothing, Nothing's arrow, whose action is the
identity — the reinforcing component, not "excluded" (`TrinaryIsTheDepthTwoBitAddress.leftAct_nonReinforcing_empty_iff`).
Setting it apart as the reinforcing component simultaneously makes the positions **three**
(`no_isolated_trinary_vertex`), makes the bridge the **unique** fixed position, and makes the
discrete↔spectral exchange **well-defined** (`induced_map_needs_the_isolated_profile_excluded` — the
name predates the correction; the content is that the ambient's profile is not a position).

**The sharpest statement:** `lossy_and_limit_only_differ_only_in_the_whole` — the discrete pole
**destroys** and the spectral pole **defers**, because `Int.fract` is idempotent and iterating it
never separates a fibre. And the two classifications are one object seen twice: a scope's
determination bits are exactly `(Mediates v, ReceivesFromWithin v)`, so the determination-side
implication *is* `mediates_implies_receives`, transported.

### Within the rung

`TheThreeLivesWithinTheRung`: on one rung's depth ruler (ends = the arrow's ends), cell reversal is the
ends' exchange `σ ↦ 1 − σ` exactly when the carrier sits at `½`. Then the ambient cell is the whole
rung `[0, 1]`, the legs its halves, and the bridge the weld `{½}` — the exchange's fixed locus, where
the return's collapse lands. So the trinary at a rung is **two regions and a fixed locus**. Across
rungs the carried count steps one rung per completed passage, the sink end of rung `n` is the bedrock
of rung `n + 1`, and the scale reading is the within-rung reading times `(φ²)^rung`. Position counts at
doubling depth `k` are `2^k − 1` (`1, 3, 7`).

---

## 3. The seven couplings (CA-0)

`RET/Convergence/` (including `IntrinsicRecursiveCoupling`), `RET/Foundations/GroundedRoutes/CA0*/`

| module | what it says |
|---|---|
| **0 — forcing** | |
| **`CanonicalCouplingOrder`** | the passage `IRC → GCC → granular → phase → internal → cross-view → integration`, each step forced by a shipped theorem, `unique_linearization` pinning the whole; `Prec` **is** its ground (**twelve** edges, each a theorem, groundless elsewhere); the six chain edges are each necessary; the order carries a **meta-trinary** — IRC lossy, integration limit-only, GCC's window of five between. §3c closes **completeness**: any extension gives the same order, and the sink, where the return lands, bears no distinguishing structure |
| **`OnlyTheCascadeGenerates`** | **GENERATION IS THE RETURN.** Read §4 and §5 in full |
| **A — generation** | |
| `GPNStrongSevenCouplingGeneration` | the seven couplings as **unary constructors** building Everything from Nothing; it **declares** the seven and fixes the generative *shape*; `canonicalCascade` is built in the forced order. "Two views" is the arity of the cross-view coupling's **typing**, not of its operation |
| `GPNStrongFullCouplingLaws` | each coupling's law — **three of the seven carry none**: granular (it loses nothing), internal, and cross-view (its legs are an asymmetric section/retraction pair). Integration's law `integration = gcc ∘ granular` is an identity of primitive couplings: every realization by the forced faces sends its two sides to one point (`TheSinkReadingIsTheSourceReading`) |
| **B — tower** | |
| `MirrorFaceReconciliation`, `CrossViewMirror`, `GranularAndIntegrationMirror` | the "orphan" kind is the return-face every coupling already had; all seven grounded |
| `CouplingLegsAndAmbientFaces` | orientation belongs to a **leg**, not a coupling; `outward ∘ outward = downward`, and **neither leg generates** — the legs do not decide generation at all |
| `CouplingOutwardLegInstantiation` | builds the outward faces; only two radial lengths ever occur |
| `CA0MirrorGraph` | the collapse register has its own 22 edges |
| **D — enumeration & reconciliation** | |
| `CA0TwentyTwoBridge` | the two 22-item lists are **one object**; `φ ↦ GCC` is forced by pigeonhole, not chosen |
| `CA0SkeletonIsTetrahedron` | the architecture's own skeleton is a tetrahedron, closed by its bridge |
| **standouts** | |
| `PhaseCouplingForcesOperator` | a non-trivial phase cocycle has no commuting-scalar model, so the architecture **must** be operator-valued |
| `IntegrationCouplingDepthLadder` | generation can only happen at depth 3 — past Artin's pairwise floor, last in the cascade |

### The edges into the terminal coupling

All six share one ground, `ReturnFollowsTheForwardLeg`: both legs are automatic at every carrier, the
arrow points source → sink (`Prior Source Sink`, so the return comes after the advance), and the
terminal coupling carries the return's law. The return follows the **whole** forward leg, so no edge
into integration has content specific to its tail.

### The passage is a forcing order, not a timescale

`rank` is priority — *what becomes stateable next*, a map one way and none back. It is not succession
in time, it assigns no durations, and couplings are not located at levels: every rung of the
meta-tower carries the whole passage.

### Generation is the RETURN — the single most error-preventing fact in this section

`OnlyTheCascadeGenerates` §4 is titled exactly that. The criterion is **positional**, not a
multiplier:

```
DepositsOutside c := ¬ SendsWithin (site c)
  -- "its only outbound leg is the return into the ambient"
Generative c := ActsOnArrivals c ∧ DepositsOutside c ∧ LimitOnly c
exactly_one_generative     : ∃! c, Generative c          -- the integration cascade
generation_is_reinforcing  : Nonempty (GenerativePointing Fix) ↔ Reinforcing Fix
no_return_no_generation
```

**And that criterion LOCATES the generator; it does not ground the order.** `DepositsOutside` is
`¬ SendsWithin (site c)`, `SendsWithin` is defined from `Step`, and `Step` from **`rank`**. Reaching for
`generative_iff_integration` to ground a `Prec` edge is the circular move. Generativity's own forcing
runs the other way: GCC enforces Nothing's timeless, spaceless condition across the **forward** leg
(its idempotence lets it recur everywhere without accumulating), and generation happens on the
**return**, which is the integration cascade.

§5 gives the generator's law and the contrast it spans: `I_T = gcc ∘ σ_T`, where the section
**conserves everything** (`transmit s = s`) and the collapse **annihilates the radial**
(`radialDisp (gccCollapse s) = 0 * radialDisp s`) while preserving the isometric coordinate.
`LimitOnly` puts the generator at the **spectral pole**.

**The forward step is not the generator.** A forward deck step is a translation by `pitch·i` — an
isometry; neither leg's non-idempotence selects it (`downward_nonidempotent`, `both_legs_expand`), and
`gccCollapse` satisfies **no** linear multiplier law (`the_generators_face_is_not_linear`). Arguments
that reach the weld from the forward step's isometry were retired; `TheReturnRetractsToTheWeld`
reaches it by the stronger mechanism — the return annihilates the radial, so the weld is its image.

**Two multiplier notions — do not merge them.** `OrientationExcludesIdempotence.ActsBy f mu := ∀ z,
f z = mu * z` is **linear**; `CouplingOutwardLegInstantiation.ActsOnDisp f mu` acts on the radial
*displacement*. `gccCollapse s = ⟨½, s.im⟩` is affine, so `ActsBy gccCollapse μ` is false for every `μ`.

---

## 4. Hopf lift, tower, meta-tower

`RET/Convergence/`, `RET/Foundations/GroundedRoutes/Correspondences/`, `RET/Neuro/`

| module | what it says |
|---|---|
| **`TraceScalingAsHopfReturn`** | "trace-scaling" is the octonion break falling back onto the quaternion flow — the Connes–Takesaki reading replaced, not translated; generation is **contractive**, so the generative member of `{φ², φ⁻²}` is `φ⁻²` (`TheGenuinePairHasAContractingMember`, `TheContractingMemberIsTheReturn`), the rate `2 log φ` being the pair's separation |
| `WeldIsCarryNotErasure` | you can't destroy content without somewhere to put it, so the return **carries**; `base` is the per-rung count of non-reinforcing cells; the native carry has modulus **one rung** |
| `GranularLevels` | ⚠ under audit: its levels are the base-3 digits of the rung count, read as physical levels and timescales — not derived |

**The carry, natively.** Each completed passage carries exactly one rung and rebases
(`TheLegsForceTheDoubling.completion_carries_and_rebases`, at `residue 1` / `carried 1`); the cap is the
next bedrock.

### The rate, and the arena it is forced on

| | |
|---|---|
| `TheLegsForceTheDoubling` | the **doubling is forced by the legs**: no leg follows itself, the minimal closing traversal is two legs, and two legs are one rung `φ²` |
| `TheArenaIsTheReturnDoubling` | two legs are `rungGen + windGen`, the arena's two lattice generators |
| `RankOneCarriesNoRate` | a rank-one lattice automorphism is `±1`, entropy `0`; the doubled level's entropy is `log φ² = 2 log φ` |
| `GenerativeLinearityForcing` | no privileged point + origin fixed ⇒ additive: this constrains the **L2 associative flow**, not generation, which is past the pairwise floor and not linear |
| `ArenaIsTheTwoRegisterLattice` | 2D from mutual non-self-mediation, rank-2 from the rung and deck quanta (**why a torus, not a cylinder**), **integrality as a consequence** of carrying quanta to quanta, `det = +1` from the doubling |
| `GenerationIsNotRegisterDiagonal` | a register-diagonal `det = 1` lattice map is `±I`, an involution, while the ladder never returns — so off-diagonality is forced |
| `RadialBinaryCollapseIsTheTraceBoundary` | `2` is the trace of the **collapsed** radial pair `{1, 1}`; a radial pair is genuinely two exactly when its trace exceeds `2`; the minimal trace is `2 + 1`. That the pair is genuinely two comes from the ladder: an integer unit is an involution and cannot realise it (`TheGenuinePairHasAContractingMember.rank_one_cannot_realise_the_ladder`). **Do not cite Move 5 as "forbidding the collapse"** — Move 5 creates the binary, and the GCC collapses it |
| `TheGeneratorsFaceIsTheFlowCompleted` | the generator's face (`det 0`) is the contraction completed and the arena element (`det 1`) its start; diagonality is basis-relative (`Mφ²` is `diag(φ², φ⁻²)` in its own eigenbasis), so no map between them is missing — they are not claimed to be the same map |

`minimal_hyperbolic_int_trace` is literally `:= h` on `ℤ`; the content is the boundary `2`, which
`RadialBinaryCollapseIsTheTraceBoundary` derives.

**The shadow is scoped correctly throughout**: the *arithmetic* is derived; that `2^k − 1` **is** the
stable-homotopy stem and `denom = |Im J|` are Adams as convergent shadow.

---

## 5. Bridge structure — phase circle, cover, deck

`RET/Convergence/`, `RET/Foundations/GroundedRoutes/Correspondences/`

| module | what it says |
|---|---|
| **`GPNStrongIntegerBase`** | **where ℤ comes from** — the return loop's own degree, `+1` out, `−1` back, `0` at the weld; invariant under the closure, surjective onto ℤ, and equal to `π₀ˢ(𝕊)` |
| **`TheReturnClosesTheIsometricRegister`** | **where the loop comes from** — the return's own step is the pitch and its closure displaces nothing, so the isometric register is `ℝ ⧸ pitch·ℤ`: compact, the line its cover, the shipped circles it in other units by the weld |
| **`BridgeCompositionIsProduct`** | the bridge **adds**; multiplying is what *reading* does to adding — the product law is a theorem, not a definition |
| **`MutualForcingNoSelfMediation`** | neither register can host the middle of its own pair — **which is why there are two**; mediating the radial pair **forces the phase circle** |
| `PhaseCircleUniversalCover` | ℝ is the unrolled circle; the "modular flow" is sliding along it — no von Neumann apparatus |
| **`TheDeckIsTheDegreeSpectrum`** | the winding count and the return loop's step count are one thing — generator for generator, onto, and separating |
| `PhaseCircleDoubleCoverSqrt` | going halfway round picks up a minus sign — that is the spinor |
| **`TheReturnRetractsToTheWeld`** | a weld is a *fixed locus*, not a residence; the generator is the **return**, whose collapse factor **annihilates** the radial — so the weld is the return's **image**, reached by retraction |

**The loop is forced, by two routes, and neither is the cover module.** `TheReturnClosesTheIsometricRegister`
(the reachable displacements are **exactly** `pitch·ℤ`) and `MutualForcingNoSelfMediation` §2.
`PhaseCircleUniversalCover` builds the cover *over* the loop and should never be cited as though the
loop were unforced. `ClosedScaleGroundIsometry` took the circle as given and is a retraction record,
not a route.

**Two deck presentations, one deck.** "The deck group is ℤ" is two theorems — `zmultiples (1 : ℝ)` in
ℝ, and `zmultiples (pitch·i)` in ℂ — related by a *proved* change of variables
(`pitch_weld : pitch · systole = 2π`), not by identity. **Say which deck presentation you mean.**

**`gapScale` is not absent.** It is `π / log φ`, defined in `YangMillsLambdaScale`, and
`BridgeCompositionIsProduct` *derives* it as `pitch`, the generator of the reading's kernel.

---

## 6. The geometries

`RET/Convergence/`

| module | what it says |
|---|---|
| **`JitterbugHalfSystolePassage`** | twelve points, one knob; demanding equal edges gives `x² = x+1`, so **φ is an answer, not an input** |
| `ConfigurationsAreTheNamedSolids` | count the distances and the solids name themselves; **the degree jump *is* the regularity condition** |
| `ReturnFaceIsTheSymmetrization` | you can only fold two roles into one if there is somewhere they meet |
| `BridgeIsTheSelfDualBody` | a register holds exactly one binary, so there was never a second to match it to |
| **`GoldenThreeRouteConvergence`** | a return, a polytope, a weld: three demands, none mentioning φ, one answer |
| `GeometricClosureCapstone` | the whole cycle as one theorem the kernel rechecks |

**Why this section is the model.** It replaces its own `decide`s with reasons — `flexOp`'s
fixed-point-freeness from the quarter hosting no corner; no-corner-self-dual from `dualOp` fixing
nothing; skeleton-completeness from Principle 3 plus 2-transitivity. And it runs a **caveat-closure
chain**: each module names what it does not derive and the next one closes it, ending with
`CompleteFigureIsTheBridgePrinciple` showing the last question was malformed — the bridge is a
*member* of `{D,B,S,A}`, so it cannot own the set.

---

## 7. Return flow, non-trivial ambient, native closure

`RET/Convergence/`

| module | what it says |
|---|---|
| **`SpectralGPNStrongInstantiation`** | source = sink ⟺ the spectral form ⟺ the line; the conditional `gpnStrong_forces_onLine`, whose antecedent is discharged downstream |
| `WeldTheorem` | source = sink means `1 − σ = σ`, which means `σ = ½` |
| `WeldFixedLocus` | the same, in the collapse's vocabulary |
| **`TheReturnRetractsToTheWeld`** | the antecedent, **discharged** on the return's image |

*Proved, ζ-free (nothing imports Mathlib's `RiemannZeta`):* both capstones reduce to the fixed point
of a reflection about ½. `feScale σ := 1 − σ`, and `gccCollapse s := ⟨½, s.im⟩` has real part ½ by
`rfl`. The antecedent is discharged on generated content directly by `TheRealizationIsTheSpiral`
(`spiral_generated_content_has_no_external_referent`), its two registers supplied by the two cascades.

### ζ, natively, and the one open step

| module | what it says |
|---|---|
| `SelfCoverPrimeIndecomposable` | the indecomposable self-covers of the circle are the primes |
| **`TheLoopsSelfRelationsAreThePrimes`** | their product is `riemannZeta` on `Re s > 1` |
| `TheLoopsHeatTraceIsTheCompletedZeta` | the heat trace's exchange law `heatTrace (1/x) = x^{½} · heatTrace x` (Poisson) |
| **`TheSpectralPoleReadingIsUnique`** | a reading (Mellin where it converges, linear, covariant under the ruler's moves) is unique, exists exactly off `0` and `½`, and reads the covers' trace at `s/2` as `completedRiemannZeta s`; no analytic continuation |
| **`TheReadingsProductSplitsAtTheExchange`** | every zero of the reading is fixed by the exchange ⟺ `RiemannHypothesis` (`isEmpty_unfixedIndex_iff`) |

**RH is open.** These modules restate the whole setting of RH natively, each piece proved equal to its
classical counterpart. The product and the reading meet through Mathlib's `ζ`, not through a native theorem
joining them, and the reading's symmetry under `s ↦ 1 − s` is proved by rewriting to Mathlib's functional
equation. The open step is the last row: the exchange pairs each zero with `1 − ρ̄`, and RH needs each zero
to be fixed by it.

---

## Traps

Each is drawn from a specific error, not invented. NEVER FALL PREY TO THESE:

1. **Reading one layer and inferring the other is absent.** A module honestly deferring its forcing
   upstream is evidence about *that module*, never that the derivation does not exist.
2. **The nominalist criterion.** Judging content by whether a *label* appears rather than by what the
   substrate forces "is the fabricated-limit reflex in the shape of caution."
3. **Declaring absence after a narrow grep.** Re-grep, widen the pattern, and check `git status` —
   a gap can read as open because the module closing it was never committed.
4. **Quoting module A's description of module B.** Scope notes decay; re-check at source. (This
   document's own entries were wrong this way more than once.)
5. **Trusting docstrings.** They are not kernel-checked, so a docstring can carry a claim the module
   never proves — and carry it wrongly for a long time.
6. **Stale prose.**
7. **0-sorry is necessary, not sufficient.** Check for `Prop := True`, `Unit` fields, `Equiv.refl PUnit`,
   `decide` over a hardcoded table, a literal `def` with "characterisation" theorems standing in for
   its derivation, and statements whose name promises more than the type delivers.
8. **Hunting for a decidable proxy in place of a derivation.** A conjunct that compiles is not a
   ground. Ask what the passage *is* before asking what will typecheck.
9. **Citing a resonance that is on the line by definition.** `NativeSelfZetaResonanceClosure`,
   `NativeSelfZetaInfiniteLimit` and `ResonanceHeightFromOrbitLength` put their resonances on the weld by
   definition (`resonance := ρ.re = ½`, `SelfResonant`, `nativeZero := ½ + …`). They say nothing about ζ's
   zeros; never cite them as evidence that ζ's zeros are on the line.
