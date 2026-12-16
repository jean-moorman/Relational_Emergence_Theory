# Numbers from Nothing

## The RET-native derivations of 0, 1, 2, 3, …, the integers, the primes, ½, φ, π and the logarithm

*Relational Emergence Theory — mathematical whitepaper, compiled 2026-12-08 from the Lean substrate
(`lean/RET/`, Lean 4 + Mathlib).*

---

### Abstract

Relational Emergence Theory (RET) derives the structure of existence from one philosophical primitive:
Nothing cannot be characterized privatively, so it is characterized positively, as undifferentiated
relation, which forces self-relation. This paper collects, from RET's kernel-checked Lean substrate, how
the numbers arise inside that derivation. **0 and 1 are the two ends of Nothing's arrow.** **2 is the
arrow's two legs**, and the group on two elements is the return closing. **The integers are the return
loop's degree.** **3, 4, 7 and 8** are the non-identity addresses and carriers of the doubling at depths
two and three, and **depth three is where the doubling breaks**. **Multiplication is the loop relating to
itself, and the primes are its indecomposable self-covers**. **½ is the one depth fixed by exchanging the
arrow's ends.** **i is the mediator that the radial binary cannot host in its own register**, and ℂ is the
initial algebra hosting it. **φ is the least expanding multiplier of the return**, and the golden equation
is the dual of Euler's. **π and log φ are the two rates at which one halving, `a ↦ √(2 + a)`, contracts
its two forced seeds onto the collapsed trace 2**, and the logarithm is the depth those halvings measure.
Every theorem cited is 0-sorry, uses no `native_decide`, and depends only on `propext`,
`Classical.choice` and `Quot.sound`.

---

### How to read this paper

**Citations.** `Module.theorem` names a theorem in `lean/RET/` (Convergence modules unless the path says
otherwise). Statements quoted in code blocks are copied from source.

**Carriers and derivations.** Lean's number systems ℕ, ℤ, ℚ, ℝ, ℂ are Mathlib's; RET does not rebuild
them as types. What the substrate derives is *which* objects of those carriers the self-relation forces,
and *why*: maps from native constructions onto them, uniqueness theorems ("any reading satisfying the
native demands is this one"), minimality theorems ("the least object with this property is this one"),
and obstructions ("this register cannot host its own mediator"). Each section says which of these a
result is.

**Convergent shadows.** Where a native object is proved equal to a classical one — `π`, `Real.log`,
`riemannZeta` — the classical object is called its *convergent shadow*. The native object is the content;
the shadow is one route onto it (RET's Principle 4: targets are route-independent). Shadows are always
proved in a separate step and are never inputs to the native construction.

---

## 1. The primitive

**Q1, the impossibility of absence.** To predicate absence of Nothing is to attribute a property to it,
making it something. The only primitive is this Predication thesis; GPN-strong — Nothing bears no
distinguishing structure — is derived from it (`Philosophy/Q1ImpossibilityOfAbsence.GPNStrong_of_Predication`,
typed form `Q1ImpossibilityOfAbsenceTyped.GPNStrong_typed`).

**Q2, undifferentiated.** A carrier bearing no distinguishing structure is a subsingleton
(`Q2Undifferentiated.Q2_no_DS_implies_Undifferentiated`).

**Q3, self-relation.** On an undifferentiated carrier every self-map is the identity
(`Q3SelfRelation.Q3_self_relation_is_identity`): there is exactly one way to relate to oneself.

**Nothing is an arrow.** Nothing is the arrow from the initial object to the terminal one,
`Source → Sink` with `Source := PEmpty`, `Sink := PUnit` (`PriorityFromInitiality`). It is inhabited and
unique (`nothing_unique : Unique Nothing`), its one self-relation is the identity, and "prior to" is a
map one way and none back (`source_prior_of_inhabited`).

**The two conceptions are the two ends.** The privative conception of Nothing is exactly emptiness, and
the source satisfies it; the positive conception — inhabited and undifferentiated — is equivalent to the
sink (`Q1ImpossibilityOfAbsencePositive.the_two_conceptions_are_the_arrows_two_ends`):

```lean
theorem the_two_conceptions_are_the_arrows_two_ends :
    (∀ α : Type u, Predication α) ∧
    (∀ α : Type u, Privation α ↔ (α → False)) ∧
    (Privation Source.{u} ∧ ¬ PositivelyCharacterized Source.{u}) ∧
    (∀ α : Type u, PositiveNothing α ↔ Nonempty α ∧ Subsingleton α) ∧ …
```

Everything numerical below is read off this arrow.

---

## 2. Zero and one: the arrow's two ends

* **0 is the source's degree**: `MinimalityIsTheArrowsTwoEnds.source_degree : Fintype.card Source = 0`.
  The source is the privative end — the conception Q1 refutes.
* **1 is the sink's degree**: `sink_degree : Fintype.card Sink = 1`. The sink is the positive end, and every
  positive Nothing is equivalent to it (`positive_nothing_is_the_sink`).

Both numbers recur at every later stratum as the same two ends:

| stratum | 0 | 1 |
|---|---|---|
| return loop | the bedrock's degree, `GPNStrongIntegerBase.degree_irc` | one forward step, `degree_fwd : degree (fwd L x) = degree x + 1` |
| cells of a relating | the closures' degree: `TheTotalsZeroIsTheClosure.zero_is_the_closures_degree : cellDegree c = 0 ↔ c = ambientCell ∨ c = bridgeCell` | a leg's degree (`a_leg_does_not_close`) |
| reading | — | the bedrock reads one: `F1IsTheSphereBaseNatively.bedrock_channel_is_one` |
| depth ruler | the ruler's source end (`TheLegsForceTheDoubling.ruler_ends_are_the_arrows_ends`) | the ruler's sink end |

Zero is therefore not "nothing": it is the degree of what closes — the composite that returns where it
started — and reversal fixes exactly the degree-zero cells
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.rev_fixed_iff_degree_zero`). One is the sink's single
inhabitant, the bedrock every reading starts from.

---

## 3. Two: the legs, the binary, the return

### 3.1 The legs

A map out of a type exists at every target exactly when the type is empty; a map into it exists from every
source exactly when it is inhabited (`TheTwoLegsAreTheMinimalBinary.out_automatic_iff_isEmpty`,
`in_automatic_iff_nonempty`). Of the arrow's four (end, direction) pairs exactly two are automatic — out of
the source and into the sink (`automatic_iff`) — and they are the **two legs**: the forward leg and the
return leg (`leg_bijective_onto_automatic`). They compose to Nothing's arrow. The return is not absent
anywhere; it comes after the advance because the arrow points source → sink.

### 3.2 The degree is computed, not supplied

The degrees Move 5 excludes are exactly the arrow's two ends (`trivial_degree_iff_is_an_end :
Fintype.card α ≤ 1 ↔ IsAnEnd α`), so the first admissible degree is the sink's plus the least step
(`two_is_the_sink_plus_the_step : Fintype.card Sink + 1 = 2`). Minimality, stated as "least carrier
separating the legs", is equivalent to cardinality two (`minimalSeparating_iff_card_two`), and the
headline capstone takes minimality and *returns* the group:

```lean
theorem nothing_forces_z2 {G : Type u} [Group G] [Fintype G]
    (h_minimal : MinimalSeparating G) : Nonempty (G ≃* Multiplicative (ZMod 2))
```

### 3.3 The group law is the return closing

No classification of prime-order groups is used. In any group an idempotent is the identity, so the
non-identity element of a two-element group cannot fix itself, and its square is the identity — the
return closing (`Philosophy/TheMinimalGroupLawIsTheReturn.the_minimal_group_law_is_the_return`).

### 3.4 Convergent routes to 2

* **Least separating carrier** and **carrier hosting only the legs** force each other
  (`the_two_minimalities_are_one`).
* **Traversal**: no leg follows itself, so a traversal of the legs closes exactly at even length
  (`TheLegsForceTheDoubling.traversal_closes_iff_even`), and the minimal closing traversal is two legs.
* **Orientation**: a reinforcing return has length at least two
  (`OrientationBinaryAndSystoleDoubling.minimal_closing_return`).
* **The units of ℤ**: Move 5's own forcing gives `ℤˣ ≃* ℤ/2`, uniquely
  (`MinimalBinaryIsTheOrientationCharacter.move5_forces_the_orientation_group`, `orientation_iso_unique`),
  and its identity is the element acting reinforcingly (`the_identity_unit_acts_reinforcingly`).
* **Reordering**: the sign of the transposition is the half-return's orientation
  (`TheReorderSignIsTheOrientationCharacter.the_transposition_is_the_half_return`).

**The two modes of the binary.** The reinforcing mode is the identity (Q3); the non-reinforcing mode is
the half-turn, `−1`. Both appear wherever the binary does: as `±1` units, as the orientation character
`orient k = (−1)ᵏ` (`orient_eq_neg_one_pow`), and on the phase circle as `e^{iπ}` (§10).

---

## 4. The integers: the return loop's degree

The two legs generate a loop. A cascade term is built from the bedrock by forward and return steps
(`GenC`: `irc | raw | fwd L | ret L`), and the return relation identifies `fwd L (ret L x)` with `x`. The **degree** counts `+1` for each forward step and `−1` for each return:

```lean
def degree : GenC α → ℤ | .irc => 0 | .raw _ => 0 | .fwd _ x => degree x + 1 | .ret _ x => degree x - 1
theorem degree_respects {a b : GenC α} (h : ReturnRel a b) : degree a = degree b
theorem degree_surjective : Function.Surjective (degree : GenC α → ℤ)
```

The degree is invariant under the closure and reaches every integer (`GPNStrongIntegerBase`); the
spectrum of degrees is all of ℤ (`StemsAreTheReturnDegree.degreeSpectrumEquivInt`). Negatives are return
steps; zero is the closure (§2).

**The same count, read in every register.**

* **The deck**: the winding count and the return loop's step count are one thing, generator for
  generator (`TheDeckIsTheDegreeSpectrum.the_deck_is_the_degree_spectrum`).
* **The isometric register**: a forward step displaces the closure coordinate by exactly the pitch, the
  closure displaces it by nothing, and the reachable displacements are exactly `pitch·ℤ`
  (`TheReturnClosesTheIsometricRegister.range_isoCoord_eq_lattice`). So the register is
  `ℝ ⧸ pitch·ℤ` — compact, with the line as its cover. **The circle is the return's own quotient.**
* **The phase circle**: its fibre is generated by the cascade's degrees and its closing period is one
  forward step (`PhaseCircleIsTheReturnLoop`).
* **Self-maps**: an additive self-map of ℤ is multiplication by its value at one
  (`TheDeckIsTheDegreeSpectrum.base_endomorphism_is_multiplication`).

**Succession.** Each completed passage carries exactly one rung and rebases
(`TheLegsForceTheDoubling.completion_carries_and_rebases`); the sink end of rung `n` is the bedrock of rung
`n + 1` (`TheThreeLivesWithinTheRung.the_sink_end_is_the_next_bedrock`); and a count of steps from zero
incrementing by one is the index (`BreakDepthIsTheReturnCount.unit_increment_count_is_the_index`).

---

## 5. Three: three distinct threes

The substrate produces three different 3s and proves they are different objects.

**(a) The trinary, 2² − 1.** A relating has two ends, each at Nothing or within: the binary taken at both
ends gives four cells `Bool × Bool` — Nothing's arrow, the two legs, and the within closure. The ambient
cell is Nothing's arrow, whose action is the identity — the reinforcing component — so the positions are
the remaining three:

```lean
theorem positions_card : Fintype.card {c : Cell // c ≠ ambientCell} = 2 ^ 2 - 1
```

(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`; the same law in
`OneReinforcingComponentAtTwoStrata.trinary_card_is_two_pow_two_minus_one`.) The three positions are the
pure source D, the mediator B and the pure sink S, with scopes lossy, finite-exact and limit-only
(`ScopeIsIndexedByTheVertex`); reversal swaps the poles and fixes only the bridge
(`DualScopeIsTheRegisterExchange`).

**(b) The minimal hyperbolic trace, 2 + 1.** A radial pair `{λ, λ⁻¹}` is genuinely two exactly when its
trace exceeds the trace of the collapsed pair `{1, 1}`, which is 2; the least integer trace past that
boundary is 3, and it is the full return's (`RadialBinaryCollapseIsTheTraceBoundary`):

```lean
theorem genuinelyTwo_iff_exceeds_boundary {lam : ℝ} (h : 0 < lam) : GenuinelyTwo lam ↔ 2 < traceOf lam
theorem phiSq_trace_is_three : traceOf (phi ^ 2) = 3
```

**(c) The depth of the break, 3.** Doubling an algebra adjoins one bit; the doubling stays associative
through depth two and its associator first fails at depth three, so the break's depth is a count squeezed
to three between a floor and a cap that the break itself produces
(`BreakDepthIsTheReturnCount.break_depth_is_the_return_count`; §8).

**They are not one object.** The cardinality scheme `2ᵏ − 1` and the boundary scheme `2 + (k − 1)`
diverge at one bit and at three bits (`schemes_diverge_at_one_bit`, `schemes_diverge_at_three_bits`).

---

## 6. Four: the cells, and the addresses of one doubling

The four cells `Bool × Bool` are the binary at the two ends of a relating
(`TheTrinaryIsTheMinimalBinaryAtTheTwoEnds.the_four_cells`), and the architecture's vertices D, B, S, A
biject onto them (`ends_bijective`). The same four, read as the addresses of two doublings, are the
quaternion basis: the null address is the real unit, the single-bit addresses are the two shipped units,
and the composite address is their product (`TrinaryIsTheDepthTwoBitAddress.addrOf_injective`,
`null_address_is_the_real_unit`, `addrOf_single_bits_are_the_shipped_units`,
`composite_address_is_the_product`).

---

## 7. Five and seven

### 7.1 The septet, 2³ − 1

The non-empty subsets of the trinary are the septet, and the empty subset is its unique reinforcing
element — the same law as the trinary one stratum down:

```lean
theorem septet_by_the_same_law : Fintype.card ElemOp = Fintype.card (Finset TrinaryVertex) - 1
```

(`OneReinforcingComponentAtTwoStrata`.) The non-identity address counts at doubling depths 1, 2, 3 are
`1, 3, 7` (`TrinaryIsTheDepthTwoBitAddress.the_position_cascade`): one reinforcing element at each stratum.

### 7.2 The passage of the seven couplings

The CA-0 couplings — intrinsic recursion (IRC), global collapse (GCC), granular, phase, internal,
cross-view, integration — carry a **forced order**. Each of six steps is a theorem: the bedrock is
instantiated at differentiated loci, so a collapse is forced; a section presupposes its retraction; the
two legs' exchange forces its mediator; internal self-relation is empty until the view bears structure;
a cross-view pair is degenerate on a carrier bearing no distinction; and the return follows the entire
forward leg. Any ordering of the seven positions bounded by seven and respecting those steps is the
canonical one:

```lean
theorem unique_linearization (r : Coupling → ℕ)
    (hbound : ∀ c, r c < 7) (hmono : ∀ p c, Prec p c → r p < r c) : r = rank
```

with each chain edge necessary and the order unchanged by any extension of the forcing relation
(`CanonicalCouplingOrder.each_chain_edge_is_necessary`, `completeness_is_immaterial`). At each stage
exactly one coupling becomes available (`exactly_one_becomes_available`).

### 7.3 The window of five

Reading the passage's two position bits gives the meta-trinary: IRC is lossy (the discrete pole),
integration is limit-only (the spectral pole), and the five positions between carry the bridge scope
(`CanonicalCouplingOrder.the_meta_trinary`, `window_card : window.card = 5`). Reversal fixes the window
and swaps the poles (`reversal_fixes_the_window`, `reversal_swaps_the_poles`).

### 7.4 Three sevens

The septet, the seven couplings, and the seven individuation types
(`Neuro/IndividuationTypesAreSeven.types_card`) are proved not to be one structure: there is no
arity-preserving bijection from the couplings to the septet
(`ElementaryOperationsAreTheTrinarySubsets.no_arity_preserving_bijection`), and the individuation types'
partition crosses the couplings' (`IndividuationTypesAreSeven.partitions_cross`).

---

## 8. Eight and the cap of the doubling

Each doubling adjoins one bit, so depth `k` carries `2ᵏ` addresses
(`BreakDepthIsTheReturnCount.card_address : Fintype.card (Address n) = doublingDim n`): 2, 4, 8.

**The product is forced.** On `HH = CD CC` and `OO = CD HH`, a product that is additive and unital,
multiplies the old half as before, makes the new half the copy, squares the new unit to the half-turn,
reverses what crosses the new unit, and keeps the pairwise floor is the doubling product, and the
doubling product meets these demands (`TheDoublingProductIsForced.the_doubling_product_is_forced`):

```lean
theorem the_product_is_forced_OO (mul : OO → OO → OO) (hd : Demands oneHH mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) : ∀ x y, mul x y = x * y
```

A second route reaches the same product. A passage composed with its reversal lands at the ambient,
is a reading, and takes the new unit composed with its reversal to the unit. From these the
reversal-crossing and both floors are derived, the half-turn follows from the lift because the reversal
negates the new unit, and the two sets of demands are equivalent
(`TheDoublingProductIsForcedByItsNormReading.the_doubling_product_is_forced_by_its_norm_reading`,
`norm_iff_floor_HH`, `norm_iff_floor_OO`). Each demand is load-bearing: the central product drops only
the reversal, the split doubling drops only the lift, and integer tables meet every demand but the floor.

**The break.** On `OO` any two elements associate, but three need not: `associator e₁ e₂ eL ≠ 0`
(`CayleyDicksonZeroDivisorCap`), and the next doubling's floor defect is that associator
(`TheBreakIsWhatTheNextDoublingLoses`).

**The cap, for every product.** On the sedenions `SS = CD OO`, no product meets the demands with both
floors. At the break's own triple, `x = ⟨e₁, e₂⟩`, `y = ⟨eL, 0⟩`, the floor's defect is
`−⟨0, associator e₁ e₂ eL⟩`, so keeping the floor forces the octonions to associate, against the break
(`TheDoublingCannotKeepTheFloorPastTheBreak.the_floor_defect_is_the_old_associator`,
`the_kept_floor_forces_the_old_level_to_associate`, `the_floor_cannot_be_kept_past_the_break`):

```lean
theorem the_floor_cannot_be_kept_past_the_break (mul : SS → SS → SS) (hd : Demands oneOO mul)
    (hl : LeftFloor mul) (hr : RightFloor mul) : False
```

The norm demands pin the passage composed with its reversal as the sum of squares there too, so no
sedenion product's passage composed with its reversal is a reading (`no_norm_reading_past_the_break`).
The doubling's own sedenion product also has a zero divisor (`CayleyDicksonZeroDivisorCap`).

---

## 9. The larger counts: 12, 22, 24

* **12.** The points of the ambient's figure are the three doubling steps, each signed by the two legs,
  with one step absent: `TheAmbientIsForcedByItsEquilibriumAndItsWeld.card_point : Fintype.card Point = 12`.
  The jitterbug's twelve-point family is this figure in coordinates, and demanding equal edges there
  forces `φ` (§12).
* **22.** The coupling edges forced by the relatings — 13 loops (cells with both end values available),
  6 drives (three positions times the return cascade's two self-relations) and 3 within-steps —
  number 22 (`TheCouplingEdgesAreForcedByTheRelatings.derivedEdge_card`, `loop_card`), and they match the
  shipped CA-0 table pair by pair (`pair_counts_agree`, `class_counts_agree`).
* **24.** The transitions forced on the signed steps generate a group of exactly 24 rotations
  (`TheTransitionsGenerateTheTwentyFourRotations.card_generated : Nat.card generated = 24`,
  `the_transitions_generate_the_rotations`).

The Hopf cardinalities 2, 24, 240 are also computed as Bernoulli denominators by
`HopfCardinalityFromBernoulli.hopfCard` (`hopfCard_nu : hopfCard 2 = 24`, `hopfCard_sigma : hopfCard 3 = 240`),
where `hopfCard` is defined by Adams' formula `den(B_{2^{k−1}} / 2^k)`. That the rotation 24 and the
Bernoulli 24 are one count is not a theorem of the substrate.

---

## 10. Arithmetic: addition, multiplication, the primes

### 10.1 Addition is the bridge; multiplication is what reading does to it

The bridge composes by **adding** coordinates along the closure. A reading carries the bridge's identity
to the unit and its composition to a product, so the reading of a finite composite is the finite product
of the readings — the product law is a theorem about the reading, not a definition
(`Foundations/GroundedRoutes/Correspondences/BridgeCompositionIsProduct.read_sum`).

### 10.2 Multiplication is the loop relating to itself

A self-map of the loop that carries the lattice to itself is multiplication by an integer:

```lean
theorem the_loops_self_relation_is_multiplication (f : ℝ →+ ℝ)
    (hpres : ∀ z, IsLatticePoint₁ 1 z → IsLatticePoint₁ 1 (f z)) :
    ∃ a : ℤ, ∀ n : ℤ, f (n : ℝ) = (a : ℝ) * n
```

and such self-relations compose by multiplying their integers
(`TheLoopsSelfRelationsAreThePrimes.self_relations_compose_by_multiplication`). So the loop's
self-relations are the self-covers `θ ↦ n·θ` of the phase circle.

### 10.3 The primes are the indecomposable self-covers

A self-cover is **indecomposable** when it is not the composite of two non-trivial self-covers. These are
exactly the primes:

```lean
def Indecomposable (n : ℕ) : Prop := 2 ≤ n ∧ ∀ a b : ℕ, frob n = (frob a).comp (frob b) → a = 1 ∨ b = 1
theorem indecomposable_iff_prime (n : ℕ) : Indecomposable n ↔ Nat.Prime n
```

(`SelfCoverPrimeIndecomposable`, re-exported in `TheLoopsSelfRelationsAreThePrimes`.) The seed of both
families is one doubling: the self-cover `frob 2`'s deck sign is the half-return's orientation
(`the_two_twos_are_one_doubling`).

### 10.4 ζ as the convergent shadow

Each indecomposable self-cover is measured by the ruler that measures the systole, and the product over
them is the Riemann zeta function:

```lean
theorem zeta_is_the_product_over_the_indecomposable_self_covers {s : ℂ} (hs : 1 < s.re) :
    ∏' p : {n : ℕ // Indecomposable n},
      (1 - Complex.exp (-(s * (lengthOf ((p : ℕ) : ℝ) : ℂ))))⁻¹ = riemannZeta s
```

The Euler product is the self-relation's own dynamical zeta over its indecomposable channels.

---

## 11. The continuum, ½, i and ℂ

### 11.1 No register hosts its own mediator

A multiplicative pair `{a, b}` has its own exchange `x ↦ ab/x`, an involution, and its fixed point — the
mediator — is the `x` with `x² = ab` (`MutualForcingNoSelfMediation.pairExchange_fixed_iff`). An exchange
that fixes nothing admits no return face at all (`ReturnFaceIsTheSymmetrization.no_returnFace_of_fixedPointFree`),
so a pair whose register lacks its mediator cannot be reconciled there. Neither of the two registers hosts
its own:

* **the radial pair** `{φ, ψ}` has product `−1`, and no element of any ordered field squares to `−1`
  (`no_real_radial_mediator`; `RegisterArithmeticIsDerivedNotRead.no_mediator_in_any_ordered_field`).
  Its mediator is `i`, the quarter-turn, whose square is the half-turn: **mediating the radial binary
  forces the phase circle** (`radial_mediator_in_phase`, `radial_mediator_is_quarter_turn`,
  `quarter_sq_is_half_turn`);
* **the isometric pair** `{1, φ}` has product `φ`, and no ratio of counts squares to it
  (`no_rational_isometric_mediator`; `RegisterArithmeticIsDerivedNotRead.no_ratio_of_counts_mediates`).
  Its mediator is `√φ = scaleAddress(¼)`, the quarter-systole, off the presentation lattice
  (`isometric_mediator_is_quarter_systole`, `quarter_off_presentation_lattice`).

### 11.2 ℂ is the initial algebra hosting the mediator

For any ℝ-algebra containing an element whose square is the radial pair's product, there is exactly one
algebra map from ℂ sending `i` to it; ℂ has exactly two mediators, and its only symmetries exchange them:

```lean
theorem the_arena_is_initial (A : Type*) [Ring A] [Algebra ℝ A] (m : A)
    (hm : m * m = algebraMap ℝ A (phi * psi)) : ∃! f : ℂ →ₐ[ℝ] A, f I = m
```

(`TheArenaIsTheRadialRegisterWithItsMediator`, with `exactly_two_mediators`,
`the_symmetries_are_the_mediator_exchange`, and `the_mediator_squared_is_the_radial_sign : I^2 = phi*psi ∧ I^2 = det Mφ`.)

### 11.3 The continuum is the limit of the halvings

The mediator of two scales is the scale at the midpoint depth, the fixed point of their exchange
(`TheRadialRegisterIsTheLimitOfTheHalvings.the_mediator_is_the_midpoint`). Reading a depth by which of the
`2ⁿ` sub-legs per rung it lies in, **no stage determines a depth, the whole tower does**, dyadic content
is pinned at a finite stage, and content pinned at no stage exists (`no_stage_determines`,
`the_whole_tower_determines`, `dyadic_content_is_pinned`, `limit_only_content_exists`). This is the
limit-only scope of the spectral pole, on the halving tower.

### 11.4 ½ is the weld of the arrow's ends

An exchange of the arrow's two ends (degrees 0 and 1, §2) that privileges no depth is forced to be
`σ ↦ 1 − σ`, and its only fixed depth is ½ — on the dyadic ruler with no continuity assumed, and on the
whole ruler with continuity derived from the passage's direction:

```lean
theorem the_weld_is_forced {e : ℝ → ℝ} (h : DyadicEndsExchange e) :
    IsDyadic (1 / 2) ∧ e (1 / 2) = 1 / 2 ∧ ∀ x : ℝ, IsDyadic x → (e x = x ↔ x = 1 / 2)
theorem the_exchange_is_forced {e : ℝ → ℝ} (h : RulerEndsExchange e) (x : ℝ) : e x = 1 - x
```

(`TheEndsExchangeIsForcedOnTheDyadicRuler`, `TheEndsExchangeIsForcedOnTheRuler`.) Each hypothesis is shown
load-bearing: swapping the ends alone does not force the exchange, and fixing one end alone does not
(`ends_swap_alone_does_not_force`, `one_end_alone_does_not_force`). The weld appears at the first halving
and at no integer (`no_integer_weld`). On a rung, the ambient cell is the whole rung `[0, 1]`, the legs are
its halves, and the bridge is the weld `{½}` (`TheThreeLivesWithinTheRung`).

---

## 12. The golden family: φ, ψ, √5, φ², √φ

### 12.1 φ is the least expanding multiplier of the return

The return acts on the two-register arena with integer trace `t` and orientation `d = ±1`. In the
orientation-reversing sector a trace of zero gives multiplier exactly 1 — an involution, no expansion
(`EulerFormulaReturnAndDiscriminant.trace_zero_not_generative`) — so an expanding element has trace at
least one, and then:

```lean
theorem gl2z_minimal_generative_multiplier (lam : ℝ) (t d : ℤ) (hd : d = 1 ∨ d = -1)
    (hlam : 1 < lam) (hchar : lam ^ 2 - (t : ℝ) * lam + (d : ℝ) = 0) : phi ≤ lam
```

attained at the half-return `(t, d) = (1, −1)` (`GLTwoZMinimalGenerativeMultiplier`,
`phi_attained_at_halfReturn`). In the orientation-preserving sector the minimum is `φ²`
(`reciprocal_sector_ge_phiSq`), the half-return squared.

### 12.2 Demands that do not mention φ

The golden condition `x² = x + 1` has the unique positive root `φ`
(`GoldenThreeRouteConvergence.golden_unique_positive_root`), and demands that do not mention φ land on it:

* **the return**: the half-return's expanding eigenvalue (`routeA_eigenvalue_is_phi`);
* **the polytope**: in the jitterbug's twelve-point family, demanding all edges equal forces `t = φ`,
  while the equilibrium condition forces `t = 1` (`JitterbugHalfSystolePassage.allEdgesEqual_iff_phi`,
  `equilibrium_iff`); the two configurations are exactly one half-systole apart;

and, in the arena, `φ` is the larger root of the least generative discriminant (§12.3).

### 12.3 The half-return's trace and determinant

The half-return's branches sum to the terminal 1 and multiply to the half-turn:
`phi + psi = 1 ∧ phi * psi = -1` (`halfReturn_trace_det_is_identity_halfTurn`). The half-turn is what makes
the return generative: with orientation `+1` at trace 1 the discriminant is `1 − 4 = −3` — a pure rotation,
no generation — and with orientation `−1` it is `1 + 4 = 5`, with real branches
(`discriminant_without_halfTurn`, `discriminant_with_halfTurn`). So

* **√5 is the branch separation** `φ − ψ` (`sqrt5_is_branch_separation`), and **5 is the least
  discriminant of any generative element**, attained exactly at the half-return and its square
  (`MinimalGenerativeDiscriminantIsFive.minimal_generative_discriminant_is_five`);
* squaring `(trace, det) = (1, −1)` gives `(3, 1)` — the full return's trace three and determinant one
  (`trace_three_from_halfTurn`, `det_one_from_halfTurn`), with the same discriminant 5.

### 12.4 The dual-Euler ladder

Each register's binary generates the *other* register's closure quanta as its symmetric functions
(`MutualForcingNoSelfMediation.euler_sum_product`, `dual_euler_sum`):

| pair | sum → full quantum | product → half quantum | mediator → quarter quantum |
|---|---|---|---|
| radial `{φ, ψ}` | `φ + ψ = 1` (the full turn's character) | `φψ = −1 = e^{iπ}` | `i = e^{iπ/2}` |
| isometric `{1, φ}` | `1 + φ = φ²` (the full rung: the golden equation) | `1·φ = φ` (the half rung) | `√φ = scaleAddress(¼)` |

The golden equation is the isometric dual of Euler's identity.

### 12.5 The ruler

The forced radial reading is the scale address `s ↦ (φ²)ˢ`: any positive reading of depth that carries
composition of advances to products, reads deeper as no smaller, and reads one rung as `φ²` is it —
monotonicity replaces continuity (`TheRadialRegisterIsTheLimitOfTheHalvings.the_radial_reading_is_forced`).
The half-return is the square root of the full return, at half its radial reach: depth ½ reads `φ`, depth 1
reads `φ²` (`TheHalfReturnIsTheSquareRootOfTheFullReturn`).

---

## 13. π, the logarithm, and the pitch

### 13.1 The turn is forced before any number is attached to it

A reading of the isometric register (§4) is a `WindingReading p χ`
(`TheSpiralReadingIsForced`):

```lean
structure WindingReading (p : ℝ) (χ : ℝ → ℂ) : Prop where
  identity : χ 0 = 1
  compose : ∀ a b : ℝ, χ (a + b) = χ a * χ b
  isometric : ∀ θ : ℝ, ‖χ θ‖ = 1
  identifies_the_returns_reach : ∀ θ : ℝ, χ θ = 1 ↔ ∃ n : ℤ, θ = n * p
  forward_side : ∀ θ : ℝ, 0 ≤ θ → θ ≤ p / 2 → 0 ≤ (χ θ).im
```

No `π` appears in it. From these clauses alone **the half-step is the half-turn**, `χ (p/2) = −1`: one leg
lands on the binary's non-reinforcing value (`the_half_step_is_the_half_turn`); the halvings are forced
(`the_halvings_agree`); and any two winding readings are equal, with no continuity premise
(`winding_readings_are_equal`).

### 13.2 One halving, two seeds

Halving the depth acts on a trace — a multiplier read with its mirror — as one map
(`TheHalvingTowersReadTheHalfTurnAndTheRung`):

> **`halve a = √(2 + a)`**, fixing `2 = 1 + 1⁻¹` and nothing else at or above `−2` (`halve_fixed_iff`).

It has two forced seeds:

* the **turning tower**, from `t₀ = −2`, the trace `χ(p/2) + χ(p/2)⁻¹` of the forced half-step
  (`the_turning_seed_is_the_half_step`);
* the **rung tower**, from `r₀ = 3 = φ² + φ⁻²`, the trace of the full return `Mφ²`
  (`the_rung_seed_is_the_full_return`).

| stage | turning tower | rung tower |
|---|---|---|
| 0 | −2 (the half-turn) | 3 (the full return) |
| 1 | 0 (the mediator `i`) | √5 (the branch separation) |
| 2 | √2 | √(2 + √5) |
| ⋮ | ↑ 2 | ↓ 2 |

The turning tower rises to the collapsed trace 2 (the elliptic side), the rung tower falls to it (the
hyperbolic side) (`turnTrace_tendsto_two`, `rungTrace_tendsto_two`). The full turn's trace `1 + 1⁻¹` is the
fixed point 2 itself, so the turning tower starts from one leg; the rung tower starts from the full return.

### 13.3 The two depths

The rates at which the towers contract onto 2 are the depth of the half-turn and the depth of the rung,
each squeezed from both sides:

* `turnDepth := ⨆ₖ 2ᵏ√(2 − tₖ)`: the chords rise, the outer bounds `2·turnChord(k+1)/t_{k+2}` fall, and the
  depth lies between them (`turnChord_le_turnDepth`, `turnDepth_le_turnOuter`);
  `4ᵏ(2 − tₖ) → turnDepth²` (`turn_contraction`);
* `rungDepth := ⨅ₖ 2ᵏ√(rₖ − 2)`: the chords fall, the inner bounds `2·rungChord k/r_{k+1}` rise
  (`rungInner_le_rungDepth`); `4ᵏ(rₖ − 2) → rungDepth²` (`rung_contraction`).

The ratio of the two towers' distances from the collapse, at equal halving depth, is the pitch:
`2·√((2 − tₖ)/(rₖ − 2)) → nativePitch := 2·turnDepth/rungDepth` (`the_towers_ratio_is_the_pitch`), and
`nativePitch · rungDepth = 2·turnDepth` (`nativePitch_weld`): the two registers' quanta close the turn.

### 13.4 The closed forms

Each chord is the next chord times half the trace two stages on
(`TheHalvingTowersAreProductsAndPinTheDigits.turnChord_eq_next`, `rungChord_eq_next`), and every partial
product is exact: `turnProduct n * turnChord n = 2`, `rungProduct n * rungChord n = 1`. Hence

* **`∏_{j≥0} t_{j+2}/2 = 2/turnDepth`** — `(√2/2)·(√(2+√2)/2)·(√(2+√(2+√2))/2)⋯`, Viète's product
  (`the_turning_product`);
* **`∏_{j≥0} r_{j+2}/2 = 1/rungDepth`** — `(√(2+√5)/2)·⋯` (`the_rung_product`);
* **`4·∏_{j≥0} r_{j+2}/t_{j+2} = nativePitch`** (`the_pitch_product`): the pitch is four times the
  stage-by-stage ratio of the rung tower to the turning tower.

### 13.5 The digits

Rational interval chains through the towers — each step a kernel `norm_num` check that a rational squared
lies below or above two plus the previous bound — give, at stage twelve:

* `3.1415925 < turnDepth < 3.1415927` (`turnDepth_digits`);
* `0.9624236 < rungDepth < 0.9624237` (`rungDepth_digits`);
* `6.528502 < nativePitch < 6.528503` (`nativePitch_digits`).

Each further stage narrows the gap about fourfold.

### 13.6 The logarithm

The depth address is primary: the bridge adds, and multiplying is what reading does to adding (§10.1).
The square root halves the depth (`TheHalfReturnIsTheSquareRootOfTheFullReturn.the_square_root_halves_the_depth`),
and the mediator of two scales sits at the midpoint depth (§11.3). So the native logarithm is the depth
read by halvings — the **Briggs logarithm**, the limit of `2ᵏ(fsqrt^[k] z − 1)`, where the forward-branch
square root `fsqrt` is defined from the norm alone, is a square root (`fsqrt_mul_self`), and on the closed
upper half-plane is the only square root in the closed first quadrant (`fsqrt_unique`):

* the half-turn: `Log(−1) = turnDepth · i` (`briggs_reads_the_half_turn`);
* the full return: `Log(φ²) = rungDepth` (`briggs_reads_the_full_return`);
* the outward leg: `Log(−φ) = rungDepth/2 + turnDepth · i` (`briggs_reads_the_outward_leg`).

The first forward root of the outward leg is `i · scaleAddress(¼)` — **half a leg is the quarter-turn times
the quarter-systole**, the two registers' mediators at once (`the_half_leg_is_the_two_mediators`).

**π is the depth of the half-turn; log φ is the depth of the half-return; the outward leg carries both.**

### 13.7 The convergent shadows

* `turnDepth = π` (`turnDepth_eq_pi`): Mathlib's polygon bounds `Real.pi_gt_sqrtTwoAddSeries` /
  `pi_lt_sqrtTwoAddSeries` bracket the turning chords, whose series is the turning tower shifted by one
  (`turnTrace_succ_eq_series`);
* `rungDepth = systole = 2 log φ` (`rungDepth_eq_systole`, via `rungRoot k = exp(systole/2ᵏ)`);
* `nativePitch = pitch = π / log φ` (`nativePitch_eq_pitch`); the shipped `BridgeCompositionIsProduct.pitch`
  names the towers as its primary native source;
* the Briggs logarithm agrees with `Complex.log` at `−1` and at `φ²` (`briggs_agrees_with_complex_log`),
  so `Log(−1) = iπ`, `Log(φ²) = 2 log φ`, and `Log(−φ) = log φ + iπ`
  (`the_outward_leg_reads_log_phi_and_pi`) — the shipped half closure `exp(log φ + πi) = −φ`
  (`EulerFormulaReturnAndDiscriminant.half_closure`);
* Viète's product tends to `2/π` (`viete_product`), and `0.4812118 < log φ < 0.4812119`
  (`pi_and_log_phi_from_the_towers`).

---

## 14. e and the exponential

**The form is forced.** A positive reading of depth that carries composition to products and reads
deeper as no smaller is exponential: `R s = scaleAddress s = (φ²)ˢ`, with continuity derived from
monotonicity rather than assumed (`TheRadialRegisterIsTheLimitOfTheHalvings.the_radial_reading_is_forced`,
`logHom_continuous`). On the isometric axis the winding is forced by the halvings with no continuity at all
(§13.1), and the two together are the spiral reading of the whole closure coordinate
(`TheSpiralReadingIsForced.the_spiral_reading_is_forced`). The one-rung value `φ²` is load-bearing: the
reading `s ↦ scaleAddress (2s)` satisfies every other clause and reads one rung as `φ⁴`
(`the_rung_value_is_load_bearing`).

**The base is the rung.** The forced ruler's base is `φ²` per rung; no other base is privileged by the
structure. The return multiplier is one exponential whose real slot carries generation and whose imaginary
slot carries closure (`EulerFormulaReturnAndDiscriminant.returnMultiplier`), with three evaluations: the
full closure `φ²`, the half closure `−φ`, and — with the generative slot emptied — Euler's identity
`e^{iπ} + 1 = 0` (`full_closure`, `half_closure`, `euler_identity`).

**e is the scale of unit depth.** Every positive scale x has a Briggs depth, squeezed between its falling
outer root stages `2ᵏ(x^{1/2ᵏ} − 1)` and its rising inner stages `2ᵏ(1 − x^{−1/2ᵏ})`; the Briggs logarithm reads
it there (`EIsTheScaleOfUnitDepth.tendsto_outer`, `inner_le_depth`, `briggs_reads_every_positive_scale`).
Depth adds over products and is strictly increasing (`depth_mul`, `depth_strictMono`). The bedrock's least
step at depth k, doubled k times, `(1 + 2⁻ᵏ)^(2ᵏ)`, rises to `eNative`, whose depth is one, and no other
positive scale has depth one (`depth_eNative`, `depth_eq_one_iff`). At stage twenty-one,
`2.71828 < eNative < 2.71829` (`eNative_digits`). The rung depth is the depth of the full return's
multiplier: `depth(φ²) = rungDepth`, `depth(φ) = rungDepth/2` (`depth_phi_sq_is_the_rung_depth`). Shadows:
`depth = Real.log`, `eNative = exp 1` (`depth_eq_log`, `eNative_eq_exp_one`).

---

## 15. The picture

| number | native object | strongest statement | module |
|---|---|---|---|
| 0 | the arrow's source; the degree of what closes | `source_degree`; `zero_is_the_closures_degree` | MinimalityIsTheArrowsTwoEnds; TheTotalsZeroIsTheClosure |
| 1 | the arrow's sink; the bedrock | `sink_degree`; `positive_nothing_is_the_sink` | MinimalityIsTheArrowsTwoEnds; Q1ImpossibilityOfAbsencePositive |
| 2 | the two legs; the minimal binary | `nothing_forces_z2`; `the_minimal_group_law_is_the_return` | NothingForcesZTwo; TheMinimalGroupLawIsTheReturn |
| ℤ | the return loop's degree | `degree_respects`, `degree_surjective` | GPNStrongIntegerBase; StemsAreTheReturnDegree |
| 3 | 2² − 1 positions; trace 2 + 1; depth of the break | `positions_card`; `genuinelyTwo_iff_exceeds_boundary`; `break_depth_is_the_return_count` | TheTrinaryIsTheMinimalBinaryAtTheTwoEnds; RadialBinaryCollapseIsTheTraceBoundary; BreakDepthIsTheReturnCount |
| 4 | the cells `Bool × Bool`; two doublings' addresses | `the_four_cells`; `addrOf_injective` | TheTrinaryIsTheMinimalBinaryAtTheTwoEnds; TrinaryIsTheDepthTwoBitAddress |
| 5 | the window between the poles; the least generative discriminant | `window_card`; `minimal_generative_discriminant_is_five` | CanonicalCouplingOrder; MinimalGenerativeDiscriminantIsFive |
| 7 | 2³ − 1; the forced passage | `septet_by_the_same_law`; `unique_linearization` | OneReinforcingComponentAtTwoStrata; CanonicalCouplingOrder |
| 8 | three doublings; the forced product; the cap | `card_address`; `the_product_is_forced_OO`; `the_floor_cannot_be_kept_past_the_break` | BreakDepthIsTheReturnCount; TheDoublingProductIsForced; TheDoublingCannotKeepTheFloorPastTheBreak |
| 12, 22, 24 | the ambient's points; the forced coupling edges; the generated rotations | `card_point`; `derivedEdge_card`; `card_generated` | TheAmbientIsForcedByItsEquilibriumAndItsWeld; TheCouplingEdgesAreForcedByTheRelatings; TheTransitionsGenerateTheTwentyFourRotations |
| × | the loop relating to itself | `the_loops_self_relation_is_multiplication` | TheLoopsSelfRelationsAreThePrimes |
| primes | the indecomposable self-covers | `indecomposable_iff_prime`; Euler product = ζ | SelfCoverPrimeIndecomposable; TheLoopsSelfRelationsAreThePrimes |
| ½ | the weld of the arrow's ends | `the_weld_is_forced` | TheEndsExchangeIsForcedOnTheDyadicRuler / OnTheRuler |
| i, ℂ | the radial pair's mediator; the initial algebra hosting it | `radial_mediator_is_quarter_turn`; `the_arena_is_initial` | MutualForcingNoSelfMediation; TheArenaIsTheRadialRegisterWithItsMediator |
| φ | the least expanding multiplier; three routes | `gl2z_minimal_generative_multiplier`; `golden_unique_positive_root` | GLTwoZMinimalGenerativeMultiplier; GoldenThreeRouteConvergence |
| √5, √φ | the branch separation; the isometric mediator | `sqrt5_is_branch_separation`; `isometric_mediator_is_quarter_systole` | EulerFormulaReturnAndDiscriminant; MutualForcingNoSelfMediation |
| π | the depth of the half-turn | `briggs_reads_the_half_turn`; `turnDepth_digits`; `the_turning_product` | TheHalvingTowersReadTheHalfTurnAndTheRung; …AreProductsAndPinTheDigits |
| log φ | the depth of the half-return | `briggs_reads_the_outward_leg`; `rungDepth_digits` | same |
| π / log φ | the turn per depth: the pitch | `the_towers_ratio_is_the_pitch`; `the_pitch_product` | same |

Read top to bottom, the table is one derivation. Nothing's arrow has two ends (0, 1) and two legs (2).
The legs generate a loop whose degree is ℤ and whose quotient is the circle. The binary at both ends of a
relating gives the cells and their non-identity positions (4, 3), and one more doubling the septet (7);
the doubling breaks at depth three and caps at eight. The loop relating to itself is multiplication, and
its indecomposable self-covers are the primes. Exchanging the arrow's ends fixes ½. Neither register can
host its own mediator: the radial binary's mediator is `i`, the quarter-turn, and the isometric binary's
is `√φ`, off every ratio of counts; and depth is the limit-only content of the halving tower. The return's least expanding multiplier is φ, and its half-turn opens the discriminant 5.
And one halving, seeded at the half-turn and at the full return, contracts both onto the collapsed trace 2
at the rates π and 2 log φ, whose ratio is the turn per depth.

---

### Appendix: verifying

From the repository root:

```sh
python3 lean/scripts/axiom_audit.py --build \
  RET.Convergence.TheHalvingTowersReadTheHalfTurnAndTheRung \
  RET.Convergence.TheHalvingTowersAreProductsAndPinTheDigits \
  RET.Convergence.CanonicalCouplingOrder \
  RET.Philosophy.NothingForcesZTwo
```

The audit collects, for every constant a module declares, the axioms it depends on, and fails on anything
outside `propext`, `Classical.choice`, `Quot.sound` — catching `sorry`, `native_decide` and user axioms.
The corpus index `index/RET_INDEX.md` (rebuilt by `python3 index/build_index.py . index`) lists every
module's title, capstone, definitions, theorems and importers.
