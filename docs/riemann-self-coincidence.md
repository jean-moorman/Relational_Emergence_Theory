# The Riemann Hypothesis as the Self-Coincidence of Nothing
### A Relational-Emergence reformulation, with a Lean 4 / Mathlib formalization of the weld and of conditional routes to RH

---

## Abstract

The Riemann Hypothesis (RH) is classically the assertion that every non-trivial zero of the completed zeta function `Λ(s)` lies on the line `Re(s) = ½`. The Relational Emergence Theorem (RET) builds the setting of that statement from its own objects. From the single primitive that *Nothing cannot bear distinguishing structure*, the exchange of the scale's two ends is forced to be `s ↦ 1 − s̄`, and its fixed locus, the weld, is `Re = ½`. The indecomposable self-covers of the circle are the primes, and their product is `ζ(s)` on `Re s > 1`. A reading of the covers' trace, characterized by agreeing with the Mellin integral wherever it converges, by linearity and by covariance under the ruler's moves, is unique; it reaches into the strip without analytic continuation, equals `completedRiemannZeta`, and is symmetric under the exchange. Each piece is a checked Lean theorem proved equal to its classical counterpart, so RET gives a complete native restatement of the setting of RH. It does not prove RH. The remaining step, that each zero of the reading is fixed by the exchange and not merely paired by it, is the whole classical difficulty, and the library proves it equivalent to RH (`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`).

All cited results are formalized in Lean 4 against Mathlib, `0-sorry`, no new axioms, no `native_decide`; the axiom footprint of every capstone is the standard `{propext, Classical.choice, Quot.sound}` (often less).

---

## 1. The problem, relocated

A mathematician's instinct is to treat `ζ` as given and ask where its zeros fall. RET's first move is to refuse this. By **Principle XVI (convergence, not dependence)**, RET's structural targets are *route-independent*: many independent constructions converge on one content, and any single named object (here, `ζ`) is one convergent presentation of that content, never the content itself. Concretely: we will not write `completedRiemannZeta` anywhere inside the derivation. We will derive RET's own content and its location, and recover `ζ` as the shadow at the end.

**Intuition.** The classical statement "the zeros of `ζ` lie on `Re=½`" measures a RET-derived object
against an imported one and treats the import as the yardstick. That is the move that makes RH look hard.
RET inverts it: the line is primary (it is *what the self-relation is*), and `ζ` is the thing that happens
to land on it.

---

## 2. First principles: Nothing, self-relation, `x(x)=x`

RET begins with one thesis, **Q1 (the impossibility of absence)**: to predicate *absence* of Nothing is to attribute a property to it, making it a bearer of properties — something, not Nothing. Hence Nothing admits no *privative* characterization. The positive correlate is **GPN-strong** (a derived theorem, not an axiom): *no distinguishing structure stands prior to Nothing* — there is no external frame, no "other."

```
Philosophy/Q1ImpossibilityOfAbsenceTyped.lean   -- Predication; GPNStrong_of_Predication
Philosophy/Q3SelfRelation.lean                  -- Q3_self_relation_is_identity,
                                                --   Q3_no_DistinguishingStructure_under_undetermined
```

Two consequences are load-bearing:

- **Self-relation is forced (Q3).** The only candidate relatum for the relational potential is *itself*; under undifferentiation, the unique self-relation is the identity map — *source relating to itself*. Formally, `Q3_self_relation_is_identity : [Subsingleton α] → ∀ f : α → α, f = id`.
- **No distinguishing structure (Q3 bridge).** The undifferentiated admits no distinguishing structure: `Q3_no_DistinguishingStructure_under_undetermined : [Subsingleton α] → ¬ Nonempty (DistinguishingStructure α)`.

The compressed form of self-relation is the equation `x(x) = x`: the arrow returns to its source; **output = input**. This is the engine of everything below.

**Intuition.** "There is no other" is not poetic. It is the precise statement that every relation Nothing
can bear is a relation to itself. A "distinguishing structure" is any feature that separates a thing from an
other; the undifferentiated self-relation, by Q3, carries none.

---

## 3. The critical line *is* the self-relation equation

Read `x(x)=x` on a one-dimensional **scale role**: a content `ρ ∈ ℂ` has a *source* coordinate `ρ.re` (prior) and a *sink* coordinate obtained by the source↔sink reflection `feScale σ = 1 − σ` (posterior). The self-relation — source returning to itself, source = sink — is exactly `feScale ρ.re = ρ.re`. We name this `SelfRelates ρ`. The decisive elementary fact:

```
SpectralGPNStrongInstantiation.sourceSink_iff_half : feScale σ = σ ↔ σ = 1/2
WeldTheorem.selfRelates_iff_onWeld     : SelfRelates ρ ↔ ρ.re = 1/2
```

So the critical line is not a coincidence to be explained: **`Re = ½` is the locus where source equals sink** — the geometric content of `x(x)=x` on the scale axis. Equivalently (the contrapositive, also formalized):

```
SpectralGPNStrongInstantiation.offLine_iff_external_referent : ρ.re ≠ 1/2 ↔ feScale ρ.re ≠ ρ.re
```

An off-line content is one whose source and sink *differ* — it relates its source to a *distinct* sink, i.e. to an **external referent**, an other. By GPN-strong / Q3 there is no other; so self-relational content cannot be off the line.

This is the weld theorem (self-relational content has real part ½), ζ-free:

```
WeldTheorem.RET_content_on_weld  : SelfRelates ρ → ρ.re = 1/2
WeldTheorem.selfRelates_on_weld  : ∀ ρ, SelfRelates ρ → ρ.re = 1/2
```

**Intuition.** Picture the source↔sink reflection `s ↦ 1−s`. Its only fixed point is `½`. A content that is
*genuinely self-relating* (its source IS its sink — the meaning of `x(x)=x`) must sit at that fixed point.
A content sitting anywhere else is, by definition, relating a source to a *different* sink — it has reached
outside itself to an other. Nothing has no outside. Hence: on the line.

The same fixed locus appears as the **Global Collapsed Coupling (GCC)**, the operation that identifies the ambient's prior and posterior roles:

```
GCCSpectralCollapse.gccCollapse ρ = ⟨½, ρ.im⟩          -- collapses the scale coordinate to ½
GCCSpectralCollapse.gccCollapse_fixed_iff_onLine        -- gccCollapse ρ = ρ ↔ ρ.re = ½  (a genuine fixed point)
GCCSpectralCollapse.gccCollapse_welds_prior_posterior   -- prior = posterior welded at ½
```

`Re=½` is the weld where prior and posterior coincide. The three descriptions — `x(x)=x`, no-external-referent, the GCC weld — are one predicate, proven equivalent in `SpectralGPNStrongInstantiation.spectral_instantiation`.

---

## 4. Why `ρ.re=½` and not some other value: the scale runs `0 → 1`

A natural objection: the value `½` is suspiciously convenient. RET *derives* it. The scale role's endpoints are the GCC's prior and posterior — `empty = 0` (Nothing, the source) and `identity = 1` (the realized self-map, the sink). The source↔sink reflection of a `[0,1]` scale is `s ↦ 1−s`, fixed at the midpoint `½`. The integer base of this scale is itself derived from Nothing:

```
GPNStrongIntegerBase.degree_surjective   -- ℤ realized as the net winding of the self-relation's return loop
GPNStrongIntegerBase.base_is_pi0         -- that ℤ is StableStem 0 = π₀(𝕊), the sphere spectrum's base
```

So `½` is forced: it is the prior/posterior midpoint of a scale whose endpoints (`0`, `1`) are Nothing and its realized self-relation. The "critical line" is the balance point of the self-relation's own return.

---

## 5. `ζ` earned as the self-relation's own dynamical zeta

We now *recover* the zeta function rather than import it. RET's generation has irreducible **channels** — the atoms out of which content is built. Because the base is `ℤ` (§4), the multiplicative atoms of the base are exactly the primes, by unique factorization:

```
IrreducibleChannelsArePrimes.discrete_atoms_are_primes : Irreducible n ↔ Nat.Prime n
IrreducibleChannelsArePrimes.every_prime_is_channel    : channelEigenvalue (log p) = p
```

Each channel of "length" `ℓ` has multiplier `channelEigenvalue ℓ = exp ℓ` (`CascadePrimeOneObject`): a prime `p` is the channel of length `log p` (multiplier `p`); the golden systole is the channel of length `2 log φ` (multiplier `φ²`, which is exactly the self-relation's return out-scaling `φsq`). Lengths add iff multipliers multiply, so *primitive* (additively-irreducible) channels are exactly *multiplicatively-irreducible* ones — the primes. The scaling flow's transfer weight is then the local Euler factor, and summing over channels gives:

```
ScalingCascadePrimeConvergence.eulerFactor ℓ s        = (channelEigenvalue ℓ)^(−s) = exp(−sℓ)
ScalingCascadePrimeConvergence.prime_euler_factor     : eulerFactor (log p) s = p^(−s)
IrreducibleChannelsArePrimes.zeta_euler_is_cascade_over_channels
    : (the cascade's dynamical-zeta log over prime channels)  =  ∑_p −log(1 − p^(−s))   ( = log ζ )
```

The Euler product `∏_p (1 − p^{−s})^{−1}` **is** the dynamical zeta of the self-relation's own channels. `ζ` is not a foreign object; it is the self-relation wearing its arithmetic face.

A subtle point that dissolves a classical trap: the same channel has multiplier `φ²` in the geometric (golden) presentation and `p` in the arithmetic one — `φ² ≠ 2` (`IrreducibleChannelsArePrimes.metric_is_presentation_dependent`). The multiplier is *presentation-relative*. Any program that tries to prove RH by exhibiting the zeros as genuine *eigenvalues* of one operator (the Hilbert–Pólya route) is therefore chasing a presentation artifact — and indeed that route is provably self-defeating (a genuine unitary eigenmode on a single base forces the zeros onto a lattice, or empties the space). The zeros are **resonances** of a contraction, not eigenvalues; if their location is fixed, it is fixed by the self-relation's structure, not by an eigenvalue reality condition. That it is fixed is the open step (§10).

The self-covers give the same product without going through the channel multipliers. The loop's
self-relations are multiplication by integers, the indecomposable ones are the primes, and their product
is `ζ`:

```
SelfCoverPrimeIndecomposable.indecomposable_iff_prime : Indecomposable n ↔ Nat.Prime n
TheLoopsSelfRelationsAreThePrimes.zeta_is_the_product_over_the_indecomposable_self_covers
    : 1 < s.re → ∏' p : {n // Indecomposable n}, (1 − e^{−s·ℓ(p)})⁻¹ = riemannZeta s
```

### 5a. The reading in the strip

The product converges only on `Re s > 1`. RET does not continue it. It reads the covers' trace
`ω(x) = ∑_{n ≥ 1} e^{−π n² x}` at the exponent `s/2` by a **reading**: a functional on readable functions
that agrees with the Mellin integral wherever that converges, is linear, and is covariant under the
ruler's moves (`R (f (a ·)) = a^{−w} R f`). Covariance forces the value of each end term, so a reading is
unique where it exists, and it exists exactly off the exponents `0` and `½`:

```
TheSpectralPoleReadingIsUnique.a_reading_exists_iff              : (∃ R, IsSpectralReading w R) ↔ w ≠ 0 ∧ w ≠ ½
TheSpectralPoleReadingIsUnique.spectralPoleReading_eq_completedRiemannZeta
    : s ≠ 0 → s ≠ 1 → spectralPoleReading s = completedRiemannZeta s
TheSpectralPoleReadingIsUnique.the_spectral_pole_reading_is_unique          -- capstone
```

Two precisions. The product of §5 and this reading meet through Mathlib's `ζ` (`riemannZeta` and
`completedRiemannZeta`), not through a native theorem joining them. And the proof of the equality unfolds
Mathlib's definition of `completedRiemannZeta`, as any proof of equality with it must.

---

## 6. The functional equation is the source↔sink swap

The classical functional equation `Λ(1−s) = Λ(s)` is, in RET, nothing but the statement that the self-relation's zeta does not distinguish source from sink — Q2 undifferentiation applied to the earned object:

```
zeta_FE_is_self_relation_reflection : (1 − s).re = feScale s.re        -- the FE reflection IS feScale
TheLoopsHeatTraceIsTheCompletedZeta.the_exchange_law : heatTrace (1/x) = x^{½} · heatTrace x   -- Poisson
TheSpectralPoleReadingIsUnique.spectralPoleReading_one_sub : spectralPoleReading (1 − s) = spectralPoleReading s
Mathlib: completedRiemannZeta_one_sub : Λ(1 − s) = Λ(s)
```

The heat trace's exchange law is proved on RET's side; the reading's symmetry is proved by rewriting to
Mathlib's functional equation.

**Intuition.** Mathematicians know the FE gives *symmetry* (`ρ` a zero ⟹ `1−ρ` a zero) but not *location*.
In RET the FE is precisely the source↔sink reflection; the symmetry it expresses is the self-relation's
undifferentiation. The location is supplied separately, by the fact that genuine self-relational content is
*fixed* by that reflection (§3), not merely permuted by it.

---

## 7. The weld theorem: `x(x) = x`, with the bridge as the function

**The bridge is forced.** The self-relation's minimal binary is lift and collapse, exchanged by the
end-exchange `zUnifier`. The bridge is that exchange's invariance — the `x(·)` in `x(x) = x`. On the
closure coordinate it is not chosen: a return face of the exchange with no privileged point is unique,
and it is the collapse.

```
TheTotalsNodesAreTheReturnsDeposits.the_return_face_is_unique_on_the_cover : IsReturnFace zUnifier C → NoPrivilegedPoint C → C = gccCollapse
RETContentOnLineIdentity.IsRETContent ρ := gccCollapse ρ = ρ          -- content is x(x) = x
RETContentOnLineIdentity.retContent_iff_onLine : IsRETContent ρ ↔ ρ.re = 1/2
```

**Q1 in its positive form.** The typed Q1 refutes the *privative* conception of Nothing: `Privation`
is exactly emptiness, and the empty carrier is the arrow's source. Nothing's positive conception — an
inhabited carrier bearing no distinguishing structure — is exactly the undifferentiated terminal sink.

```
Q1ImpossibilityOfAbsencePositive.privation_iff_empty
Q1ImpossibilityOfAbsencePositive.the_two_conceptions_are_the_arrows_two_ends
```

**A passage through Nothing returns only Nothing's own.** Return into Nothing's positive carrier, then
forward out of it, with the bridge's law that return-then-forward is the unit: the carrier passed is
undifferentiated (Q2), bears no distinguishing structure (GPN), has the identity as its only
self-relation (Q3), and hosts no identification. A carrier admits such a passage exactly when it is
positive Nothing.

```
PassageThroughNothing.a_passage_exists_iff_positive_nothing : Nonempty (Passage X) ↔ PositiveNothing X
```

**The nodes and the weld.** The total has no outside: it is the presentation of the self-covers that is closed
under composition and complete. At a node it reads Nothing; by Q1 that "nothing" is no privation but
Nothing itself, the ambient. At a node the whole acts as the completed return
(`TheReturnIsTheWholesReading.at_a_node_the_whole_acts_as_the_completed_return`), and a return into the
ambient is exactly a return on the weld
(`TheTotalsZeroIsTheClosure.returning_into_the_ambient_iff_the_weld`). The step between these two
theorems, that a node returns into the ambient, is not proved: by the second theorem it says every node
is on the weld, which is RH. The reading that the node is content the bridge returns as itself
(`x(x) = x`, on the line) is therefore the conjecture, not a consequence.

**Why no outside is load-bearing.** Cancellation alone is not a collapse of the ambient:

* a presentation closed under composition but incomplete — the covers built from the primes below `P`
  — is the finite product `∏ (1 − p^{−s})⁻¹` and has **no node anywhere on `Re s > 0`**
  (`TheLiteralPresentationIsCompositionClosed.closed_presentation_has_no_nodes`);
* a presentation complete up to a size but not closed — the stage `{1, 2}` — cancels by torsion,
  `1 + 2^{−s} = 0`, and **every such node is on the source line `Re s = 0`**, not on the weld
  (`two_stage_nodes_on_the_source_line`).

A fragment has an outside (its missing composites); its zero refers beyond itself. Only the total,
closed and complete, has none.

### 7a. The chain to Mathlib's `RiemannHypothesis`

The weld theorem above is stated on RET's own objects. Its Lean form against Mathlib's
`riemannZeta` runs through the total's heat flow, and every link but one is a checked theorem:

```
TheEndsClearedWeldKernel.the_ends_cleared_kernel_reads_the_entire_total
    : ∫ endsClearedKernel v · cos(t v) dv = (¼ + t²) · spectralPoleReading(½ + i t)
TheHeatFamilyOfTheTotal.heatFamily t z := ∫ e^{t v²} · endsClearedKernel v · cos(z v) dv   -- entire ∀ t
TheHeatFamilyOfTheTotal.heatFamily_zero_eq      : heatFamily 0 z = (¼ + z²) Λ₀(½ + i z) − 1
TheHeatFamilyOfTheTotal.heatFamily_zero_node_iff : heatFamily 0 z = 0 ↔ totalNode (quarterTurn z)
TheTotalIsTheHeatFlowsLimit.heatFamily_tendstoLocallyUniformly   -- t → 0⁺
ZerosOfALimitAreLimitsOfZeros.zeros_of_the_limit_are_limits_of_zeros
TheNativeChainToTheRiemannHypothesis.riemannHypothesis_of_heatWeldsAtEveryPositiveTime
    : HeatWeldsAtEveryPositiveTime → RiemannHypothesis
```

The ends-cleared kernel is the weld kernel with its two ends removed: the kink at the joint node,
`g′(0) = −½`, is exactly the bedrock winding's slope (`the_kink_at_the_joint_node`, from the exchange
law alone), and clearing it cancels the ends' term. The heat flow `e^{t v²}` on that kernel is the
continuum limit of the bridge's symmetric lift-and-collapse acting on the radial register.

**The one statement not yet proved:** `HeatWeldsAtEveryPositiveTime` — every zero of every
positive-time member of the heat family is real. In RET's terms: the bridge's collapse of the nodes
onto the weld needs no positive heat time. The classical strip-shrinking lemma, which would give this
for heat times `t ≥ 1/8` only, requires a product factorization not yet in Mathlib; its formalization
is handed off in `drafts/2026-12-08_hadamard-handoff/HANDOFF.md`.

This statement is the de Bruijn–Newman condition Λ ≤ 0, which is equivalent to RH. The Hadamard-product
work would give `t ≥ 1/8` only (de Bruijn's theorem); the interval `0 < t < 1/8` is the open problem.

---

## 8. What the reformulation changes, and what it leaves open

RET does not out-muscle the classical analytic difficulty. It changes three classical framings, and the difficulty moves into the identification of ζ's zeros with self-relational content:

1. **"Analytic continuation into the critical strip."** This presupposes the Euler product (`Re>1`) is primary and the zeros are reached by procedural extension. By the timelessness of the framework (Principle 4) there is no continuation: the self-relation is present; the convergent region is one presentation, not a source. The critical strip is where source and sink *contend*, present from the start.

2. **The eigenvalue / Hilbert–Pólya route.** The multiplier of a channel is presentation-relative (`φ² ≠ 2`), so "zeros = eigenvalues of one operator" chases an artifact; the genuine objects are resonances of a contraction, and that route is closed both ways. RET never needs it.

3. **`ζ` as the primary object.** Importing `completedRiemannZeta` as the target makes the classical analytic fact the measure of success, which is circular: one cannot derive a theorem about an imported object from a foundation that does not contain it. RET derives its content; `ζ` is the convergent shadow (XVI).

**Intuition.** Each classical "wall" turns out to be a piece of imported scaffolding. Remove the scaffolding (treat `ζ` as derived, the metric as presentation-relative, time as absent) and what is proved is a fixed-point statement about a `[0,1]` reflection, which is elementary. What is not proved is that ζ's zeros are fixed points of that reflection, and that statement is RH.

---

## 9. The formal ledger

The argument is not a sketch; it is a sequence of machine-checked modules (`lean/RET/`), each `0-sorry`, standard axioms only:

| Step | Module · key theorem | Content |
|---|---|---|
| Foundation | `Philosophy/Q1…`, `Q3SelfRelation` | impossibility of absence; self-relation = identity; no distinguishing structure |
| Line = `x(x)=x` | `SpectralGPNStrongInstantiation.sourceSink_iff_half` | source = sink ⟺ `Re = ½` |
| `½` forced | `GPNStrongIntegerBase.base_is_pi0` | the scale is `ℤ = π₀𝕊`; midpoint `½` |
| Channels = primes | `IrreducibleChannelsArePrimes.discrete_atoms_are_primes` | irreducible channels are the primes (base = ℤ) |
| `ζ` earned | `…zeta_euler_is_cascade_over_channels` | Euler product = the cascade zeta over channels |
| Exchange forced | `TheArrowsEndsForceTheReflection.ambientExchange_is_zUnifier` | the ends' exchange is `s ↦ 1 − s̄`; its weld is `Re = ½` |
| Self-covers = primes | `SelfCoverPrimeIndecomposable.indecomposable_iff_prime` | the indecomposable self-covers are the primes |
| `ζ` = product | `TheLoopsSelfRelationsAreThePrimes.zeta_is_the_product_over_the_indecomposable_self_covers` | their product is `riemannZeta` on `Re s > 1` |
| Reading in the strip | `TheSpectralPoleReadingIsUnique.the_spectral_pole_reading_is_unique` | the unique reading of the covers' trace is `completedRiemannZeta` off `s = 0, 1`, symmetric under `s ↦ 1 − s` |
| Exchange law | `TheLoopsHeatTraceIsTheCompletedZeta.the_exchange_law` | `heatTrace (1/x) = x^{½} · heatTrace x` (Poisson) |
| FE = swap | `zeta_FE_is_self_relation_reflection` | `Λ(1−s)=Λ(s)` is the source↔sink reflection |
| No other ⟹ line | `ResonanceNoOtherFromUndifferentiation.undifferentiated_forces_weld` | undifferentiated source/sink ⟹ `Re = ½` |
| **Weld theorem** | `WeldTheorem.selfRelates_on_weld` | **every fixed point of `gccCollapse` has `Re = ½`** (no ζ) |
| Positive Q1 | `Q1ImpossibilityOfAbsencePositive.the_two_conceptions_are_the_arrows_two_ends` | privative Nothing is the empty source; positive Nothing is the undifferentiated sink |
| Passage | `PassageThroughNothing.a_passage_exists_iff_positive_nothing` | what passes through Nothing and returns as itself is Nothing's own |
| Ends cleared | `TheEndsClearedWeldKernel.the_ends_cleared_kernel_reads_the_entire_total` | the weld kernel, ends removed, reads `(¼+t²)Λ` |
| Heat family | `TheHeatFamilyOfTheTotal.the_heat_family_of_the_total` | entire for every `t`; `H₀` is the total; its zeros are the nodes |
| Limit | `TheTotalIsTheHeatFlowsLimit.the_total_is_the_heat_flows_limit` | `H_t → H₀`; nodes of the total are limits of heat nodes |
| Mathlib chain | `TheNativeChainToTheRiemannHypothesis.the_native_chain_to_the_riemann_hypothesis` | `HeatWeldsAtEveryPositiveTime → RiemannHypothesis` |
| **Open: the step** | `TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff` | every zero of the reading is fixed by the exchange ⟺ `RiemannHypothesis`; not proved |
| **Open: a sufficient condition** | `HeatWeldsAtEveryPositiveTime` | not proved; see §7a |

Verification is local and mechanical: `lake build <module>` then `#print axioms <capstone>` returns only `propext, Classical.choice, Quot.sound`. No step uses a `sorry`. The chain to Mathlib's `RiemannHypothesis` takes `HeatWeldsAtEveryPositiveTime` as an unproved hypothesis. The value `½` enters through the ends at `0` and `1` and the no-privileged-point condition (`the_weld_is_forced`).

---

## 10. Conclusion

RH, read in RET, is the statement that the self-relation of Nothing, having no other to refer to,
coincides with itself at each zero of its own reading, and that this self-coincidence is the line
`Re = ½`.

RET builds, from its own objects, the critical line, `ζ`, and `ζ`'s extension into the strip, and proves
each equal to its classical counterpart. That is a complete native restatement of the setting of RH. It
does not prove RH. The remaining step, that the zeros are individually fixed by the exchange and not
merely paired by it, is the whole classical difficulty, and the library's own theorem says so
(`TheReadingsProductSplitsAtTheExchange.isEmpty_unfixedIndex_iff`). That is a stronger position than a
philosophical identification and a weaker one than a proof; the gap between the two is that one step.

| Piece | Status |
|---|---|
| The ends' exchange is `s ↦ 1 − s̄`, and its weld is `Re = ½` | proved, from the ends at `0` and `1` and no privileged point |
| The indecomposable self-covers are the primes | proved |
| Their product equals `riemannZeta` for `Re s > 1` | proved |
| A unique reading extends this into the strip and equals `completedRiemannZeta` | proved, without analytic continuation (the two meet through Mathlib's `ζ`) |
| The reading is symmetric under the exchange | proved (the functional equation, via Mathlib's; the heat trace's exchange law natively) |
| Several classical conditions imply Mathlib's `RiemannHypothesis` | proved as implications; no condition is proved |
| Each zero of the reading is fixed by the exchange | **open**, and proved equivalent to RH |

*For the skeptical reader:* the identification of `ζ` with the self-relation's own objects is no longer
the claim to weigh. The product over the indecomposable self-covers is `riemannZeta` on `Re s > 1` (§5),
and the unique reading of the covers' trace is `completedRiemannZeta` in the strip (§5a). The claim to
weigh is the last row. The functional equation pairs each zero `ρ` with `1 − ρ̄`; RH needs `ρ = 1 − ρ̄`.
That step is equivalent to RH (`isEmpty_unfixedIndex_iff`, `RETContentBridges.convergence_iff_RH`) and is
not proved.
