# A Cubical Agda rederivation of RET's core: tree, threads, and plan

*Status: design draft, 2026-12-17. Nothing here is built yet. Statements about the HoTT literature and
the `agda/cubical` library are from memory and are marked where they need checking before work starts.*

## 1. Why move, and what changes

RET's Part II names its framework: the ∞-topos of ∞-groupoids, whose internal language is univalent
type theory. Lean 4 cannot host that. Its equality has definitional proof irrelevance, so every type
is a set, and univalence is inconsistent with it. Three consequences run through the Lean substrate:

| In Lean today | In Cubical Agda |
|---|---|
| "forced up to equivalence", then a canonical representative is chosen (`Refutation.canonical`), and the forcing theorems justify the choice without being steps in the proofs | "forced" is `isContr` of the type of candidates: there is nothing to choose |
| ℤ/2 is built as a permutation group (`Equiv.Perm Leg ≃* Multiplicative (ZMod 2)`) | ℤ/2 is the loop space of the type of two-element types: `Ω (BAut Bool) ≃ (Bool ≃ Bool)`, by univalence |
| the winding integers, the deck group and the double cover are built from `AddCircle` and `ZMod` | the circle is a higher inductive type with `ΩS¹ ≃ ℤ` as a theorem, and its double cover is a type family over it |

The pilot does not replace RET's analytic layer (φ as a real number, logarithms, ζ, the RH reading,
physics). Section 6 keeps those in Lean behind an interface.

## 2. Ground rules carried over from the Lean substrate

1. **No postulates** beyond what Cubical Agda provides (univalence and higher inductive types as
   primitives, both computational there). No `Unit`-typed fields, no `decide` over declared tables, no
   type whose name promises more than its definition delivers (the orientation guide's trap 7).
2. **Every "forced" is a contractibility.** A claim that something is forced is stated as
   `isContr (Σ X , Spec X)`. Uniqueness up to equivalence is not a weaker substitute any more.
3. **No privileged selection is native.** Where RET says no labeling is privileged (Principle 3), work
   in the classifying type (`BAut X`, the type of types merely equivalent to `X`), not in `X` with a
   chosen labeling. A labeling is introduced only where a theorem forces it.
4. **Load-bearing checks, as in the Lean tests.** Each capstone gets (a) a dependency check that it
   uses the premise it claims to rest on, (b) an ablation: drop the premise and the statement fails or
   cannot be stated, and (c) a smuggling check: no definition upstream of its forcing theorem names
   the answer.

## 3. The core tree

Eight layers. Each entry gives RET's claim, its current Lean anchors, the native homotopy statement,
what becomes stronger, and the main risk. L0 through L4 are the pilot's main body; L5 is partly a
research frontier; L6 and L7 are ported or bridged.

### L0 — Nothing: absence, its refutation, and the arrow

- **RET claim.** Nothing cannot be characterized privatively (Q1). The positive characterization is
  undifferentiated relation (Q2), whose only self-relation is the identity (Q3). Q1's refutation is
  the arrow `0 → 1`; its only primitive is the empty type, and its sink is the empty type relating to
  itself.
- **Lean anchors.** `Q1ImpossibilityOfAbsenceTyped`, `Q1ImpossibilityOfAbsencePositive`,
  `Q2Undifferentiated`, `Q3SelfRelation`, `TheRefutationIsTheArrow`, `PriorityFromInitiality`.
- **Native statement.**
  - Privative conception: `isProp X × ¬ X`. Positive conception: `isContr X`.
  - `⊥ → ⊥` is contractible, and the type of positive conceptions `Σ X , isContr X` is itself
    contractible (univalence).
  - **Capstone:** `isContr Refutation`, where `Refutation := Σ P Q , (¬ P) × isContr Q`. Nothing is
    then *the* arrow, with no canonical choice to defend.
  - The h-level reading: contractible types are level −2 (positive Nothing); propositions are level −1,
    and the code universe built from `⊥` by `→` stays inside decidable propositions (the
    `generated_dichotomy` theorem, now stated as `isDecProp (El c)`).
- **Stronger.** Forcing becomes contractibility; the Lean gap where `refutations_agree` justified
  `canonical` without being used disappears.
- **Risk.** Low. Standard HoTT.

### L1 — The binary: Move 5

- **RET claim.** Self-relation forces the minimal binary, `ℤ/2`. Derived route: the arrow's two legs
  (out of the empty end, into the inhabited end) are the only directions automatic at every carrier;
  they are told apart by which end is inhabited; their permutations are `ℤ/2`.
- **Lean anchors.** `Move5MinimalBinary`, `TheTwoLegsAreTheMinimalBinary`, `Move5MinimalGroup`,
  `TheMinimalGroupLawIsTheReturn`, `MinimalityIsTheArrowsTwoEnds`, `NothingForcesZTwo`.
- **Native statement.**
  - `Bool` is the least type that is not a proposition (level 0 but not −1). Move 5's binary is the
    first step off the propositions.
  - The legs form a two-element type; `ℤ/2` is `Ω (BAut 2)`, the loops at a two-element type in the
    type of two-element types. This is `K(ℤ/2,1) ≃ ℝP^∞`.
  - **Lawvere's fixed-point theorem** (cartesian closed form): if some `φ : A → (A → B)` hits every
    function `A → B`, then every `f : B → B` has a fixed point. The swap on `Bool` has none, so no type
    represents all its own `Bool`-valued predicates. The swap is the smallest fixed-point-free
    endomap: the empty type has nothing to act on, and a contractible type's identity fixes its point.
- **Stronger.** ℤ/2 is a homotopy invariant, not a group structure put on a set. Q1 (self-application)
  and Move 5 (a fixed-point-free swap) meet in one theorem.
- **Two ℤ/2s to keep apart.** `π₁ (BAut 2) = ℤ/2` (permutations of two things) and `π₁ˢ = ℤ/2`
  (the stable class η). RET's guide treats them as one content; the bridge between them is
  Barratt–Priddy–Quillen, `Ω^∞ S^∞ ≃ ℤ × (BΣ_∞)⁺`, under which the transposition goes to η. BPQ in
  HoTT is not, to my knowledge, formalized; the pilot states the identification as a target, not a
  result (see §7).
- **Risk.** Low for the first two bullets; Lawvere is routine; the BPQ link is research.

### L2 — The trinary and the two-bit addresses

- **RET claim.** A relating has two ends, each at Nothing or within: four cells (Nothing's arrow, the
  two legs, the closure within). Excluding the ambient's cell leaves three positions D, B, S; reversal
  is the register exchange, whose only fixed position is the bridge. One reinforcing element at each
  stratum (the four addresses less one; the seven subsets less the empty one).
- **Lean anchors.** `TheTrinaryIsTheMinimalBinaryAtTheTwoEnds`, `ScopeIsIndexedByTheVertex`,
  `DualScopeIsTheRegisterExchange`, `OneReinforcingComponentAtTwoStrata`.
- **Native statement.** Finite combinatorics on `Bool × Bool`; reversal is the swap acting on the
  product. Ports directly. Principle 3 applies to the labels D/B/S: present them in `BAut 3` until a
  theorem forces the order.
- **Risk.** Low. Mostly a translation.

### L3 — The return loop is the circle

- **RET claim.** The return loop's degree (+1 out, −1 back, 0 at the weld) is invariant under the
  closure and onto `ℤ`. The isometric register is a circle whose cover is the line and whose deck is
  `ℤ`. Going halfway round picks up a sign (the spinor).
- **Lean anchors.** `GPNStrongIntegerBase`, `TheReturnClosesTheIsometricRegister`,
  `PhaseCircleUniversalCover`, `TheDeckIsTheDegreeSpectrum`, `PhaseCircleDoubleCoverSqrt`,
  `TheLegsForceTheDoubling` (two legs close at two, one rung).
- **Native statement.**
  - `S¹` as a higher inductive type (`base`, `loop`); `ΩS¹ ≃ ℤ` is a theorem, proved through the
    universal cover (the helix family `S¹ → Type` with fibre `ℤ`). RET's "the deck is the degree
    spectrum" is exactly this proof.
  - The double cover is a family `S¹ → BAut 2`, sending `loop` to the swap. This connects L3 to L1
    directly: the spinor's sign is Move 5's binary carried around the circle.
  - `S¹ ≃ Susp Bool`: the circle is the suspension of the binary, which is a native form of "the loop
    is generated from the two legs".
- **Stronger.** The integers come out of the circle instead of being assumed and then quotiented.
- **Risk.** Low; `S¹`, `ΩS¹ ≃ ℤ` and suspensions are in `agda/cubical` (check module paths).

### L4 — Self-covers and primes

- **RET claim.** The circle's self-relations are multiplication by integers; composition multiplies;
  the indecomposable self-covers are the primes.
- **Lean anchors.** `SelfCoverPrimeIndecomposable`, `TheLoopsSelfRelationsAreThePrimes`.
- **Native statement.** Degree gives `∥ S¹ → S¹ ∥₀ ≃ ℤ` (pointed, or up to the free/based distinction),
  with composition sent to multiplication. Indecomposable degrees are the primes by arithmetic.
- **Stronger.** "Self-cover of degree n" is a homotopy class, not a chosen formula `θ ↦ nθ`.
- **Boundary.** The Euler product `∏ (1 − p^{−s})⁻¹ = ζ(s)` is analysis and stays in Lean (§6).
- **Risk.** Low to moderate: the degree map on `S¹ → S¹` needs care with basepoints.

### L5 — The doubling and the Hopf tower

- **RET claim.** Cayley–Dickson doubling from `ℤ` keeps its floor through `ℂ`, `ℍ`, `𝕆` and breaks at
  the next step; the three surviving depths carry the Hopf classes η, ν, σ at stems 1, 3, 7, with
  cardinalities 2, 24, 240; the tower caps at σ.
- **Lean anchors.** `OctonionGeneratedAssociator`, `TheGluingFloorHoldsForEveryPair`,
  `TheDoublingKeepsItsFloorExactlyToItsBreak`, `HopfStemFromDoublingDepth`, `HopfTowerDecomposition`,
  `HopfCardinalityFromBernoulli`; the declared table `HopfTowerWithAmbient` is replaced, not ported.
- **Native statement.**
  - H-space structures on spheres give Hopf fibrations. In HoTT the complex Hopf fibration
    `S¹ → S³ → S²` is in the HoTT book (§8.5), and Buchholtz–Rijke ("The Cayley–Dickson construction
    in homotopy type theory") build the quaternionic one `S³ → S⁷ → S⁴` by a Cayley–Dickson
    construction on H-spaces. Their construction needs associativity. *Check the current state.*
  - `π₄(S³) ≃ ℤ/2` is proved in HoTT (Brunerie) and computed in Cubical Agda (Ljungström–Mörtberg,
    the Brunerie number). *Check the module path in `agda/cubical`.*
- **The frontier.** The octonionic Hopf fibration (σ) is, as far as I know, open in HoTT, because the
  Cayley–Dickson step that would produce it loses associativity. That is the same break RET's Lean
  substrate proves at the algebraic level (`the_third_element_generates`, the associator at `(e₁, e₂, ℓ)`).
  The pilot would meet RET's own cap as a live research problem: either construct σ natively or show
  why the doubling cannot.
- **Out of reach for now.** The cardinalities 24 and 240 (`π₃ˢ`, `π₇ˢ`, with the image of J) are far
  beyond what HoTT has computed. Keep them as Lean-side results and as targets.
- **Risk.** High for σ and the stable stems; moderate for η and ν.

### L6 — The seven couplings

- **RET claim.** The couplings come in a forced order, IRC → GCC → granular → phase → internal →
  cross-view → integration, each step grounded in a theorem; generation is the return (the integration
  cascade).
- **Lean anchors.** `CanonicalCouplingOrder`, `OnlyTheCascadeGenerates`; the enumeration layer
  (`Architecture/CA0`, `CA0Geom/MultiGraph`) is not ported.
- **Native statement.** The order is a finite poset whose edges cite L0–L5 theorems. Port the forcing
  layer, with each edge pointing at its native ground.
- **Risk.** Moderate: each edge's ground has to exist natively first, so L6 comes after L0–L5.

### L7 — Scale, φ, the weld, ζ, physics

- **RET claim.** The return's rate is `2 log φ`; φ is forced by equal edges in the jitterbug flex and by
  the cat map `[[1,1],[1,0]]`; the ends' exchange `σ ↦ 1 − σ` has its weld at ½; ζ and its reading;
  the physics.
- **Lean anchors.** `GL2ZMobiusOrbits`, `UniversalScaleAddressOneParameter`,
  `JitterbugHalfSystolePassage`, `TheEndsExchangeIsForcedOnTheRuler`, `RHConverterFixedPointAssembly`,
  `GCCSpectralCollapse`, `TheSpectralPoleReadingIsUnique`, and the rest of `Convergence`.
- **Decision.** Stays in Lean. The discrete parts (the integer matrix `Mφ`, its order and trace,
  `x² = x + 1` over `ℤ[φ]`) could be ported, but the real numbers, logarithms and ζ need an analysis
  library Cubical Agda does not have at Mathlib's level.
- **A question the pilot should still ask.** Cubical type theory's interval has a reversal `~` that
  exchanges the endpoints, and has no element fixed by it. The ends' exchange is native there, but its
  weld is not an element of the interval. Whether the weld is better read as the fixed locus of the
  flip on `S¹ ≃ Susp Bool` (which swaps the poles and fixes nothing) or needs the reals is open.

## 4. The threads that run through the tree

| Thread | Path through the layers | Native form |
|---|---|---|
| **A. Absence to contractibility** | Q1 → Q2/Q3 → refutation → arrow (L0) | the type of refutations is contractible; the sink is `⊥ → ⊥` |
| **B. The binary is the first set** | L0 propositions → L1 `Bool` → L2 addresses | h-levels: −2, −1, then 0 |
| **C. ℤ/2 is a loop space** | L1 legs → `BAut 2` → L3 double cover of `S¹` → (η, via BPQ) | `Ω (BAut 2) ≃ ℤ/2`; the spinor sign is a family over `S¹` |
| **D. The return loop is the circle** | legs close at two (L1) → `S¹ ≃ Susp Bool` → `ΩS¹ ≃ ℤ` (L3) → self-covers (L4) | the integers from the helix |
| **E. Doubling is Cayley–Dickson is Hopf** | L5, capped where associativity fails | H-space structures on `S¹`, `S³`; σ open |
| **F. No privileged selection** | every layer | work in `BAut n` until a theorem forces a labeling |
| **G. Self-relation is a diagonal** | Q1 (L0) ↔ Move 5 (L1) | Lawvere's fixed-point theorem |
| **H. Forcing is contractibility** | every capstone | `isContr (Σ X , Spec X)` |

Threads C and D carry most of the gain: they make the circle, the integers, the sign and ℤ/2 one
connected story, where the Lean substrate builds each separately and relates them by equivalences.

## 5. Module map for the pilot

Roughly forty modules, against RET's 1,168 in Lean.

| Pilot module | Replaces or rederives | Layer |
|---|---|---|
| `Nothing.Absence` | Q1 typed and positive forms | L0 |
| `Nothing.Undifferentiated` | Q2, Q3 | L0 |
| `Nothing.Refutation` | `TheRefutationIsTheArrow` (with `isContr Refutation`) | L0 |
| `Nothing.Arrow` | `PriorityFromInitiality` | L0 |
| `Nothing.Codes` | the code universe; `isDecProp (El c)` | L0 |
| `Binary.FirstSet` | `Move5MinimalBinary` (Bool as least non-proposition) | L1 |
| `Binary.Legs` | `TheTwoLegsAreTheMinimalBinary` | L1 |
| `Binary.BAut2` | `Move5MinimalGroup`, `NothingForcesZTwo` (`Ω (BAut 2) ≃ ℤ/2`) | L1 |
| `Binary.Lawvere` | new: diagonal theorem; Q1 and Move 5 as instances | L1 |
| `Trinary.Cells`, `Trinary.Scope`, `Trinary.Exchange` | the four L2 modules | L2 |
| `Circle.Suspension` | `S¹ ≃ Susp Bool`; the loop from the legs | L3 |
| `Circle.Winding` | `GPNStrongIntegerBase`, `TheDeckIsTheDegreeSpectrum` (`ΩS¹ ≃ ℤ`) | L3 |
| `Circle.DoubleCover` | `PhaseCircleDoubleCoverSqrt` (family `S¹ → BAut 2`) | L3 |
| `Circle.SelfCovers` | `SelfCoverPrimeIndecomposable`, `TheLoopsSelfRelationsAreThePrimes` | L4 |
| `Doubling.HSpace`, `Doubling.CayleyDickson` | `TheDoublingKeepsItsFloorExactlyToItsBreak` | L5 |
| `Hopf.Eta`, `Hopf.Nu` | `HopfStemFromDoublingDepth`, `HopfTowerDecomposition` (η, ν) | L5 |
| `Hopf.Pi4S3` | reuse of `π₄(S³) ≃ ℤ/2` | L5 |
| `Hopf.Sigma` | research: σ or a native obstruction | L5 |
| `Couplings.Order` | `CanonicalCouplingOrder` | L6 |
| `Interface.Lean` | statements the Lean side consumes (§6) | — |

## 6. What stays in Lean, and the interface

- **Stays.** Everything analytic: φ as a real, `2 log φ`, the jitterbug's real geometry, scale
  addresses, the ends' exchange on `ℝ` and `ℂ` with its weld at ½, ζ and the spectral reading, the RH
  conditional chains, the physics.
- **Interface.** The two systems share statements, not a kernel. For each pilot capstone the Lean
  side keeps a statement with the same content (for example `Nonempty (Equiv.Perm Leg ≃* ℤ/2)` for
  `Ω (BAut 2) ≃ ℤ/2`), and a table in this document records each pair. Agreement is checked by review,
  since no tool translates between Cubical Agda and Lean.
- **Direction of trust.** Where the two disagree on what is forced, the pilot's version wins, because
  it is stated in RET's own framework (Part II) and Lean's set-level semantics cannot express it.

## 7. Phases and acceptance

| Phase | Scope | Accepted when |
|---|---|---|
| P0 | Toolchain, `agda/cubical` pinned, conventions, CI | a trivial module type-checks in CI |
| P1 | L0 | `isContr Refutation` and the code-universe dichotomy proved; checks (a)–(c) pass |
| P2 | L1 with Lawvere | `Ω (BAut 2) ≃ ℤ/2`; Lawvere instantiated at Q1 and at the swap |
| P3 | L2, L3 | `ΩS¹ ≃ ℤ` reached from the legs through `Susp Bool`; double cover as a family into `BAut 2` |
| P4 | L4 | degree on self-maps of `S¹` is multiplicative; indecomposables are the primes |
| P5 | L5 to ν | η and ν from the Cayley–Dickson construction on H-spaces; `π₄(S³)` reused |
| P6 | L6 | the coupling order with every edge grounded natively |
| P7 | Research | σ (construct it, or prove the doubling cannot produce it natively); the BPQ bridge from `BAut 2` to η |

P1 through P4 are low-risk and give the clearest gains. P5 and P7 are where the pilot could produce
new mathematics, and where it could stall.

## 8. Open questions and risks

1. **σ and the cap.** If the octonionic Hopf fibration cannot be built by the native doubling, RET's
   cap at 𝕆 becomes a theorem about the framework rather than an import of Adams. That would be a
   strong result, and also a hard one.
2. **The two ℤ/2s.** Permutations of two things and the stable η coincide only through BPQ. Until that
   bridge exists natively, the pilot should state Move 5's ℤ/2 as `π₁ (BAut 2)` and not claim it is η.
3. **The weld at ½.** Cubical type theory has the ends' exchange but no midpoint. Whether the weld needs
   the reals is open (L7).
4. **Analysis.** Cubical Agda has no Mathlib-scale analysis; the interface in §6 is a permanent seam,
   not a temporary one.
5. **Tooling.** Cubical Agda's performance on large developments is uneven, and its library is much
   smaller than Mathlib. The pilot is sized at about forty modules for that reason.
6. **Verify before starting.** The `agda/cubical` module paths for `S¹`, suspensions, `π₄(S³)`, the Hopf
   construction and `BAut`/finite types; the current status of the quaternionic and octonionic Hopf
   fibrations in HoTT; and whether any BPQ-type result exists in HoTT.
