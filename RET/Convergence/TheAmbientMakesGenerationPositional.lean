/-
Copyright (c) 2026 RET program. GPL-3.0.

# TheAmbientMakesGenerationPositional — carry the ambient beside the passage, and both poles'
  characterisations and generation itself are theorems rather than supplied predicates

## The arena

`Arena` carries the ambient beside the passage exactly as `CanonicalCouplingOrder.Position` carries
it beside the seven and `CA0Geom.MultiGraph.Vertex` carries `A` beside the trinary, with the
within-predicates excluding it by the same `≠ ambient` clause
(`ScopeIsIndexedByTheVertex.ReceivesFromWithin`). Its data is the ambient, the forward step, and the
passage's placement as a chain with two distinct ends — its positions numbered `0, …, interior + 1`,
each step within the passage advancing the number by one, as the forced order's rank does
(`CanonicalCouplingOrder.rank`, `unique_linearization`). The placement is the arena's definition,
not derived here: a general theorem that a passage's forward step beside the ambient is the successor
relation of a forced linear order is not built (for CA-0, `CanonicalCouplingOrder.Step` is defined as the
rank-successor, so `ca0Arena`'s placement holds by construction). Its two distinct ends are the passage
being neither end of the arrow (`the_passage_separates_the_legs`). That nothing is isolated and that the pure source and the pure sink
are each unique are theorems of it: the chain's first and last positions (`no_isolated`, `unique_source`,
`unique_sink`). `receives`, `sends` and `generates` are computed, not supplied.

## What follows

* **The outside is recovered.** `OnlyTheCascadeGenerates.DepositsOutside` is `¬ SendsWithin (site c)`,
  whose content — *its only outbound leg is the return into the ambient* — is about a position not in
  the passage. With the ambient in the type it is a theorem:

    > **`deposit_reaches_only_the_ambient`** — a position that sends nothing within steps only into
    > the ambient, or into itself;
    > **`source_receives_only_from_the_ambient`** — dually, its only inbound step is the ambient's.

* **Generation is the deposit**, defined positionally, so its uniqueness is the sink's, the chain's
  last position (`unique_generative`), and the two poles are distinct because the chain has two ends
  (the `+ 2` in `place`, through `no_isolated`, `source_ne_sink`); exactly two positions lie outside the
  window (`exactly_two_are_not_window`).
* **An arena transports along any relabelling** (`Arena.relabel`), so nothing about it depends on
  which position is called what.
* **The shipped passage is an arena** (`ca0Arena`), numbered by the forced order's rank, and its derived generation predicate agrees with
  `OnlyTheCascadeGenerates`'s three-clause one at every coupling
  (`ca0_arena_agrees_with_the_shipped_criterion`) — `deposit_alone_is_decisive`, recovered.

`Step` is the **forward passage only**. The return into the ambient is the downward leg and a
different register — `CanonicalCouplingOrder`: *"so it is not a within-step and adds nothing to the
two position bits"* — so `deposit_reaches_only_the_ambient` gets the outside from the carrier's
shape, the ambient being the only position outside the passage, rather than from a second relation.

No domain term occurs in any statement, and no field names an element. 0-sorry, no `native_decide`.
-/

import RET.Convergence.OnlyTheCascadeGenerates
import RET.Philosophy.MinimalityIsTheArrowsTwoEnds
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.TheAmbientMakesGenerationPositional

universe u

/-! ## §1 — the two position bits, stated against an ambient

Both are `ScopeIsIndexedByTheVertex`'s, with the ambient supplied as a parameter rather than named:
a step from the ambient is not a within-step, and neither is a self-loop. -/

variable {Pos : Type u}

/-- **Receives within**: some position other than the ambient, and other than this one, steps into
it. -/
def ReceivesWithin (ambient : Pos) (Step : Pos → Pos → Prop) (p : Pos) : Prop :=
  ∃ q, q ≠ ambient ∧ q ≠ p ∧ Step q p

/-- **Sends within**: it steps into some position other than the ambient and other than itself. -/
def SendsWithin (ambient : Pos) (Step : Pos → Pos → Prop) (p : Pos) : Prop :=
  ∃ q, q ≠ ambient ∧ q ≠ p ∧ Step p q

/-- Both bits are decidable on a finite carrier with a decidable step relation, which is what lets a
concrete passage graph discharge the arena's fields by computation. -/
instance instDecidableReceivesWithin [Fintype Pos] [DecidableEq Pos]
    (ambient : Pos) (Step : Pos → Pos → Prop) [∀ a b, Decidable (Step a b)] (p : Pos) :
    Decidable (ReceivesWithin ambient Step p) := by
  unfold ReceivesWithin; infer_instance

instance instDecidableSendsWithin [Fintype Pos] [DecidableEq Pos]
    (ambient : Pos) (Step : Pos → Pos → Prop) [∀ a b, Decidable (Step a b)] (p : Pos) :
    Decidable (SendsWithin ambient Step p) := by
  unfold SendsWithin; infer_instance

/-! ## §2 — the arena -/

/-- **An arena**: a passage carried beside its ambient. The data is the ambient, the forward step
relation, and the passage's placement as a chain with two distinct ends: its positions are numbered
`0, …, interior + 1`, and a step within the passage advances the number by one. The placement is a
characterization of the passage (the arena's rule); that nothing is isolated and that each pole is
unique are theorems of it (§2b).

Nothing here names an element, and `receives`/`sends`/`generates` are not fields — §3 computes
them. -/
structure Arena (Pos : Type u) where
  /-- the position that is not of the passage. -/
  ambient : Pos
  /-- the forward passage step. The return into the ambient is a different register (see header). -/
  Step : Pos → Pos → Prop
  /-- the number of positions strictly between the passage's two ends. -/
  interior : ℕ
  /-- the passage's positions, numbered along the chain. -/
  place : {p // p ≠ ambient} ≃ Fin (interior + 2)
  /-- a step within the passage advances the number by one. -/
  step_within : ∀ p q : {p // p ≠ ambient}, Step p q ↔ (place q).val = (place p).val + 1

namespace Arena

variable (A : Arena Pos)

/-- Its two position bits. -/
def Receives (p : Pos) : Prop := ReceivesWithin A.ambient A.Step p

def Sends (p : Pos) : Prop := SendsWithin A.ambient A.Step p

/-! ## §2b — the chain's two ends are its poles -/

/-- **F — a position of the passage receives within exactly when its number is not `0`.** -/
theorem receives_iff (p : Pos) (hp : p ≠ A.ambient) :
    A.Receives p ↔ (A.place ⟨p, hp⟩).val ≠ 0 := by
  constructor
  · rintro ⟨q, hq, hqp, hs⟩
    rw [(A.step_within ⟨q, hq⟩ ⟨p, hp⟩)] at hs
    omega
  · intro h
    have hk : (A.place ⟨p, hp⟩).val - 1 < A.interior + 2 := by omega
    set q := A.place.symm ⟨(A.place ⟨p, hp⟩).val - 1, hk⟩ with hqdef
    have hq : A.place q = ⟨(A.place ⟨p, hp⟩).val - 1, hk⟩ := by rw [hqdef, Equiv.apply_symm_apply]
    refine ⟨q.1, q.2, fun he => ?_, ?_⟩
    · have : q = ⟨p, hp⟩ := Subtype.ext he
      rw [this] at hq
      have := congrArg Fin.val hq
      simp only at this
      omega
    · refine (A.step_within q ⟨p, hp⟩).mpr ?_
      rw [hq]
      simp only
      omega

/-- **F — a position of the passage sends within exactly when its number is not the last.** -/
theorem sends_iff (p : Pos) (hp : p ≠ A.ambient) :
    A.Sends p ↔ (A.place ⟨p, hp⟩).val ≠ A.interior + 1 := by
  constructor
  · rintro ⟨q, hq, hqp, hs⟩
    rw [(A.step_within ⟨p, hp⟩ ⟨q, hq⟩)] at hs
    have := (A.place ⟨q, hq⟩).isLt
    omega
  · intro h
    have hk : (A.place ⟨p, hp⟩).val + 1 < A.interior + 2 := by
      have := (A.place ⟨p, hp⟩).isLt; omega
    set q := A.place.symm ⟨(A.place ⟨p, hp⟩).val + 1, hk⟩ with hqdef
    have hq : A.place q = ⟨(A.place ⟨p, hp⟩).val + 1, hk⟩ := by rw [hqdef, Equiv.apply_symm_apply]
    refine ⟨q.1, q.2, fun he => ?_, ?_⟩
    · have : q = ⟨p, hp⟩ := Subtype.ext he
      rw [this] at hq
      have := congrArg Fin.val hq
      simp only at this
      omega
    · refine (A.step_within ⟨p, hp⟩ q).mpr ?_
      rw [hq]

/-- **F — NOTHING IN THE PASSAGE IS ISOLATED**: no number is both the first and the last. -/
theorem no_isolated : ∀ p, p ≠ A.ambient → A.Receives p ∨ A.Sends p := by
  intro p hp
  rw [A.receives_iff p hp, A.sends_iff p hp]
  omega

/-- **F — EXACTLY ONE POSITION OF THE PASSAGE RECEIVES NOTHING WITHIN** — the pure source, the first
of the chain. -/
theorem unique_source : ∃! p, p ≠ A.ambient ∧ ¬ A.Receives p := by
  refine ⟨(A.place.symm 0).1, ⟨(A.place.symm 0).2, ?_⟩, ?_⟩
  · rw [A.receives_iff _ (A.place.symm 0).2]
    simp
  · rintro y ⟨hy, hr⟩
    rw [A.receives_iff y hy, not_not] at hr
    have : A.place ⟨y, hy⟩ = 0 := Fin.ext hr
    rw [← this, Equiv.symm_apply_apply]

/-- **F — EXACTLY ONE POSITION OF THE PASSAGE SENDS NOTHING WITHIN** — the pure sink, the last of the
chain. -/
theorem unique_sink : ∃! p, p ≠ A.ambient ∧ ¬ A.Sends p := by
  refine ⟨(A.place.symm (Fin.last _)).1, ⟨(A.place.symm (Fin.last _)).2, ?_⟩, ?_⟩
  · rw [A.sends_iff _ (A.place.symm (Fin.last _)).2]
    simp
  · rintro y ⟨hy, hs⟩
    rw [A.sends_iff y hy, not_not] at hs
    have : A.place ⟨y, hy⟩ = Fin.last _ := Fin.ext hs
    rw [← this, Equiv.symm_apply_apply]

/-- **F — THE PASSAGE IS NOT AN END OF THE ARROW, AND IT SEPARATES THE TWO LEGS.** Its two distinct
ends (the `+ 2` in `place`) are exactly what `MinimalityIsTheArrowsTwoEnds` asks of a carrier that is
neither the arrow's source nor its sink. A separating map is, e.g., the one sending the forward leg to
the chain's first position and the return leg to its last. -/
theorem the_passage_separates_the_legs :
    RET.Philosophy.MinimalityIsTheArrowsTwoEnds.Separates {p // p ≠ A.ambient} ∧
      ¬ RET.Philosophy.MinimalityIsTheArrowsTwoEnds.IsAnEnd {p // p ≠ A.ambient} := by
  letI : Fintype {p // p ≠ A.ambient} := Fintype.ofEquiv _ A.place.symm
  have hsep : RET.Philosophy.MinimalityIsTheArrowsTwoEnds.Separates {p // p ≠ A.ambient} := by
    refine ⟨fun l => if l = RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.forward
      then A.place.symm 0 else A.place.symm (Fin.last _), ?_⟩
    simp only [if_pos rfl, if_neg (by decide : RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.back ≠
      RET.Philosophy.TheTwoLegsAreTheMinimalBinary.Leg.forward)]
    intro h
    have := congrArg Fin.val (A.place.symm.injective h)
    simp at this
  exact ⟨hsep, (RET.Philosophy.MinimalityIsTheArrowsTwoEnds.separates_iff_not_an_end _).mp hsep⟩

/-- A position **mediates** when it does both. -/
def Mediates (p : Pos) : Prop := A.Receives p ∧ A.Sends p

/-- A position **deposits outside** when nothing of the passage receives its forward step. -/
def DepositsOutside (p : Pos) : Prop := ¬ A.Sends p

/-- **Generation, derived.** A position of the passage whose output leaves it. This is not a field:
`OnlyTheCascadeGenerates.deposit_alone_is_decisive` is the reason the deposit clause alone carries
the uniqueness, and §4 proves that uniqueness here. -/
def Generative (p : Pos) : Prop := p ≠ A.ambient ∧ A.DepositsOutside p

/-! ## §3 — the two pole characterisations, which were prose -/

/-- **F — THE OUTSIDE, RECOVERED. A position that sends nothing within steps only into the ambient,
or into itself.** This is the sentence `DepositsOutside`'s docstring carries — *its only outbound leg
is the return into the ambient* — and with the ambient in the type it is a theorem rather than a
gloss. Nothing about a return relation is used: the "outside" comes from the carrier's shape. -/
theorem deposit_reaches_only_the_ambient {p q : Pos} (h : A.DepositsOutside p) (hs : A.Step p q) :
    q = A.ambient ∨ q = p := by
  by_contra hc
  push_neg at hc
  exact h ⟨q, hc.1, hc.2, hs⟩

/-- **F — and dually: a position that receives nothing within is stepped into only by the ambient, or
by itself.** The bedrock's pole-ness, for the same reason and by the same three lines. -/
theorem source_receives_only_from_the_ambient {p q : Pos} (h : ¬ A.Receives p) (hs : A.Step q p) :
    q = A.ambient ∨ q = p := by
  by_contra hc
  push_neg at hc
  exact h ⟨q, hc.1, hc.2, hs⟩

/-! ## §4 — generation is unique, and the poles are two -/

/-- **F — THE GENERATIVE POSITION IS UNIQUE.** Generation is the deposit, so its uniqueness is the
sink's, which is the chain's last position (`unique_sink`). -/
theorem unique_generative : ∃! p, A.Generative p := A.unique_sink

/-- **F — the two poles are distinct**: a position that was both would receive nothing and send
nothing, and nothing is isolated because the chain has two distinct ends (the `+ 2` in `place`). -/
theorem source_ne_sink {a b : Pos} (ha : a ≠ A.ambient ∧ ¬ A.Receives a)
    (hb : b ≠ A.ambient ∧ ¬ A.Sends b) : a ≠ b := by
  intro h
  subst h
  rcases A.no_isolated a ha.1 with hr | hs
  · exact ha.2 hr
  · exact hb.2 hs

/-- **F — and neither pole is the ambient**, so the passage genuinely has two ends beside it. -/
theorem poles_are_not_the_ambient {a b : Pos} (ha : a ≠ A.ambient ∧ ¬ A.Receives a)
    (hb : b ≠ A.ambient ∧ ¬ A.Sends b) : a ≠ A.ambient ∧ b ≠ A.ambient :=
  ⟨ha.1, hb.1⟩

/-! ## §5 — the window, and the `5 + 2` split -/

/-- A position is **in the window** when it both receives and sends within. -/
def inWindow (p : Pos) : Prop := A.Receives p ∧ A.Sends p

/-- **F — THE `5 + 2` SPLIT, with the ambient set aside.** Exactly two positions of the passage lie
outside the window — the pure source and the pure sink, the chain's two ends — and they are distinct;
at seven positions this is the five-window with its two poles. -/
theorem exactly_two_are_not_window :
    ∃ a b : Pos, a ≠ b ∧ ∀ p, p ≠ A.ambient → (¬ A.inWindow p ↔ (p = a ∨ p = b)) := by
  obtain ⟨a, ha, hauniq⟩ := A.unique_source
  obtain ⟨b, hb, hbuniq⟩ := A.unique_sink
  refine ⟨a, b, A.source_ne_sink ha hb, fun p hp => ?_⟩
  constructor
  · intro hw
    rcases not_and_or.mp hw with h | h
    · exact Or.inl (hauniq p ⟨hp, h⟩)
    · exact Or.inr (hbuniq p ⟨hp, h⟩)
  · rintro (rfl | rfl)
    · exact fun hw => ha.2 hw.1
    · exact fun hw => hb.2 hw.2

/-- **F — the generative position is not in the window.** It is a pole, by its own definition. -/
theorem generator_is_a_pole {p : Pos} (hg : A.Generative p) : ¬ A.inWindow p :=
  fun hw => hg.2 hw.2

end Arena

/-! ## §6 — the transport: an arena cannot see its own labelling -/

/-- **F — the receiving bit transports along a relabelling.** -/
theorem receives_relabel (A : Arena Pos) {Pos' : Type u} (e : Pos ≃ Pos') (p : Pos') :
    ReceivesWithin (e A.ambient) (fun x y => A.Step (e.symm x) (e.symm y)) p
      ↔ A.Receives (e.symm p) := by
  constructor
  · rintro ⟨q, hq, hqp, hs⟩
    exact ⟨e.symm q, fun h => hq (by rw [← e.apply_symm_apply q, h]),
      fun h => hqp (by rw [← e.apply_symm_apply q, h, e.apply_symm_apply]), hs⟩
  · rintro ⟨q, hq, hqp, hs⟩
    refine ⟨e q, fun h => hq (e.injective h), fun h => hqp ?_, by simpa using hs⟩
    rw [← e.symm_apply_apply q, h]

/-- **F — and so does the sending bit.** -/
theorem sends_relabel (A : Arena Pos) {Pos' : Type u} (e : Pos ≃ Pos') (p : Pos') :
    SendsWithin (e A.ambient) (fun x y => A.Step (e.symm x) (e.symm y)) p
      ↔ A.Sends (e.symm p) := by
  constructor
  · rintro ⟨q, hq, hqp, hs⟩
    exact ⟨e.symm q, fun h => hq (by rw [← e.apply_symm_apply q, h]),
      fun h => hqp (by rw [← e.apply_symm_apply q, h, e.apply_symm_apply]), hs⟩
  · rintro ⟨q, hq, hqp, hs⟩
    refine ⟨e q, fun h => hq (e.injective h), fun h => hqp ?_, by simpa using hs⟩
    rw [← e.symm_apply_apply q, h]

/-- **F — AN ARENA TRANSPORTS ALONG ANY RELABELLING.** Nothing about an arena depends on which
position is called what: the structure does not see the labelling
(`TheSeptetIsForcedTheLabellingIsNot`). -/
def Arena.relabel (A : Arena Pos) {Pos' : Type u} (e : Pos ≃ Pos') : Arena Pos' where
  ambient := e A.ambient
  Step := fun x y => A.Step (e.symm x) (e.symm y)
  interior := A.interior
  place := (e.symm.subtypeEquiv (fun x => not_congr (Equiv.symm_apply_eq e).symm)).trans A.place
  step_within := fun p q =>
    A.step_within (e.symm.subtypeEquiv (fun x => not_congr (Equiv.symm_apply_eq e).symm) p)
      (e.symm.subtypeEquiv (fun x => not_congr (Equiv.symm_apply_eq e).symm) q)

/-! ## §7 — the CA-0 arena -/

open RET.Convergence.CanonicalCouplingOrder
  (Coupling Position Step ReceivesWithin SendsWithin rank site irc_receives_nothing_within
   integration_sends_nothing_within)

/-- A position's number along the forced passage: the rank of the coupling sitting there
(`positionRank_site`); the ambient's value is not used. -/
def positionRank : Position → ℕ
  | .ambient => 0
  | .irc => rank .irc
  | .gcc => rank .gcc
  | .granular => rank .granular
  | .phase => rank .phase
  | .internal => rank .internal
  | .crossView => rank .crossView
  | .integration => rank .integration

theorem positionRank_lt : ∀ p : Position, positionRank p < 7 := by decide

/-- **F — a coupling's site is numbered by the coupling's rank.** -/
theorem positionRank_site (c : Coupling) : positionRank (site c) = rank c := by cases c <;> rfl

/-- The passage's positions, numbered by the forced order's rank. -/
noncomputable def ca0Place : {p : Position // p ≠ Position.ambient} ≃ Fin 7 :=
  Equiv.ofBijective (fun p => ⟨positionRank p.1, positionRank_lt p.1⟩)
    (by decide)

/-- **F — THE SHIPPED PASSAGE IS AN ARENA.** The ambient is `CanonicalCouplingOrder.Position.ambient`,
the step relation is the shipped forward passage, and its positions are numbered by the forced order's
rank (`CanonicalCouplingOrder.rank`, pinned by `unique_linearization`). `CanonicalCouplingOrder.Step`
is defined as the rank-successor, so the placement holds by construction. -/
noncomputable def ca0Arena : Arena Position where
  ambient := Position.ambient
  Step := Step
  interior := 5
  place := ca0Place
  step_within := by
    intro p q
    show Step p.1 q.1 ↔ positionRank q.1 = positionRank p.1 + 1
    revert p q
    decide

/-- **F — the CA-0 arena's generative position is the terminal cascade**, computed from the arena
rather than read off a name. -/
theorem ca0_generative_is_integration :
    ca0Arena.Generative Position.integration := by
  refine ⟨by decide, ?_⟩
  exact integration_sends_nothing_within

/-- **F — and it is the only one.** -/
theorem ca0_unique_generative : ∃! p : Position, ca0Arena.Generative p :=
  ca0Arena.unique_generative

/-- **F — THE ARENA COMPUTES THE SHIPPED CRITERION, not a parallel one.** A coupling is generative
in `OnlyTheCascadeGenerates`'s sense exactly when its site is generative in the arena's. Decided over
the seven, so the rewrite is not a look-alike: the derived predicate and the shipped three-clause one
pick out the same coupling, and the arena's version needs neither the arrivals clause nor the scope
clause to do it — which is `deposit_alone_is_decisive`, recovered on the arena. -/
theorem ca0_arena_agrees_with_the_shipped_criterion (c : RET.Convergence.CanonicalCouplingOrder.Coupling) :
    ca0Arena.Generative (RET.Convergence.CanonicalCouplingOrder.site c) ↔
      RET.Convergence.OnlyTheCascadeGenerates.Generative c := by
  rw [RET.Convergence.OnlyTheCascadeGenerates.generative_iff_integration]
  constructor
  · rintro ⟨-, hd⟩
    exact (RET.Convergence.OnlyTheCascadeGenerates.deposit_alone_is_decisive c).mp hd
  · intro h
    exact ⟨RET.Convergence.CanonicalCouplingOrder.ambient_is_not_a_coupling c,
      (RET.Convergence.OnlyTheCascadeGenerates.deposit_alone_is_decisive c).mpr h⟩

/-! ## §8 — capstone -/

/-- **F (capstone) — the ambient makes generation positional.**

(i) An arena carries the ambient beside the passage, with the within-predicates excluding it by the
`≠ ambient` clause the CA-0 skeleton uses; `receives`, `sends` and `generates` are computed from it
rather than supplied.
(ii) With the ambient in the type both pole characterisations are theorems: a position that sends
nothing within steps only into the ambient or itself, and dually. These are the sentences the
substrate carries in prose, and each is three lines.
(iii) Generation is the deposit, so its uniqueness is the sink's and needs no separate argument, and
the two poles are distinct because the chain has two ends.
(iv) Exactly two positions of the passage lie outside the window, the chain's two ends.
(v) An arena transports along any relabelling.
(vi) And the shipped CA-0 passage is an arena, whose derived generation predicate agrees with
`OnlyTheCascadeGenerates`'s three-clause one at every coupling. -/
theorem the_ambient_makes_generation_positional :
    (∀ (P : Type u) (A : Arena P) (p q : P), A.DepositsOutside p → A.Step p q →
      q = A.ambient ∨ q = p) ∧
    (∀ (P : Type u) (A : Arena P) (p q : P), ¬ A.Receives p → A.Step q p →
      q = A.ambient ∨ q = p) ∧
    (∀ (P : Type u) (A : Arena P), ∃! p, A.Generative p) ∧
    (∀ (P : Type u) (A : Arena P), ∃ a b : P, a ≠ b ∧
      ∀ p, p ≠ A.ambient → (¬ A.inWindow p ↔ (p = a ∨ p = b))) ∧
    (∃! p : Position, ca0Arena.Generative p) ∧
    (∀ c : RET.Convergence.CanonicalCouplingOrder.Coupling,
      ca0Arena.Generative (RET.Convergence.CanonicalCouplingOrder.site c) ↔
        RET.Convergence.OnlyTheCascadeGenerates.Generative c) :=
  ⟨fun _ A _ _ h hs => A.deposit_reaches_only_the_ambient h hs,
   fun _ A _ _ h hs => A.source_receives_only_from_the_ambient h hs,
   fun _ A => A.unique_generative,
   fun _ A => A.exactly_two_are_not_window,
   ca0_unique_generative,
   ca0_arena_agrees_with_the_shipped_criterion⟩

/-! ## Axiom footprint -/

#print axioms Arena.deposit_reaches_only_the_ambient
#print axioms Arena.source_receives_only_from_the_ambient
#print axioms Arena.receives_iff
#print axioms Arena.sends_iff
#print axioms Arena.no_isolated
#print axioms Arena.unique_source
#print axioms Arena.unique_sink
#print axioms Arena.the_passage_separates_the_legs
#print axioms Arena.unique_generative
#print axioms Arena.source_ne_sink
#print axioms Arena.exactly_two_are_not_window
#print axioms Arena.generator_is_a_pole
#print axioms receives_relabel
#print axioms sends_relabel
#print axioms Arena.relabel
#print axioms ca0Arena
#print axioms ca0_generative_is_integration
#print axioms positionRank_site
#print axioms ca0Arena
#print axioms ca0_unique_generative
#print axioms ca0_arena_agrees_with_the_shipped_criterion
#print axioms the_ambient_makes_generation_positional

end RET.Convergence.TheAmbientMakesGenerationPositional
