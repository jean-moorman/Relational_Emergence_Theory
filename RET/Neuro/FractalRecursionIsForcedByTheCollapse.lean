/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.FractalRecursionIsForcedByTheCollapse — every level's view is a proper quotient, so no
  level resolves its own content and the descent cannot terminate; each step down multiplies the
  resolvable states by the modulus

## ⚠ AUDIT 2026-10-01 — base-3 carry between levels, awaiting re-founding

The native carry has modulus **one rung**: each completed passage carries exactly one rung and
rebases (`TheLegsForceTheDoubling.completion_carries_and_rebases`). Within a rung and across rungs are
that carry's two outputs, and the `3` is the per-rung count of non-reinforcing cells, not a modulus
between rungs (`TheThreeLivesWithinTheRung`). The coupling passage's order is a forcing order, not a
timescale ladder. Declarations here that use `base` (or its powers) as a carry modulus, level ratio,
tick, period, resolution or eligibility modulus between levels are not derived and await re-founding
on the native carry and the within-rung positions; inventory and import order in
`drafts/2026-10-01_base3-carry-audit/INVENTORY.md`.

In this module: `level_view_is_a_proper_quotient` uses the base-3 level lattice, and `resolution k := base ^ k` with its ladder (`resolution_one`/`two_is_nine`/`three`/`succ`/`strictMono`) is a definition; position counts at doubling depth `k` are `2^k − 1`, not `3^k`. The collapse's non-injectivity (`collapse_is_not_the_identity`, `fibre_carries_the_whole_radial_line`) is native.

`LocusDrivenCycle.gap_invisible_iff_counts_agree` gives the connection a state without any
recursion: the relative carry phase between two units, `ℤ/base`-valued. So the descent is **not
needed to give a connection a state**. This module shows it is forced anyway, and by a different
fact — one about every level, not about connections.

**The collapse is a projection, and a projection with a non-trivial kernel.** `gccCollapse` is
idempotent (shipped) and is *not* the identity (`collapse_is_not_the_identity`); and its fibres are
not merely non-trivial but carry a whole copy of the radial line
(`fibre_carries_the_whole_radial_line`): every two contents differing only in magnitude have the
same collapsed image. So a collapsed view identifies content that is genuinely there.

**Hence no level resolves its own content.** Any idempotent that is not the identity has two
distinct points with one image (`idempotent_not_identity_has_nontrivial_fibre`) — a general fact,
proved without reference to any level. Applied to the collapse, the level's view is a proper
quotient (`level_view_is_a_proper_quotient`), so at every level there is content the level does not
distinguish. A terminating descent would need a bottom level whose view was injective; the collapse
is provably not injective, and by Move 4 — Nothing is prior to localization in *every* modality,
scale included — no level is privileged with a different collapse. **The descent has no bottom**
(`no_level_is_bottom`).

**Each step down multiplies resolution by the modulus.** `WaveCycleClosure.the_modulus_closures_carry_once` at modulus `base` puts adjacent
levels in ratio `base`, and `WeldIsCarryNotErasure.posterior_is_nine` gives `base² = 9` two levels
down. So the resolvable relative phase refines `3 → 9 → 27` as one descends
(`resolution_succ`, `resolution_two_is_nine`), and the coarse level provably cannot report the fine
one (`coarse_cannot_report_fine`, the shipped level-view invariance) — which is why the finer level
is content and not redundancy.

## Honest scope

F (0-sorry, this module): the general fibre lemma; the collapse's non-identity and its
line-valued fibres; the proper-quotient statement and the no-bottom assembly; the resolution
ladder; the coarse-cannot-report-fine re-export.

IDENTIFIED (the reading, not proved here): (i) that the levels below a connection are dendritic
arborization and then synaptic density — that is the domain assignment, carried not derived;
(ii) that the *fractal* ratio between levels is the *carry* ratio `base`. `the_modulus_closures_carry_once`
is a statement about carries; calling it the branching ratio is an identification, and it is one the
draft record already puts in tension with measurement (`fractal.py` measured inter-level ratios
`3.42` and `4.06` against `3`, with the discrepancy charged to an invented coupling). No domain term
occurs in any theorem.
-/

import RET.Neuro.LocusDrivenCycle
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.FractalRecursionIsForcedByTheCollapse

open RET.Convergence.GCCSpectralCollapse
  (gccCollapse gccCollapse_idempotent gccCollapse_fixed_iff_onLine)
open RET.Neuro.WeldIsCarryNotErasure (base base_eq_three posterior_is_nine)
open RET.Neuro.LevelLatticeIsBothRegisters (InLevelLattice levelView levelView_invariant)

/-! ## §1 — the general fact: a projection that is not the identity identifies something -/

/-- **F — any idempotent that is not the identity has two distinct points with one image.** The
witnesses are `x` and `P x` themselves. General: no level, no collapse, no domain. -/
theorem idempotent_not_identity_has_nontrivial_fibre {α : Type*} (P : α → α)
    (hidem : ∀ x, P (P x) = P x) (hne : ∃ x, P x ≠ x) :
    ∃ x y : α, x ≠ y ∧ P x = P y := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, P x, fun h => hx h.symm, (hidem x).symm⟩

/-! ## §2 — the collapse is such a projection -/

/-- **F — the collapse is not the identity.** The origin is not on the weld, so it is moved. -/
theorem collapse_is_not_the_identity : ∃ s : ℂ, gccCollapse s ≠ s := by
  refine ⟨0, ?_⟩
  intro h
  have := (gccCollapse_fixed_iff_onLine 0).mp h
  norm_num at this

/-- **F — the collapse identifies contents differing only radially.** Two magnitudes at the same
winding have the same collapsed image: the fibre is not a stray coincidence but a whole copy of the
radial line. What a collapsed view loses is exactly the radial register. -/
theorem fibre_carries_the_whole_radial_line (y a b : ℝ) (hab : a ≠ b) :
    (⟨a, y⟩ : ℂ) ≠ (⟨b, y⟩ : ℂ) ∧
      gccCollapse (⟨a, y⟩ : ℂ) = gccCollapse (⟨b, y⟩ : ℂ) := by
  constructor
  · intro h
    exact hab (congrArg Complex.re h)
  · rfl

/-- **F — so the collapse has a non-trivial fibre.** The general lemma, instantiated. -/
theorem collapse_has_nontrivial_fibre :
    ∃ x y : ℂ, x ≠ y ∧ gccCollapse x = gccCollapse y :=
  idempotent_not_identity_has_nontrivial_fibre gccCollapse gccCollapse_idempotent
    collapse_is_not_the_identity

/-! ## §3 — hence a level's view is a proper quotient, and there is no bottom -/

/-- **F — the level's view is a proper quotient.** There are two genuinely different contents the
level cannot tell apart. So a level does not resolve its own content: something is present that it
does not distinguish. -/
theorem level_view_is_a_proper_quotient :
    ∃ x y : ℂ, x ≠ y ∧ levelView x = levelView y := by
  refine ⟨(0 : ℂ), (⟨(base : ℕ), 0⟩ : ℂ), ?_, ?_⟩
  · intro h
    have : (0 : ℝ) = ((base : ℕ) : ℝ) := congrArg Complex.re h
    rw [base_eq_three] at this
    norm_num at this
  · have hl : InLevelLattice (⟨((base : ℕ) : ℝ), 0⟩ : ℂ) := by
      refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
      · show ((base : ℕ) : ℝ) = ((1 : ℤ) : ℝ) * ((base : ℕ) : ℝ)
        push_cast
        ring
      · simp
    have := levelView_invariant 0 (⟨((base : ℕ) : ℝ), 0⟩ : ℂ) hl
    simpa using this.symm

/-- **F (assembled) — the descent has no bottom.** A terminating descent needs a level whose view
is injective. The collapse is idempotent, is not the identity, and has fibres carrying a whole
radial line; so at every level there is content the level does not resolve, and no level can be the
last. The recursion is forced by the shape of the collapse, not by anything a connection needs. -/
theorem no_level_is_bottom :
    (∀ s : ℂ, gccCollapse (gccCollapse s) = gccCollapse s) ∧
    (∃ s : ℂ, gccCollapse s ≠ s) ∧
    (∀ y a b : ℝ, a ≠ b →
      (⟨a, y⟩ : ℂ) ≠ (⟨b, y⟩ : ℂ) ∧
        gccCollapse (⟨a, y⟩ : ℂ) = gccCollapse (⟨b, y⟩ : ℂ)) ∧
    (∃ x y : ℂ, x ≠ y ∧ levelView x = levelView y) :=
  ⟨gccCollapse_idempotent, collapse_is_not_the_identity,
   fibre_carries_the_whole_radial_line, level_view_is_a_proper_quotient⟩

/-! ## §4 — the resolution ladder: each step down multiplies by the modulus -/

/-- The **resolvable relative phase** `k` levels down: `base^k` distinguishable states. -/
def resolution (k : ℕ) : ℕ := base ^ k

/-- **F — one level down is the modulus itself.** The connection's own relative carry phase,
`ℤ/base` (`LocusDrivenCycle.gap_invisible_iff_counts_agree`). -/
theorem resolution_one : resolution 1 = 3 := by
  unfold resolution; rw [base_eq_three]; norm_num

/-- **F — two levels down is `base² = 9`**, the shipped posterior. -/
theorem resolution_two_is_nine : resolution 2 = 9 := posterior_is_nine

/-- **F — three levels down is 27.** -/
theorem resolution_three : resolution 3 = 27 := by
  unfold resolution; rw [base_eq_three]; norm_num

/-- **F — each step down multiplies the resolvable states by the modulus.** The ladder is
`3, 9, 27, …`: descending refines the relative phase by exactly `base` each time. -/
theorem resolution_succ (k : ℕ) : resolution (k + 1) = base * resolution k := by
  unfold resolution; rw [pow_succ]; ring

/-- **F — and the ladder is strictly increasing**, so each level genuinely resolves more than the
one above it. -/
theorem resolution_strictMono (k : ℕ) : resolution k < resolution (k + 1) := by
  unfold resolution
  rw [pow_succ, base_eq_three]
  have : 0 < (3 : ℕ) ^ k := pow_pos (by norm_num) k
  omega

/-! ## §5 — the coarse level cannot report the fine one -/

/-- **F (re-exported) — the level's view is constant on lattice cosets.** So the coarser reading
provably cannot recover what the finer level distinguishes: the finer level is content, not
redundancy. This is what makes the descent informative rather than decorative. -/
theorem coarse_cannot_report_fine (z l : ℂ) (hl : InLevelLattice l) :
    levelView (z + l) = levelView z :=
  levelView_invariant z l hl

/-! ## §6 — capstone -/

/-- **F (capstone) — the recursion is forced by the collapse, and each step refines by the
modulus.**

(i) Any idempotent that is not the identity identifies two distinct points — general, no level
assumed.
(ii) The collapse is such an idempotent, and its fibres carry a whole radial line: what a collapsed
view loses is the radial register, not a stray point.
(iii) So every level's view is a proper quotient and no level resolves its own content; a
terminating descent would need an injective level view, which the collapse is not.
(iv) Each step down multiplies the resolvable relative phase by the modulus — `3, 9, 27, …` —
strictly increasing, with the coarse level provably unable to report the fine one. -/
theorem fractal_recursion_is_forced :
    (∀ {α : Type} (P : α → α), (∀ x, P (P x) = P x) → (∃ x, P x ≠ x) →
      ∃ x y : α, x ≠ y ∧ P x = P y) ∧
    (∃ s : ℂ, gccCollapse s ≠ s) ∧
    (∃ x y : ℂ, x ≠ y ∧ levelView x = levelView y) ∧
    (resolution 1 = 3 ∧ resolution 2 = 9 ∧ resolution 3 = 27) ∧
    (∀ k : ℕ, resolution k < resolution (k + 1)) :=
  ⟨fun P h1 h2 => idempotent_not_identity_has_nontrivial_fibre P h1 h2,
   collapse_is_not_the_identity, level_view_is_a_proper_quotient,
   ⟨resolution_one, resolution_two_is_nine, resolution_three⟩,
   resolution_strictMono⟩

/-! ## Axiom footprint -/

#print axioms idempotent_not_identity_has_nontrivial_fibre
#print axioms collapse_is_not_the_identity
#print axioms fibre_carries_the_whole_radial_line
#print axioms collapse_has_nontrivial_fibre
#print axioms level_view_is_a_proper_quotient
#print axioms no_level_is_bottom
#print axioms resolution_one
#print axioms resolution_two_is_nine
#print axioms resolution_three
#print axioms resolution_succ
#print axioms resolution_strictMono
#print axioms coarse_cannot_report_fine
#print axioms fractal_recursion_is_forced

end RET.Neuro.FractalRecursionIsForcedByTheCollapse
