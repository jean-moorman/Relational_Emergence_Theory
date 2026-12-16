/-
Copyright (c) 2026 RET program. GPL-3.0.

# RET.Neuro.TheIndexedFaithfulSection — the granular coupling as a family over the address: faithful
  where it conveys, silent where it does not, and therefore not the identity; `transmit` is its
  diagonal fibre, so nothing the unindexed section proves changes

## The gap this closes

`GranularAmbientViewAsPointing.transmit : ℂ → ℂ` is the granular coupling's forward face, and
`transmit_faithful` proves `transmit s = s` — lossless, injective, both registers conserved. That is
the right statement about *what* crosses and it says nothing about *where*, so as a function it is
the identity. `SynapseIsTheMediator` flags the cost against itself: the carry being the identity
means **"it frees no register for anything"**.

Meanwhile the destination structure is already in the coupling graph and absent from the function.
`CA0MirrorGraph`/`EmissionIsIsometric.emission_loci_are_three` give three σ edges, one per view, and
`ScopeIsIndexedByTheVertex.emission_carries_its_tail_scope` shows the pattern: what an edge carries
is computed from its tail and from nothing else. **The three-ness is in the graph and missing from
the map.**

This module supplies the index. It does not weaken `transmit`; `transmit` is recovered as the
diagonal fibre (`transmit_is_the_diagonal_fibre`).

## The index is the address, and the address is the rung's residue

`GranularLevels` makes a level a **digit** of the depth. The destination at rung `k` is therefore not
one digit but the residue carrying every digit through `k`:

```
addressAt k d = d % b^(k+1)
```

and `addressAt_eq_iff_eligible` proves this **is** the routing relation — two depths share an address
at rung `k` exactly when they are `EligibleAt k`. There are `b^(k+1)` destinations
(`address_range`), which at the arbor's rung is `27` (`arbor_has_twenty_seven_destinations`). The
rung's own digit `digitAt k` is the part the finer address adds to the coarser one, which is
`addressAt_truncates`: the coarser address is the finer one truncated.

## The section, and why it is not the identity

```
sect k src tgt s = if addressAt k src = addressAt k tgt then some (transmit s) else none
```

Four things follow, and together they are what "routes" means:

  * **faithful where it conveys** — `sect_conveys_exactly` : the value is `some s`, unchanged,
    exactly when source and target are co-eligible. Nothing is attenuated, scaled or transduced;
    `transmit_faithful` is inherited whole.
  * **silent where it does not** — `sect_declines_exactly`. This is the half `transmit` could not
    state, and it is the reason the family is not the identity map (`sect_is_not_total`).
  * **definedness ignores the content** — `sect_definedness_ignores_content`. Whether the section
    conveys is a fact about the two addresses and about nothing that is being conveyed. This is
    `SameSegmentIsTheArborsRung.neighbouring_ignores_the_modulation` in the section's own terms, and
    it is why no magnitude can buy a delivery: the ban is `DrivenUnit.radial_mismatch_is_drive_proof`
    read here (`no_content_buys_a_delivery`).
  * **and it is live** — `one_closure_moves_the_destination`: a single closure of the target makes a
    co-eligible source ineligible, and `the_destination_returns` gives the period `b^(k+1)`. The
    destination set is not fixed; it rotates, and its period is the same modulus as its resolution.

## Refinement is the descent

`finer_section_implies_coarser` — conveying at rung `k+1` entails conveying at rung `k`; and
`the_refinement_is_strict` exhibits a pair conveyed at `k` and declined at `k+1`. So the sections are
nested exactly as the rungs are, each rung's address a truncation of the next. Descending the rungs
by reading successive digits is the descent through the nested destinations, and the branching is the
modulus.

## Honest scope

F (0-sorry, no `native_decide`, this module): the address and its identification with the eligibility
relation; its range, hence the destination count, and `27` at the arbor's rung; the truncation
relating adjacent rungs; the section and its four properties above; the diagonal fibre recovering
`transmit`; strict refinement; and the rotation with its period.

NOT claimed: that the three σ edges of the coupling graph are the `b` children of a rung. The index
built here is the rung's address and the fan-out is `b` by `address_range`; that this fan-out is the
graph's three σ edges is a further identification and no theorem below uses it.

NOT claimed: any domain content. No domain term occurs in any statement.
-/

import RET.Neuro.SameSegmentIsTheArborsRung
import RET.Convergence.GranularAmbientViewAsPointing
import Mathlib

set_option linter.unusedVariables false

namespace RET.Neuro.TheIndexedFaithfulSection

open RET.Neuro.GranularLevels
  (b b_eq b_pos one_lt_b EligibleAt digitAt finer_implies_coarser coarser_does_not_imply_finer
   b_pow_pos)
open RET.Convergence.GranularAmbientViewAsPointing (transmit transmit_faithful transmit_injective)
open RET.Neuro.SameSegmentIsTheArborsRung (arborRung arborRung_eq_two)

/-! ## §1 — the address at a rung -/

/-- The **address** of a depth at rung `k`: its residue modulo the rung's own modulus, carrying every
digit through `k`. This is the destination — §1 proves it. -/
def addressAt (k : ℕ) (d : ℤ) : ℤ := d % b ^ (k + 1)

theorem one_lt_b_pow (k : ℕ) : 1 < b ^ (k + 1) := by
  rw [b_eq]
  have h3 : (0 : ℤ) < 3 ^ k := pow_pos (by norm_num) k
  have h4 : (1 : ℤ) ≤ 3 ^ k := by omega
  have he : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
  omega

theorem b_pow_ne_zero (k : ℕ) : b ^ (k + 1) ≠ 0 := ne_of_gt (b_pow_pos (k + 1))

/-- **F — THE ADDRESS IS THE DESTINATION.** Two depths share a rung-`k` address exactly when they are
co-eligible there. So indexing by the address is not a labelling placed beside the routing relation —
it is that relation, written as a value. -/
theorem addressAt_eq_iff_eligible (k : ℕ) (a c : ℤ) :
    addressAt k a = addressAt k c ↔ EligibleAt k a c := by
  show a % b ^ (k + 1) = c % b ^ (k + 1) ↔ b ^ (k + 1) ∣ (a - c)
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]

/-- **F — the addresses at rung `k` are exactly the `b^(k+1)` residues.** The destination count is
the rung's modulus, not a fan-out chosen for it. -/
theorem address_range (k : ℕ) (d : ℤ) : 0 ≤ addressAt k d ∧ addressAt k d < b ^ (k + 1) :=
  ⟨Int.emod_nonneg d (b_pow_ne_zero k), Int.emod_lt_of_pos d (b_pow_pos (k + 1))⟩

/-- **F — the coarser address is the finer one truncated.** So the rung's own digit is exactly what
the finer address adds, and descending the rungs is reading successive digits. -/
theorem addressAt_truncates (k : ℕ) (d : ℤ) :
    addressAt (k + 1) d % b ^ (k + 1) = addressAt k d :=
  Int.emod_emod_of_dvd d (pow_dvd_pow b (by omega))

/-! ## §2 — the indexed section -/

/-- **The indexed faithful section** at rung `k`: content is conveyed from a source depth to a target
depth exactly when their addresses agree, and conserved exactly when it is conveyed. -/
noncomputable def sect (k : ℕ) (src tgt : ℤ) (s : ℂ) : Option ℂ :=
  if addressAt k src = addressAt k tgt then some (transmit s) else none

/-- **F — FAITHFUL WHERE IT CONVEYS.** The value delivered is the content itself, unchanged, and it
is delivered exactly on the co-eligible pairs. `transmit_faithful` is inherited whole: nothing is
attenuated, scaled or transduced on the way. -/
theorem sect_conveys_exactly (k : ℕ) (src tgt : ℤ) (s : ℂ) :
    sect k src tgt s = some s ↔ EligibleAt k src tgt := by
  unfold sect
  rw [← addressAt_eq_iff_eligible]
  by_cases h : addressAt k src = addressAt k tgt
  · rw [if_pos h, transmit_faithful]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd hc h⟩

/-- **F — SILENT WHERE IT DOES NOT.** Off the address the section delivers nothing at all. This is
the half the unindexed `transmit` could not state, and it is the whole of the routing. -/
theorem sect_declines_exactly (k : ℕ) (src tgt : ℤ) (s : ℂ) :
    sect k src tgt s = none ↔ ¬ EligibleAt k src tgt := by
  unfold sect
  rw [← addressAt_eq_iff_eligible]
  by_cases h : addressAt k src = addressAt k tgt
  · rw [if_pos h]
    exact ⟨fun hc => absurd hc (by simp), fun hc => absurd h hc⟩
  · rw [if_neg h]
    exact ⟨fun _ => h, fun _ => rfl⟩

/-- **F — whatever it delivers is the content unchanged.** Stated on the output rather than on the
condition: there is no value the section can return other than what it was given. -/
theorem sect_is_faithful_where_defined (k : ℕ) (src tgt : ℤ) (s t : ℂ)
    (h : sect k src tgt s = some t) : t = s := by
  unfold sect at h
  by_cases hc : addressAt k src = addressAt k tgt
  · rw [if_pos hc, transmit_faithful] at h
    exact (Option.some.inj h).symm
  · rw [if_neg hc] at h
    exact absurd h (by simp)

/-- **F — AND IT IS NOT THE IDENTITY.** There are pairs it declines, so the family is not a constant
map on `ℂ` dressed with an index: the index does work. This is what `transmit` alone could not
exhibit. -/
theorem sect_is_not_total (k : ℕ) (s : ℂ) : sect k 0 1 s = none := by
  rw [sect_declines_exactly, ← addressAt_eq_iff_eligible]
  show ¬ ((0 : ℤ) % b ^ (k + 1) = (1 : ℤ) % b ^ (k + 1))
  rw [Int.zero_emod, Int.emod_eq_of_lt (by norm_num) (one_lt_b_pow k)]
  norm_num

/-- **F — `transmit` IS THE DIAGONAL FIBRE.** At a target that is its own source the section
delivers exactly `transmit`, so everything the unindexed section proves is recovered unchanged and
nothing it proves is weakened. The index is added beside `transmit`, not in place of it. -/
theorem transmit_is_the_diagonal_fibre (k : ℕ) (d : ℤ) (s : ℂ) :
    sect k d d s = some (transmit s) := by
  unfold sect; rw [if_pos rfl]

/-! ## §3 — definedness is radial: no content buys a delivery -/

/-- **F — WHETHER IT CONVEYS DOES NOT DEPEND ON WHAT IS CONVEYED.** The condition is a fact about the
two addresses alone. This is `neighbouring_ignores_the_modulation` in the section's own terms: the
radial ladder never reads the isometric register. -/
theorem sect_definedness_ignores_content (k : ℕ) (src tgt : ℤ) (s s' : ℂ) :
    (sect k src tgt s).isSome = (sect k src tgt s').isSome := by
  unfold sect
  by_cases h : addressAt k src = addressAt k tgt
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]

/-- **F — SO NO CONTENT BUYS A DELIVERY.** If the section declines a pair it declines it for every
content whatsoever: an off-address source cannot be made to arrive by sending more. This is
`DrivenUnit.radial_mismatch_is_drive_proof` at the section. -/
theorem no_content_buys_a_delivery (k : ℕ) (src tgt : ℤ) (s : ℂ)
    (h : sect k src tgt s = none) (s' : ℂ) : sect k src tgt s' = none := by
  rw [sect_declines_exactly] at h ⊢
  exact h

/-! ## §4 — refinement: the sections nest as the rungs do -/

/-- **F — conveying at a finer rung entails conveying at the coarser one.** -/
theorem finer_section_implies_coarser (k : ℕ) (src tgt : ℤ) (s : ℂ)
    (h : sect (k + 1) src tgt s = some s) : sect k src tgt s = some s := by
  rw [sect_conveys_exactly] at h ⊢
  exact finer_implies_coarser k src tgt h

/-- **F — and the nesting is strict at every rung.** A pair conveyed at `k` and declined at `k+1`:
the finer rung genuinely routes more selectively, so the ladder is a refinement and not a
re-description. -/
theorem the_refinement_is_strict (k : ℕ) (s : ℂ) :
    ∃ src tgt : ℤ, sect k src tgt s = some s ∧ sect (k + 1) src tgt s = none := by
  obtain ⟨a, c, hk, hk1⟩ := coarser_does_not_imply_finer k
  exact ⟨a, c, (sect_conveys_exactly k a c s).mpr hk,
         (sect_declines_exactly (k + 1) a c s).mpr hk1⟩

/-! ## §5 — the routing is live: the destination rotates, with the rung's own period -/

/-- **F — ONE CLOSURE MOVES THE DESTINATION.** Advancing the target by a single closure makes a
co-eligible source ineligible, at every rung. The destination set is not fixed. -/
theorem one_closure_moves_the_destination (k : ℕ) (src tgt : ℤ) (h : EligibleAt k src tgt) :
    ¬ EligibleAt k src (tgt + 1) := by
  intro h2
  have hd : b ^ (k + 1) ∣ ((src - tgt) - (src - (tgt + 1))) := dvd_sub h h2
  have h1 : (src - tgt) - (src - (tgt + 1)) = 1 := by ring
  rw [h1] at hd
  have := Int.le_of_dvd (by norm_num) hd
  have := one_lt_b_pow k
  omega

/-- **F — stated on the section.** A pair the section conveys is declined one closure later. -/
theorem the_section_moves_with_the_closure (k : ℕ) (src tgt : ℤ) (s : ℂ)
    (h : sect k src tgt s = some s) : sect k src (tgt + 1) s = none := by
  rw [sect_conveys_exactly] at h
  rw [sect_declines_exactly]
  exact one_closure_moves_the_destination k src tgt h

/-- **F — AND IT RETURNS AFTER THE RUNG'S OWN MODULUS.** The destination set cycles with period
`b^(k+1)` — the same number as its resolution. The segment's extent and its period are one number,
here at every rung. -/
theorem the_destination_returns (k : ℕ) (src tgt : ℤ) :
    EligibleAt k src (tgt + b ^ (k + 1)) ↔ EligibleAt k src tgt := by
  show b ^ (k + 1) ∣ (src - (tgt + b ^ (k + 1))) ↔ b ^ (k + 1) ∣ (src - tgt)
  constructor
  · intro h
    have : src - tgt = (src - (tgt + b ^ (k + 1))) + b ^ (k + 1) := by ring
    rw [this]; exact dvd_add h dvd_rfl
  · intro h
    have : src - (tgt + b ^ (k + 1)) = (src - tgt) - b ^ (k + 1) := by ring
    rw [this]; exact dvd_sub h dvd_rfl

/-- **F — the section returns with it.** -/
theorem the_section_returns (k : ℕ) (src tgt : ℤ) (s : ℂ) :
    sect k src (tgt + b ^ (k + 1)) s = some s ↔ sect k src tgt s = some s := by
  rw [sect_conveys_exactly, sect_conveys_exactly]
  exact the_destination_returns k src tgt

/-! ## §6 — the arbor's own instance -/

/-- **F — the arbor's rung has 27 destinations.** `b^(arborRung+1) = 3³`, the trinary's cardinality
one past the granular coupling's forced rank. -/
theorem arbor_has_twenty_seven_destinations : b ^ (arborRung + 1) = 27 := by
  rw [arborRung_eq_two, b_eq]; norm_num

/-- **F — and the arbor's section conveys exactly the same-segment pairs.** -/
theorem arbor_section_is_the_segment (src tgt : ℤ) (s : ℂ) :
    sect arborRung src tgt s = some s ↔ (27 : ℤ) ∣ (src - tgt) := by
  rw [sect_conveys_exactly]
  exact RET.Neuro.SameSegmentIsTheArborsRung.sameSegment_iff src tgt

/-! ## §7 — capstone -/

/-- **F (capstone) — the granular coupling as a family over the address.**

(i) The address at rung `k` is the depth's residue there, and it **is** the routing relation:
two depths share an address exactly when they are co-eligible. There are `b^(k+1)` of them, which at
the arbor's rung is `27`, and the coarser address is the finer one truncated.
(ii) The section conveys the content **unchanged** exactly on the co-eligible pairs, and delivers
**nothing** off them — so it is not the identity, which is what the unindexed `transmit` could not
express.
(iii) Whether it conveys is a fact about the two addresses and not about the content, so no content
buys a delivery.
(iv) `transmit` is the diagonal fibre: everything it proves is recovered unchanged.
(v) The sections nest strictly as the rungs do.
(vi) And the routing is live — one closure moves the destination, and it returns after `b^(k+1)`,
the same modulus as its resolution. -/
theorem the_indexed_faithful_section :
    (∀ (k : ℕ) (a c : ℤ), addressAt k a = addressAt k c ↔ EligibleAt k a c) ∧
    (∀ (k : ℕ) (d : ℤ), 0 ≤ addressAt k d ∧ addressAt k d < b ^ (k + 1)) ∧
    (∀ (k : ℕ) (d : ℤ), addressAt (k + 1) d % b ^ (k + 1) = addressAt k d) ∧
    (∀ (k : ℕ) (src tgt : ℤ) (s : ℂ), sect k src tgt s = some s ↔ EligibleAt k src tgt) ∧
    (∀ (k : ℕ) (src tgt : ℤ) (s : ℂ), sect k src tgt s = none ↔ ¬ EligibleAt k src tgt) ∧
    (∀ (k : ℕ) (s : ℂ), sect k 0 1 s = none) ∧
    (∀ (k : ℕ) (d : ℤ) (s : ℂ), sect k d d s = some (transmit s)) ∧
    (∀ (k : ℕ) (src tgt : ℤ) (s s' : ℂ),
      (sect k src tgt s).isSome = (sect k src tgt s').isSome) ∧
    (∀ (k : ℕ) (s : ℂ), ∃ src tgt : ℤ,
      sect k src tgt s = some s ∧ sect (k + 1) src tgt s = none) ∧
    (∀ (k : ℕ) (src tgt : ℤ), EligibleAt k src tgt → ¬ EligibleAt k src (tgt + 1)) ∧
    (∀ (k : ℕ) (src tgt : ℤ),
      EligibleAt k src (tgt + b ^ (k + 1)) ↔ EligibleAt k src tgt) ∧
    (b ^ (arborRung + 1) = 27) :=
  ⟨addressAt_eq_iff_eligible, address_range, addressAt_truncates,
   sect_conveys_exactly, sect_declines_exactly, sect_is_not_total,
   transmit_is_the_diagonal_fibre, sect_definedness_ignores_content,
   the_refinement_is_strict, one_closure_moves_the_destination,
   the_destination_returns, arbor_has_twenty_seven_destinations⟩

/-! ## Axiom footprint -/

#print axioms one_lt_b_pow
#print axioms addressAt_eq_iff_eligible
#print axioms address_range
#print axioms addressAt_truncates
#print axioms sect_conveys_exactly
#print axioms sect_declines_exactly
#print axioms sect_is_faithful_where_defined
#print axioms sect_is_not_total
#print axioms transmit_is_the_diagonal_fibre
#print axioms sect_definedness_ignores_content
#print axioms no_content_buys_a_delivery
#print axioms finer_section_implies_coarser
#print axioms the_refinement_is_strict
#print axioms one_closure_moves_the_destination
#print axioms the_section_moves_with_the_closure
#print axioms the_destination_returns
#print axioms the_section_returns
#print axioms arbor_has_twenty_seven_destinations
#print axioms arbor_section_is_the_segment
#print axioms the_indexed_faithful_section

end RET.Neuro.TheIndexedFaithfulSection
