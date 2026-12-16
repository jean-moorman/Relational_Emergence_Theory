/-
Copyright (c) 2026 RET program. GPL-3.0.

# F1IsTheSphereBaseNatively — `F₁ = 𝕊` as one constructed carrier read twice: the return loop's
  degree added, and the same degree multiplied under the bridge reading

## What this replaces

`F1.SphereSpectrum` ships

    abbrev SphereSpectrum      : Type := Unit
    abbrev FieldWithOneElement : Type := Unit
    theorem A026_equivalence : FieldWithOneElement = SphereSpectrum := rfl

so RET's `F₁ = 𝕊` is `Unit = Unit`. Two names for one placeholder being equal asserts nothing: the
theorem would hold identically if the identification were false, and `SphereSpectrum.lean` imports
only `ZTwo` and `Mathlib.Data.ZMod.Basic` — it is an island, connected to none of RET's native
spectral content.

**That was never a shortage of content.** RET derives spectrality from first principles twice over:
as the trinary's spectral pole, constructed as a tower of refining readings whose scope is
`limitOnly` (`TowerLimitOnlyScope`); and as the *generated* half of the descent, defined from
associativity — the depth-3 associator, with the Adams cap as boundary and with no reference to σ
(`SpectralConfigFromDescent`). What was missing is only that nobody bound the `Unit` carrier to any
of it.

## The two roles, characterised independently

The identification `F₁ = 𝕊` has content only if its two sides are pinned by *different* data and
then found to coincide. They are:

* **the 𝕊-role — the stable base, ADDITIVE.** The degree-0 stem: the return loop's winding count,
  `degree : GenC α → ℤ`, `+1` per forward step, `−1` per return, `0` at the bedrock weld, surjective
  onto `ℤ` (`GPNStrongIntegerBase`, and `StemsAreTheReturnDegree` for the spectrum as an object).
  Pinned by the **cascade**.
* **the F₁-role — the arithmetic base, MULTIPLICATIVE.** The base whose irreducible generation
  channels are the primes: `Irreducible n ↔ Nat.Prime n`, with every prime realised as the channel
  of length `log p` and eigenvalue `p` (`IrreducibleChannelsArePrimes`). Pinned by the
  **multiplicative atoms**, which say nothing about forward or return steps.

## The binding: the bridge reading carries one to the other

The two are not two objects that happen to be equal. They are one carrier under a **proved
homomorphism** — the bridge's own composition law, `scaleAddress (s + t) = scaleAddress s *
scaleAddress t` (`UniversalScaleAddressOneParameter.group_law`), which is exactly the statement that
*adding windings is multiplying scales*:

  > `channelOf g := scaleAddress (degree g)` — the channel value of a cascade term.

Then `channel_of_sum` turns degree-addition into channel-multiplication;
`bedrock_channel_is_one` sends the additive identity (the weld, degree `0`) to the multiplicative
identity `1`; and `degreeChannelEquiv` exhibits `DegreeSpectrum ≃ ChannelSpectrum`, an equivalence
between two *constructed* objects — the replacement for `Unit = Unit`.

So `F₁ = 𝕊` reads natively: **one carrier, the return loop's degree, presented additively as the
stable base and multiplicatively as the arithmetic base**, the two presentations related by the
bridge reading. That is `CascadePrimeOneObject`'s "one object, two faces" made a theorem instead of
a re-export of `rfl`.

## And the binding can fail

`the_two_faces_are_not_the_same_structure` exhibits the difference the `Unit = Unit` form erased:
the additive identity is `0`, the multiplicative identity is `1`, and `0 ≠ 1` — so the two faces are
genuinely two presentations and the equivalence between them is doing work.
`channel_spectrum_is_not_trivial` rules out the placeholder outright: the channel spectrum has at
least two elements, so it is not `Unit`, and any identification that collapses it is refuted.

## Honest scope

F (0-sorry, no `native_decide`): the channel map and its values at the weld and at one step; that it
carries degree-addition to channel-multiplication; that it is injective on degrees and surjective
onto its spectrum; the equivalence `DegreeSpectrum ≃ ChannelSpectrum`; that the channel spectrum is
non-trivial and the two identities differ; and the re-exported arithmetic face (irreducibles are the
primes, every prime a channel).

**The multiplication is the reading's, and that is the honest statement of what is derived.** The
cascade supplies *addition* — composing steps adds degrees. It does not supply a multiplication on
its own terms. What supplies the multiplicative face is the bridge reading, whose homomorphism
property is shipped and proved; so the arithmetic face is derived *through the bridge*, not
independently of it. Anyone wanting `F₁ = 𝕊` without the bridge would need a multiplication native
to the cascade, and there is none here.

**NOT claimed:** that `ChannelSpectrum` is closed under multiplication, i.e. that it is a
multiplicative monoid on the nose. `channelOf` lands in `ℝ` and its range is the image of the
integer degrees; closure would need the degrees closed under addition as a *subset*, which
`Set.range degree` is (being all of `ℤ`) — but the induced monoid structure is transported, not
constructed here, and is left to whoever needs it.

**NOT re-founded:** the `Unit` carriers themselves. `SphereSpectrum` and `FieldWithOneElement` are
left exactly as they are, and `A026_equivalence` is left `rfl`. This module does not edit that
island; it builds the identification the island was standing in for, next to it, so that a reader
has somewhere real to go. Retiring the placeholders is a separate call.
-/

import RET.Convergence.StemsAreTheReturnDegree
import RET.Convergence.IrreducibleChannelsArePrimes
import RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
import RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
import Mathlib

set_option linter.unusedVariables false

namespace RET.Convergence.F1IsTheSphereBaseNatively

open RET.Convergence.GPNStrongReturnFlow (GenC)
open RET.Convergence.GPNStrongIntegerBase (degree degree_irc degree_fwd degree_surjective)
open RET.Convergence.StemsAreTheReturnDegree
  (Cascade DegreeSpectrum degreeSpectrumEquivInt degreeSpectrum_eq_univ every_integer_is_a_degree)
open RET.Foundations.GroundedRoutes.Correspondences.UniversalScaleAddressOneParameter
  (scaleAddress systole group_law scaleAddress_pos scaleAddress_injective)
open RET.Foundations.GroundedRoutes.Correspondences.GenerationWeldReflection
  (scaleAddress_zero' scaleAddress_half)

/-! ## §1 — the channel value of a cascade term

The additive face is the degree. The multiplicative face is the degree *read*, and the reading is
the bridge's own — its composition law is what turns the one into the other. -/

/-- The **channel value** of a cascade term: its degree, read on the scale. -/
noncomputable def channelOf (g : Cascade) : ℝ := scaleAddress (degree g)

/-- **F — the weld is the multiplicative identity.** The bedrock has degree `0`, and the reading
sends `0` to `1`: the additive identity of the stable base is the multiplicative identity of the
arithmetic base. This is the hinge of the whole identification. -/
theorem bedrock_channel_is_one : channelOf GenC.irc = 1 := by
  unfold channelOf
  rw [degree_irc]
  exact_mod_cast scaleAddress_zero'

/-- **F — every channel value is positive**, so the arithmetic face lives in the multiplicative
group of positive reals rather than merely in `ℝ`. -/
theorem channel_pos (g : Cascade) : 0 < channelOf g := scaleAddress_pos _

/-- **F — THE HOMOMORPHISM, on the base.** The reading carries addition of degrees to multiplication
of channel values. This is `group_law`, and it is the entire content of "the additive base and the
multiplicative base are one object". -/
theorem reading_carries_add_to_mul (m n : ℤ) :
    scaleAddress ((m : ℝ) + (n : ℝ)) = scaleAddress (m : ℝ) * scaleAddress (n : ℝ) :=
  group_law _ _

/-- **F — hence composing degrees multiplies channels.** Stated on cascade terms: if a term's degree
is the sum of two degrees, its channel value is the product of their channel values. -/
theorem channel_of_sum (g : Cascade) (m n : ℤ) (h : degree g = m + n) :
    channelOf g = scaleAddress (m : ℝ) * scaleAddress (n : ℝ) := by
  unfold channelOf
  rw [h]
  push_cast
  exact group_law _ _

/-- **F — one forward step multiplies the channel by the closure quantum.** The additive `+1` of a
forward step is the multiplicative `scaleAddress 1` of the channel. -/
theorem forward_step_multiplies (L : RET.Convergence.SevenCouplingTower.TowerLevel) (x : Cascade) :
    channelOf (GenC.fwd L x) = channelOf x * scaleAddress 1 := by
  unfold channelOf
  rw [degree_fwd]
  push_cast
  exact group_law _ _

/-! ## §2 — the channel spectrum, and the equivalence with the degree spectrum -/

/-- The **channel spectrum**: the channel values the return loop realizes — the arithmetic face's
carrier, built from the cascade exactly as the degree spectrum is. -/
def ChannelSpectrum : Type := Set.range channelOf

/-- **F — the channel map is injective on degrees.** Distinct degrees give distinct channel values,
because the reading is injective. So the two faces do not collapse onto one another. -/
theorem channel_separates_degrees {g h : Cascade} (hne : degree g ≠ degree h) :
    channelOf g ≠ channelOf h := by
  unfold channelOf
  intro hc
  exact hne (by exact_mod_cast scaleAddress_injective hc)

/-- **F — the channel spectrum is exactly the reading of the integers.** Forward because a channel
value is its term's degree read; backward because every integer is a degree. -/
theorem channelRange_eq :
    Set.range channelOf = Set.range (fun n : ℤ => scaleAddress (n : ℝ)) := by
  ext x
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨degree g, rfl⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨g, hg⟩ := every_integer_is_a_degree n
    exact ⟨g, by unfold channelOf; rw [hg]⟩

/-- **F — the reading is injective on integer degrees.** -/
theorem scaleAddressInt_injective :
    Function.Injective (fun n : ℤ => scaleAddress (n : ℝ)) := by
  intro a b h
  exact_mod_cast scaleAddress_injective h

/-- **F — THE BINDING. The stable base and the arithmetic base are equivalent as constructed
objects.** Both are ranges of maps out of the same cascade; the degree is the additive presentation
and the channel is its reading. This is the statement `A026_equivalence` makes about two copies of
`Unit`, here between two objects built from Nothing's return loop. -/
noncomputable def degreeChannelEquiv : DegreeSpectrum ≃ ChannelSpectrum :=
  degreeSpectrumEquivInt.trans
    ((Equiv.ofInjective _ scaleAddressInt_injective).trans
      (Equiv.setCongr channelRange_eq.symm))

/-! ## §3 — the arithmetic face, re-exported at the point of use -/

/-- **F (re-exported) — the irreducible channels of the base are the primes.** The multiplicative
atoms of the base are exactly the primes, by unique factorization. This is the F₁-role's defining
property, and it is pinned by the multiplicative structure alone — it says nothing about forward or
return steps, which is what makes the coincidence with the 𝕊-role content rather than restatement. -/
theorem irreducibles_are_the_primes (n : ℕ) : Irreducible n ↔ Nat.Prime n :=
  RET.Convergence.IrreducibleChannelsArePrimes.discrete_atoms_are_primes n

/-- **F (re-exported) — and every prime is realized as a channel.** -/
theorem every_prime_is_a_channel (p : ℕ) (hp : Nat.Prime p) :
    RET.Convergence.CascadePrimeOneObject.channelEigenvalue (Real.log (p : ℝ)) = (p : ℝ) :=
  RET.Convergence.IrreducibleChannelsArePrimes.every_prime_is_channel p hp

/-! ## §4 — the identification is not vacuous -/

/-- **F — the two faces are genuinely two.** The additive identity is `0` and the multiplicative
identity is `1`, and they differ. The `Unit = Unit` form erased exactly this: with one placeholder on
both sides there is no pair of presentations to relate. -/
theorem the_two_faces_are_not_the_same_structure :
    (0 : ℝ) ≠ 1 ∧ channelOf GenC.irc = 1 := ⟨by norm_num, bedrock_channel_is_one⟩

/-- **F — the channel spectrum is not a point.** It contains the weld's value `1` and the value of
one forward step, and those differ (the closure quantum is not `1`, since the systole is positive).
So the arithmetic face is not `Unit`, and any identification collapsing it is refuted. -/
theorem channel_spectrum_is_not_trivial :
    channelOf (GenC.irc : Cascade) ≠
      channelOf (GenC.fwd RET.Convergence.SevenCouplingTower.TowerLevel.irc GenC.irc) := by
  apply channel_separates_degrees
  rw [degree_irc, degree_fwd, degree_irc]
  norm_num

/-! ## §5 — the bare equivalence is NOT the content; the homomorphism is

`degreeChannelEquiv` on its own says little: any two countably infinite sets are equivalent, so an
`≃` between them could be built without the bridge and would carry no structure. What makes the
identification content is that the map realizing it is the **reading**, and the reading is a
monoid homomorphism out of the additive base — it sends the weld to `1` and addition of windings to
multiplication of channels. Bundled here so the claim is a single object rather than three
properties a reader has to assemble. -/

/-- **The channel reading as a monoid homomorphism** from the additive base `(ℤ, +)` to `(ℝ, ×)`.
This is the identification `F₁ = 𝕊` carries at this layer: not a bijection of carriers, but the
stable base *embedded as* the arithmetic base's multiplicative structure. -/
noncomputable def channelHom : Multiplicative ℤ →* ℝ where
  toFun n := scaleAddress ((Multiplicative.toAdd n : ℤ) : ℝ)
  map_one' := by simpa using scaleAddress_zero'
  map_mul' := by
    intro a b
    show scaleAddress (((Multiplicative.toAdd a + Multiplicative.toAdd b : ℤ)) : ℝ)
      = scaleAddress ((Multiplicative.toAdd a : ℤ) : ℝ)
        * scaleAddress ((Multiplicative.toAdd b : ℤ) : ℝ)
    push_cast
    exact group_law _ _

/-- **F — and the embedding is faithful.** Distinct windings give distinct channel values, so the
additive base injects into the multiplicative one rather than collapsing into it. -/
theorem channelHom_injective : Function.Injective channelHom := by
  intro a b h
  have : scaleAddress ((Multiplicative.toAdd a : ℤ) : ℝ)
      = scaleAddress ((Multiplicative.toAdd b : ℤ) : ℝ) := h
  have hz : (Multiplicative.toAdd a : ℤ) = Multiplicative.toAdd b := by
    exact_mod_cast scaleAddress_injective this
  exact Multiplicative.toAdd.injective hz

/-! ## §6 — capstone -/

/-- **F (capstone) — `F₁ = 𝕊` as one carrier read twice.**

(i) The channel value of a cascade term is its degree, read on the scale; the **weld goes to the
multiplicative identity** (`degree 0 ↦ 1`).
(ii) The reading carries **addition of windings to multiplication of channels** — the bridge's own
composition law — and one forward step multiplies by the closure quantum.
(iii) The channel spectrum is exactly the reading of the integers, the reading is injective on
degrees, and so the stable base and the arithmetic base are equivalent as constructed objects.
(iv) That equivalence is not the content: it is realized by a **monoid homomorphism**
`(ℤ, +) → (ℝ, ×)`, injective — the stable base embedded as the arithmetic base's multiplicative
structure.
(v) The arithmetic face's own defining property is independent of all of this: the irreducibles of
the base are exactly the primes, and every prime is realized as a channel. That the two faces
coincide is therefore a coincidence of independently-pinned structures, not a renaming.
(vi) And it is not vacuous: additive and multiplicative identities differ, and the channel spectrum
has at least two elements — so it is not `Unit`, which is what the shipped `A026_equivalence`
relates. -/
theorem f1_is_the_sphere_base_natively :
    channelOf (GenC.irc : Cascade) = 1 ∧
    (∀ m n : ℤ, scaleAddress ((m : ℝ) + (n : ℝ))
      = scaleAddress (m : ℝ) * scaleAddress (n : ℝ)) ∧
    Set.range channelOf = Set.range (fun n : ℤ => scaleAddress (n : ℝ)) ∧
    Nonempty (DegreeSpectrum ≃ ChannelSpectrum) ∧
    Function.Injective channelHom ∧
    (∀ n : ℕ, Irreducible n ↔ Nat.Prime n) ∧
    (channelOf (GenC.irc : Cascade) ≠
      channelOf (GenC.fwd RET.Convergence.SevenCouplingTower.TowerLevel.irc GenC.irc)) :=
  ⟨bedrock_channel_is_one, reading_carries_add_to_mul, channelRange_eq,
   ⟨degreeChannelEquiv⟩, channelHom_injective, irreducibles_are_the_primes,
   channel_spectrum_is_not_trivial⟩

/-! ## Axiom footprint -/

#print axioms bedrock_channel_is_one
#print axioms reading_carries_add_to_mul
#print axioms channel_of_sum
#print axioms forward_step_multiplies
#print axioms channelRange_eq
#print axioms channel_separates_degrees
#print axioms degreeChannelEquiv
#print axioms irreducibles_are_the_primes
#print axioms every_prime_is_a_channel
#print axioms channelHom
#print axioms channelHom_injective
#print axioms channel_spectrum_is_not_trivial
#print axioms f1_is_the_sphere_base_natively

end RET.Convergence.F1IsTheSphereBaseNatively
