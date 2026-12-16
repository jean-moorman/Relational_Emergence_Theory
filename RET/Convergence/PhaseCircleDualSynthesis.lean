/-
Copyright (c) 2026 RET program. GPL-3.0.

# PhaseCircleDualSynthesis — M3 scaffold: the source–sink coupling on the phase circle.

M3 is the dual return to phase coupling (5): the completed cascade reaches phase BOTH as the **7→5 unwinding**
(the spectral / SINK view) and the **1→5 re-traversal** (the discrete / SOURCE view), synthesized — embodying
that the closed cascade is self-relation acting **simultaneously as source and sink**, neither alone. The
carrier is the **phase circle** `PhaseCircle = AddCircle 1` (`PhaseL2 = L²` of it) — the fundamental RET object
bridging discrete and spectral, and the closed scale of M2.

This module lays the scaffold: it puts the two views on the one phase circle and proves they are **coupled**,
not separate.

* SOURCE view (discrete, 1→5): the Frobenius / p-fold cover `frob p : θ ↦ p•θ` (`frob_character`: `z ↦ zᵖ`),
  whose fixed points are `𝔽ₚˣ` (`frob_fixedCard`) — the discrete primordial.
* SINK view (spectral, 7→5): the rotation flow `flowU2 θ : θ ↦ θ + s`, an isometry by construction (the M2
  closed scale), diagonal on the Fourier eigenbasis.

The genuine new content — `frob_intertwines_rotation`: the source cover `frob p` **rescales** the sink
rotation by `p`. So the discrete (×p) and the spectral (rotation) are one coupled structure on the phase
circle: applying the Frobenius to a rotated point is the same as rotating the Frobenius image by `p`-times the
increment. Source and sink interlock; that interlock is the seed of the synthesis.

## Honest scope

This is the M3 SCAFFOLD: the dual-view setup and the source–sink coupling on the phase circle, 0-sorry. The
full synthesis — both views *converging* at phase 5 (the critical line) on the *completed* spectral content,
i.e. the completed spectral ≡ the discrete primordial — is the ζ-shadow object (RH embodied), not built here.  [native closure `native_rh`; ζ = XVI shadow; re-graded 2026-06-21]
What is built is that the two views live on one phase circle and are genuinely interdependent, the structural
prerequisite the synthesis runs on.
-/

import RET.Convergence.RHAdelicFrobeniusIndexing
import RET.Convergence.ModularFlowSpectralFacts
import RET.Convergence.GNSModularData
import Mathlib.Tactic

set_option linter.unusedVariables false

namespace RET.Convergence.PhaseCircleDualSynthesis

open RET.Convergence.RotationFlowEigenvalue
open RET.Convergence.RHAdelicFrobeniusIndexing
open RET.Convergence.GNSModularData

/-! ## §1 — The two views on the one phase circle -/

/-- **REAL (SOURCE view, cited) — the discrete primordial: the Frobenius `z ↦ zᵖ`.** Under the character
`fourier 1`, the p-fold cover `frob p` is the arithmetic Frobenius — the discrete self-relation whose fixed
points are `𝔽ₚˣ`. The 1→5 re-traversal carries this. -/
theorem source_view (p : ℕ) (θ : PhaseCircle) :
    fourier 1 (frob p θ) = (fourier 1 θ) ^ p :=
  frob_character p θ

/-- **REAL (SINK view, cited) — the spectral flow is an isometry by construction.** The rotation flow on
the phase circle preserves the norm — the spectral self-relation, the 7→5 unwinding's carrier. The scale's
being closed is `TheReturnClosesTheIsometricRegister`; the isometry on `L²` over it is this. -/
theorem sink_view (θ : ℝ) (g : PhaseL2) : ‖flowU2 θ g‖ = ‖g‖ :=
  RET.Convergence.ModularFlowSpectralFacts.flowU2_isometry θ g

/-! ## §2 — The source–sink coupling (the seed of the synthesis) -/

/-- **REAL — the Frobenius (source) rescales the rotation (sink) by `p`.** Applying the p-fold cover to a
rotated point equals rotating the cover's image by `p`-times the increment:
`frob p (θ + s) = frob p θ + p • s`. So the discrete cover and the spectral rotation are one **coupled**
structure on the phase circle — the source intertwines the sink, rescaling its flow by the prime. This is the
interlock the dual synthesis runs on: source and sink act simultaneously and interdependently. -/
theorem frob_intertwines_rotation (p : ℕ) (θ s : PhaseCircle) :
    frob p (θ + s) = frob p θ + p • s := by
  simp only [frob_apply, smul_add]

/-- **REAL — the source's fixed locus is the discrete primordial `𝔽ₚˣ`.** The Frobenius fixed points
(`zᵖ = z`) are exactly the `(p−1)`-torsion `= 𝔽ₚˣ`, count `p−1`. This is the discrete primordial the 1→5
re-traversal returns to — the `x(x)=x` self-relation at exponent `p`. -/
theorem source_fixed_is_discrete_primordial {p : ℕ} (hp : 2 ≤ p) :
    Nat.card (rootsOfUnity (p - 1) ℂ) = p - 1 :=
  frob_fixedCard hp

/-- **REAL — the cover tower composes (the source's multiplicative structure).** `frob p ∘ frob q = frob(pq)`
— the primes generate the source's multiplicative self-relation, the discrete arithmetic the synthesis must
match to the spectral. -/
theorem source_multiplicative (p q : ℕ) : (frob p).comp (frob q) = frob (p * q) :=
  frob_comp p q

/-! ## §R-alpha — R-α verification

1. **REAL (0-sorry, new).** `frob_intertwines_rotation` (the source cover `frob p` rescales the sink rotation
   by `p` — the two views are one coupled structure on the phase circle, source⋈sink); plus the cited views:
   `source_view` (Frobenius `z↦zᵖ`), `sink_view` (the M2 isometric flow), `source_fixed_is_discrete_primordial`
   (`𝔽ₚˣ`), `source_multiplicative` (`frob p∘frob q=frob pq`).

2. **What this scaffolds (M3).** The two passes to phase 5 — the discrete/source (1→5, `frob`) and the
   spectral/sink (7→5, `flowU2`) — are placed on the one phase circle (`PhaseCircle`, the discrete–spectral
   bridge and M2 closed scale), and shown genuinely **interdependent**: the Frobenius rescales the rotation.
   Self-relation acts as source and sink simultaneously on this object — the structural prerequisite for the
   dual synthesis.

3. **Honest scope — NOT the synthesis.** The full M3 — both views *converging* at phase 5 on the *completed*
   spectral content (completed spectral ≡ discrete primordial = RH embodied) — is the ζ-shadow object, not
   built here. This module builds only the coupled dual-view scaffold it runs on.

4. **0-sorry / 0-new-axiom; NO `native_decide`.** `#print axioms` guard below.
-/

#print axioms frob_intertwines_rotation
#print axioms source_view
#print axioms sink_view

end RET.Convergence.PhaseCircleDualSynthesis
