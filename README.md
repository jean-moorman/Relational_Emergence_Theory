# Relational Emergence Theory — Lean substrate

Relational Emergence Theory (RET) is a ground-up derivation, from first principles and logic, of the
structure of non-existence and the necessary emergence of existence out of non-existence. Its one
philosophical primitive is the impossibility of absence (Q1); everything downstream — the minimal
binary, the trinary, the coupling architecture, the doubling tower, the arithmetic and the physics —
is derived from Nothing's self-relation.

This repository holds the Lean 4 formalization of that derivation, the canonical framework documents,
and the whitepapers.

Physics [breakdown](https://claude.ai/artifact/RKaykpNzEWGZp2BCtbyEms) and [preprint](https://doi.org/10.5281/zenodo.25142234)

Math [preprint](https://doi.org/10.5281/zenodo.25142551)

## Layout

| path | contents |
|---|---|
| `RET/` | the Lean library (1,168 modules): `Philosophy/` (Q1–Q3, Moves 4–5, the kernel: Nothing as the arrow `Source → Sink`, the two legs), `Convergence/` (the bulk of the derivations), `Foundations/`, `Neuro/`, and the remaining subtrees |
| `RET.lean` | root import list |
| `Quarantine/` | modules removed from the build (kept for the record; not part of `lake build`) |
| `scripts/axiom_audit.py` | checks that every declaration of a module depends only on `propext`, `Classical.choice` and `Quot.sound` |
| `docs/` | `00_RESEARCH_GUIDE.md` (the canonical framework), `00_LEAN_ORIENTATION.md` (a map of the Lean substrate and its traps), `foundational_math.md`, and the native articulations: `riemann-self-coincidence.md`, `yang-mills-mass-gap.md`, `navier_stokes.md`, `empirical-physics.md`, `cosmological-constant-self-address.md`, `matter-mass-horizon.md` |
| `whitepapers/` | *Foundations from Nothing* (mathematics; PDF and HTML) and *Deriving foundational physics from one theorem about Nothing* (PDF and HTML) |

Start with `docs/00_RESEARCH_GUIDE.md`, then `docs/00_LEAN_ORIENTATION.md`.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`
(`leanprover/lean4:v4.30.0-rc2`) and Mathlib to a fixed commit in `lakefile.lean` / `lake-manifest.json`.

```sh
lake exe cache get        # fetch Mathlib's compiled files
lake build                # builds every module under RET/
```

A single module: `lake build RET.Convergence.TheCascadeIsTheIteratedPassage`.

## The floor

The project's standard for every module: no `sorry` or `admit`, no `axiom` declarations, no
`native_decide`, and every declaration depending only on `propext`, `Classical.choice` and
`Quot.sound`. Check a built module with

```sh
python3 scripts/axiom_audit.py RET.Convergence.TheCascadeIsTheIteratedPassage
```

## License

GNU General Public License v3.0 — see `LICENSE`. Mathlib, a dependency, is released under the Apache
License 2.0.
