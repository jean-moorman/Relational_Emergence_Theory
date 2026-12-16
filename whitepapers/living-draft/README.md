# RET Whitepaper — Living Draft

This directory contains the in-progress whitepaper for the Relational Emergence Theorem (RET) research program.

## Files

| File | Role |
|---|---|
| `README.md` | This file — orientation. |
| `STATUS.md` | Per-section completion tracker. Single source of truth for what's drafted, what's pending what upstream input, and per-section status (established / candidate / horizon). |
| `outline.md` | Full document outline — every section with one-line abstract and dependency markers. |
| `part1_philosophical_introduction.md` | First substantive draft section. Side-by-side three-column format (Philosophy ↔ Math ↔ Lean / Citation) for each derivational step. |
| `references.bib` | Citation database. BibTeX format. Will become `references.bib` for the final LaTeX build. |
| `appendix/` (planned) | Subclaim proofs, Lean module catalog, full citation index. |

## How to read

`STATUS.md` is the entry point. It tells you which sections are draft-ready, which are blocked on upstream workstream output, and what status each claim carries (established / candidate / horizon — these are program-level statuses imported from `01_STATE.md`).

`outline.md` is the navigation map.

`part1_philosophical_introduction.md` is the first substantive content. The format is a three-column table per derivational step (Philosophy / Math / Lean+Citation), followed by detailed prose elaboration row-by-row. This format implements the user's "side-by-side structural proofs" requirement (whitepaper criterion #1).

## Conventions

- **Status markers** match the program's three-status system: `[established]`, `[candidate]`, `[horizon]`. Conflating them is the principal program-rigor risk; the whitepaper enforces the discipline visibly.
- **Lean references** cite by full namespace + symbol, e.g., `RET.Foundations.ZTwo.zmodTwoMulEquivPermSum`.
- **Audit ledger references** cite by ID, e.g., `[WS15 A044]`.
- **Standard literature** cites BibTeX keys from `references.bib`.
- **Open derivations** are flagged explicitly as such in the body, with a pointer to the relevant audit ledger entry. No menu-and-selection language permitted (Principle XI).

## Format

Markdown initially. LaTeX (via `pandoc` or direct) once the structure stabilizes. Decision deferred until at least Parts I + II are draft-complete.

## Status

Skeleton created 2026-04-27. Part I draft started. Parts II–IV outlined; Parts V–VII placeholder pending workstream maturation.
