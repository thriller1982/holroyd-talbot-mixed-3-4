# Build results / 验收记录

## Windows clean build / 本机从零验证

- 2026-12-08 UTC. PowerShell 7 on Windows, Lean 4.14.0 (commit `410fab728470`), Node.js 24.16.0.
- The verifier loaded the Lean bootstrap and built from an empty project-local temporary directory, with `Init` only, `--trust=0 -j1 -M256`, no prebuilt project cache, and a 448 MiB cap per single-process compiler job. Measured peak for serial module builds: 184 MiB. Total verification: 45.8 s.
- All **23 Lean files** compiled. All **30** `#print axioms` reports were within `propext`, `Classical.choice`, and `Quot.sound`. The source and dependency checks passed.
- Five positive kernel controls passed, including rank one, the full rank boundary on both parities of the arm count, one short arm, and one long arm. The out-of-range rank control was rejected as intended.
- `verify-enumeration.mjs` passed independently of Lean: 6 minimum maximal ranks, 11 exact small intersection optima, 36 star recurrences, 504 shortening tests (2,454 double-source and 2,414 excluded-source traces), 35,640 equation (3) fibres, 9,480 equation (5) fibres, 41,768 weight comparisons, and 192 projected-compression checks.
- Transition stress test: at `(p,q,r)=(3,4,4)` both full leaf stars have size 1,555 but the root splits are 1,445+110 and 1,444+111. Maximizing each split separately would give 1,556. Genuine negative example: at `(1,2,5)` outside the theorem domain, the intersecting family containing at least two of the three leaves has 43 sets, exceeding the 39-set short-leaf star.

## Papers / 论文

Both public papers were built offline with XeLaTeX in two passes and visually checked page by page (6 pages per paper). Each carries the public identity thriller1982 and the same ORCID as the repository. No missing characters, overlapping objects, or cut-off material were observed. The code is MIT; papers and documentation are CC BY 4.0.

The finite checks are controls, not hypotheses or evidence of priority. The all-parameter proof is `Mixed.graph_holroydTalbot`; the literature and index coverage are described in [LITERATURE-AUDIT.md](LITERATURE-AUDIT.md).

