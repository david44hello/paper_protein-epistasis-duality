# Low-Order Global Epistasis Fails in Real Proteins, and Foundation Models Flatten Three-Way Interactions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/TNQMR.JQRMJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25701523  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25225618  
**Hexagon Math:** https://hexagonmath.org/2612.02271

## Abstract

We prove an exact weighted-minimax duality theorem determining when any finite mutational dataset, with arbitrary missing variants and positive uncertainties, cannot be represented as any order-≤ k scalar latent function composed with any non-decreasing link. The smallest normalized worst-case residual equals the largest bottleneck separation of an order-k balanced cycle and is attained by a sparse positive-integer-weighted certificate computable via linear programming and bipartite matching. On four experimental atlases, matched controls yield zero false positives, while real data certify 4,839 nominal-Poisson three-way GB1 cubes (Z ≥ 6.90), a coupled-swap cycle (Z = 43.00), held-out replicate validation in 3/4 assays (Z = 9.26–16.14), long-range 3D contact enrichment in sign-epistasis-free GB1 pairs (adjusted odds ratio 4.25), and 261/523 folding matrices across 184 domains. Three protein models (ProteinMPNN, ESM-2 650M/3B) flatten 99.5%–100% of the top 200 cubes (0/200 preserved; 0/37 disjoint, p = 2.60 × 10^-4), and all nine scalar heads of ProteinMPNN, Boltz-2, and Evo 2 7B flatten the top 33.75σ GB1 triad.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_protein-epistasis-duality/tree/main/lean (12 declarations covering all 6 main mathematical theorems of Section 2, checked with lake comparator and nanoda 0.4.32). Theorem numbers follow version 1 (unchanged in version 2). All 6 main mathematical theorems of Section 2—Theorems 1(1)–(2), 1B(1)–(2), 2(1)–(2), 3(1)–(3), 4(1)–(2), and 5—spanning 12 declarations in EpistasisDuality/Paper/Statements.lean (theorem_1_1_minimax_duality, theorem_1_2_integer_d_sparsity, theorem_1B_1_primal_collapse, theorem_1B_2_dual_fifo_extraction, theorem_2_1_parity_bottleneck, theorem_2_2_unweighted_tie_iff, theorem_3_1_binary_L3, theorem_3_2_separation, theorem_3_3_B2_basis, theorem_4_1_gaussian_validity, theorem_4_2_minimax_rate, and theorem_5_monotone_calibration) are compared verbatim in RegistryChallenge.lean and comparator.json and proved unconditionally directly from Mathlib4 using only Lean's three standard axioms, with no external theorem hypotheses, no cited axioms, no own steps assumed, no custom axioms, no native_decide, and no sorry outside RegistryChallenge.lean (finite-cone closedness, conical Carathéodory reduction, Farkas's lemma, and Gordan's alternative are proved in Lean in EpistasisDuality/Proofs/Farkas.lean, adapting Philip Hierhager's Apache-2.0 OptimizationDynamics). Not formalized: empirical mutational atlas analyses (Sections 3–4), foundation-model empirical audits (Section 5), Remarks 2.1–2.3, concrete numerical protein certificates in Appendix A, asymptotic O(|Omega| log |Omega|) and O(|Omega|) runtime bounds and an explicit FIFO algorithm specification in Theorem 1B (Lean proves the <= 3|Omega| - 1 LP constraint bound and existence of a cycle with <= |supp(alpha)| + |supp(beta)| - 1 <= 2|Omega| - 1 edges), random independent cycle choice in Theorem 4(1) (Lean states fixed cycles), randomized tests and a standalone Delta^* symbol in Theorem 4(2) (Lean proves matching upper and lower rate bounds over measurable rejection regions), and the open questions and conjecture in Section 7.2.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_protein-epistasis-duality/

## Contents

- `paper/protein_epistasis_duality_v3.pdf`: the paper (v3, 23 pages).
- `paper/protein_epistasis_duality_v3.tex`: its LaTeX source.
- `paper/fig1_prior_vs_this_paper.pdf, paper/fig2_gb1_overdispersion_and_cert.pdf, paper/fig3_multi_atlas_validation.pdf, paper/fig4_foundation_model_audit.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_protein-epistasis-duality/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_protein-epistasis-duality/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 02:10:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981632** (`2026-12-26 03:16:34 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_protein-epistasis-duality/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_protein-epistasis-duality/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 01:23:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981916** (`2026-12-28 01:32:16 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
