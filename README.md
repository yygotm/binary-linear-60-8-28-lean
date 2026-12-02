# No binary linear code of length 60, dimension 8 and minimum distance at least 28

Bouyukliev, Jaffe and Vavrek established the value $n_2(8,28)=61$ by classification in 2000. This repository gives an English proof of the lower bound without exhaustively enumerating codes, generator matrices or extensions of subcodes, and a Lean 4 proof of the same statement. A fixed code of length 61 witnesses equality. **No human expert has yet reviewed this proof.** The author is not a specialist in coding theory.

## The theorem

```lean
Binary60.noCode60_unconditional : Binary58.NoCode 60 8 28
```

The theorem quantifies over every eight-dimensional binary subspace on sixty coordinates. It includes zero and repeated columns. Lean proves both auxiliary inputs internally: the dimension-seven bound at distance fourteen and the small-weight cubic period theorem. Separate constructions give codes with parameters [59,7,28], [61,8,28] and [32,7,14].

## Read and reproduce the proof

Read the [English paper](proof/PROOF.md). Its seven main sections are followed by the dimension-seven bounds at distances 28 and 14 and the eight-variable cubic theorem. Its exact computations concern integer weight distributions, pair counts, split MacWilliams coefficients and Walsh spectra. The final five-block check has four surviving distributions, with 49, 4, 4 and 3 aggregate profiles; all four lead to contradictions. Kernel-checked finite calculations also test fixed examples. The [Python verifier](proof/verify.py) requires only the standard library and took about two seconds on the verification machine. From the repository root run

```sh
python -I -B proof/verify.py
```

The expected last line is `All integer checks passed.`

## Build the Lean package

Install elan and Git. Open the [formalization directory](formalization/) containing the [Lake configuration](formalization/lakefile.lean) and run

```sh
lake exe cache get
lake build
lake env lean Binary60/AuditW8.lean
```

The toolchain file selects Lean 4.34.1 and the manifest pins Mathlib to `d13f23b723b8a846827a245b89c10fc7d3f11612`. The cache command obtains precompiled dependencies. The default build queues at most four project modules at a time in dependency order, uses one Lean elaboration worker per module and includes four audits; the last command prints the unconditional theorem and its axiom dependencies. The four audit files are [the length-58 audit](formalization/Binary58/Audit.lean), [the conditional theorem audit](formalization/Binary60/Audit.lean), [the distance-14 audit](formalization/Binary60/AuditD14.lean) and [the unconditional theorem audit](formalization/Binary60/AuditW8.lean). On Windows, starting from a source-only copy and an empty download cache, dependency retrieval took 447.250 seconds (7.5 minutes). The subsequent build of all 105 project modules took 964.569 seconds (16.1 minutes). All four audits passed. The unconditional theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Role of AI

Several ideas in the proof come from S. Kurz’s unpublished notes (private communication), as described in the [acknowledgment](proof/PROOF.md#acknowledgment).

Hirotaka Shimizu chose the problem and directed the work. OpenAI GPT models developed the argument from the credited ideas, wrote the Lean formalization and prepared the English manuscript and verifier. Anthropic Claude coordinated the work, reviewed the arguments and re-ran all four audit files against the same build outputs, confirming zero exit codes and checking the reported axioms. GPT also carried out separate reviews. These checks do not constitute human expert review.

Hirotaka Shimizu
