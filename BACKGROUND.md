# Background and attribution

The number of omissions counts missing **nonzero** residues. The set size is $p-1$ minus that number. The sum of zero terms is never included among the partial sums.

## From four omissions to five

Removing four of the $p-1$ nonzero residues leaves $p-5$ elements. Removing five leaves $p-6$. The difficulty is that five missing residues can occupy five different opposite pairs, leaving one available element from each pair. This puts the set outside the four-unpaired-element argument even after the total sum has been reduced to zero. The [five-omission proof](research/475/omisiones/lean5/PROOF.md) treats this configuration for every prime for which it can occur.

## Related results

- [Josep Tormo Costa’s follow-up to HX29XM](https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/followup-hx29xm/README.md) treats three and four omissions, with set sizes $p-4$ and $p-5$. His computations for [47](https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/README.md) and [53](https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/p53-dense-44-52/README.md) overlap individual primes of the present case.
- [Cameron Lyons’s paired-quartet argument](https://github.com/Cameron-Lyons/formal-math-lab/blob/1651633ef313674018085b99981d1bd808da56c7/erdos/475-graham-rearrangement/notes/paired-quartet.md) is a precedent for the symmetric constructions. When two of the five omitted residues are opposites, at most three omissions are unpaired. The difficult case here permits five unpaired omissions.
- [Padding and finite verification by rosharma719](https://github.com/rosharma719/erdos475/blob/main/research/reports/padding_and_finite_verification.tex) also concerns individual primes, unpaired elements and lifting. The family of all sets with five omissions is different from the family of sets with five elements.
- [Huy Tuan Pham and Lisa Sauermann, *On Graham’s rearrangement conjecture*](https://arxiv.org/abs/2602.15797), combined with earlier work, cover every cardinality for sufficiently large primes. Here the cardinality is fixed relative to the prime, and the proof covers all primes in that range of cardinalities.

## Formal statement and third-party material

The [reference text](research/475/omisiones/lean5/reference/475.lean.txt) is an unmodified copy of [Formal Conjectures, problem 475](https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/475.lean), copyright 2026 The Formal Conjectures Authors, distributed under the [Apache License 2.0](research/475/omisiones/lean5/reference/LICENSE). The verifier authenticates the file by SHA-256 and extracts lines 40–43 into a module with a smaller import list. The open general conjecture in that text is never imported. The license file in that directory concerns the upstream material.

## Limits of the evidence

The local audit checks the exact statement, dependency reports and selected compiled modules. The replay accepts the same generated dependency for the finite check. A previous computational argument used different reductions and recorded different intermediate counts. Its counters are not specifications for the Lean evaluator. The primary evidence in this repository is the proof source and the reproducible checker.

The programmatic checks do not establish priority, independent peer review or a solution for arbitrary cardinalities.
