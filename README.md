# Five omitted residues in prime cyclic groups

**A partial result on [Erdős problem 475](https://www.erdosproblems.com/475) · Lean 4.37.1 · 23 December 2026**

Let $p$ be any prime at least 7. Delete any five of the nonzero residues modulo $p$. The remaining $p-6$ residues can be ordered so that **all nonempty partial sums are distinct**. A partial sum can be zero. No condition on the total sum is needed.

## From four omissions to five

[Josep Tormo Costa](https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/followup-hx29xm/README.md) and [Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/1651633ef313674018085b99981d1bd808da56c7/erdos/475-graham-rearrangement/notes/paired-quartet.md) give constructions covering four omissions for every prime. **This proof covers five arbitrary omissions**, extending the result from sets of size $p-5$ to sets of size $p-6$.

After reducing to the case where the missing residues sum to zero, look for an opposite pair. If both $a$ and $-a$ are missing, at most three omissions remain unpaired and the earlier construction applies. **What if all five are unpaired?** The earlier construction allows at most four.

For example, modulo 11, delete **2, 6, 7, 8 and 10**. Their opposites are **9, 5, 4, 3 and 1**, all still available. The order **1, 3, 4, 5, 9** gives sums **1, 4, 8, 2, 0**. The initial zero is excluded from the comparison.

For intermediate primes, the proof tries three ways to rescale each pair of unpaired omissions. If all attempts fail, the omissions must satisfy short linear equations. Grouping the equations into 176 types makes it possible to check every remaining obstruction in the intermediate prime range.

[Four-page proof guide](output/pdf/Graham-475-five-lean.pdf) · [Mathematical argument](research/475/omisiones/lean5/PROOF.md) · [Lean theorem](research/475/omisiones/lean5/PentFive.lean) · [Reproduction instructions](research/475/omisiones/lean5/README.md)

## What is verified

The statement `Erdos475.omit_five` uses `A.card + 6 = p`. Its conclusion uses the original [Formal Conjectures predicate](https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/475.lean#L40-L43). The [separate interface test](audit/statement.lean.txt) spells the conclusion out. The general question covers every set size. This result addresses one size for each prime.

| Primes | Argument | Verification |
|---|---|---|
| 7 through 509 | Small cases and coverage up to scaling | Lean kernel |
| 521 through 22,483 | Elimination of possible failures for 2,418 primes | Kernel-checked reduction and one compiled Boolean check |
| From 22,490 | Uniform lifting bound | Lean kernel |

**Trust boundary.** The full result uses [one call to `native_decide`](research/475/omisiones/lean5/PentSweep.lean). It requires trust in compilation and execution. [Lean’s output](audit/axioms.txt) gives the exact type of the extra generated dependency. With just the usual base dependencies, [`five_outer` and `five_of_check`](research/475/omisiones/lean5/PentConditional.lean) cover the two outer ranges and reduce the general five-omission case to that single explicit equality.

## Reproduce the result

Use Python 3.11+, Git, Lean 4.37.1 with `leanc`, and a built [Mathlib checkout at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Set `LEAN` to the actual compiler path and `MATHLIB` to that checkout. Run these commands from the repository root.

```sh
proof=research/475/omisiones/lean5
python3 -B "$proof/test_audit.py"
python3 -B "$proof/verify.py" --plan
python3 -B "$proof/verify.py"
```

The [file manifest](SHA256SUMS) records SHA-256 digests of the distributed files. The last command rebuilds the proof. The first two commands only test the tooling and check prerequisites. Allow roughly 90 minutes on comparable Apple Silicon hardware. The large embedded certificates account for most of the 282 MB of sources. The verifier runs offline after dependencies are installed.

For separate runs use [the staged instructions](research/475/omisiones/lean5/README.md#offline-verification). The arithmetic stage alone needs Python and the Lean toolchain. The [kernel](audit/kernel.json), [finite evaluation](audit/sweep.json), [full](audit/full.json) and [selected replay](audit/replay-full.json) reports record the local runs. They can be compared with a fresh build.

## Attribution and scope

Adrián González Mesa directed this project and requested adversarial checks. OpenAI Codex and its agents developed the argument, generated certificates, wrote the Lean code and exposition, and ran the checks. The research sessions recorded the model identifier `gpt-6.3-astra`. The two complete arithmetic runs used the same algorithm and toolchain. The agent reviews were AI-assisted. Independent human mathematical review is welcome.

We make no claim of historical priority.

## Citation and licenses

Please cite [Adrián González Mesa, *Five omitted residues in prime cyclic groups*](CITATION.cff) and identify the commit you used. See [Background and attribution](BACKGROUND.md) for the contributions of previous authors.

| Material | License |
|---|---|
| Original Lean and Python code, computational certificates and audit data | [Apache License 2.0](LICENSE) |
| Original mathematical exposition, documentation, PDF and illustrations | [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0) ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) |
| Third-party material | Its original terms apply. The [Formal Conjectures reference](research/475/omisiones/lean5/reference/475.lean.txt) retains its [Apache 2.0 license](research/475/omisiones/lean5/reference/LICENSE) and copyright notice. |

For the exposition and illustrations, credit Adrián González Mesa, link to the source and [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and indicate any changes.
