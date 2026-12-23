# Erdős 475 · Five omissions

For every prime $p$, a set of nonzero residues of size $p-6$ admits an ordering whose nonempty partial sums are all distinct. Zero is allowed once. There is no restriction on the total sum. The exact five-omission convention is $\lvert A\rvert+6=p$. See [the proof](PROOF.md) for the construction and its relation to the earlier computational argument.

## What to check

| Entry point | Conclusion | External finite computation |
|---|---|---|
| [Erdos475.omit_five](PentFive.lean) | All primes, $\lvert A\rvert+6=p$ | One call to `native_decide` |
| [Erdos475.five_all](PentFive.lean) | All primes, $\lvert A\rvert=p-6$ with natural subtraction | The same call |
| [Erdos475.five_outer](PentConditional.lean) | $p\le509$ or $p\ge22490$ | None |
| [Erdos475.five_of_check](PentConditional.lean) | Every prime, with one explicit Boolean premise | None |

The full proof separates its only use of compiled evaluation in [PentSweep.lean](PentSweep.lean). The finite equality covers the interval containing 2,418 primes from 521 through 22,483. In the namespace `Graham.Pent.Meter` it reads

```lean
batch finalCases family types 3694084 0 176 = true
```

Lean 4.37.1 generates the additional dependency `Graham.Pent.Meter.sweep._native.native_decide.ax_1_1`. Its type is the assertion that deciding this exact equality returns true. The full result requires trust in compilation and execution of this check. There are no hand-written axioms or unfinished proofs in the proof closure. A reviewer requiring only the base dependencies `propext`, `Classical.choice` and `Quot.sound` can verify both outer ranges and the reduction to this one finite statement. This qualification matters for projects that restrict compiler evaluation.

## Offline verification

Use Python 3.11 or later, Git, the Lean 4.37.1 release with its matching `leanc`, and an already built Mathlib checkout with its Lake dependencies. The commands below run from the project or extracted archive root. The verification scripts use the Python standard library and make no network requests.

| Input | Pinned value |
|---|---|
| Lean | `leanprover/lean4:v4.37.1` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| [Formal Conjectures, problem 475](https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/475.lean#L40-L43) | SHA-256 `84905500b5bff635e52b80313124cecf98aca4a6279230d35585fd051ec493ad` |

For a separate checkout, set `LEAN` to the actual compiler binary in the distribution and `MATHLIB` to the root of the built Git checkout. An elan proxy can be resolved with `elan which lean` when the required toolchain is active. `ERDOS475` can point at the pinned statement. The default is `.cache/grafos/475.lean`, with `reference/475.lean.txt` inside the supplement as a fallback in this repository.

```sh
proof=research/475/omisiones/lean5
python3 -B "$proof/test_audit.py"
python3 -B "$proof/verify.py" --plan
python3 -B "$proof/verify.py"
```

The last command rebuilds the 394-module closure from the supplied Lean sources. It also checks the interfaces in a fresh Lean process. To inspect the reduction first or to continue an interrupted local build, use

```sh
python3 -B "$proof/verify.py" --kernel
python3 -B "$proof/verify.py" --sweep --resume
python3 -B "$proof/verify.py" --resume
```

The first command ends after 392 modules and leaves the finite premise explicit. The second checks just the seven-module arithmetic branch. It can also be run independently with `--sweep` alone and requires only Python and the Lean toolchain. The last command joins the branches and checks the final statement. Each run with `--resume` may reuse locally produced build files, **including** the finite evaluation when one is already present. It checks transitive source signatures and the recorded hashes of the objects, logs and generated C files. Use the default command in a fresh extraction for an independent run. Do not copy caches from another party or run two invocations against the same directory.

Allow time for a large computation. On the local Apple Silicon machine the kernel branch took about 53 minutes of sequential module compilation and the two complete arithmetic evaluations took 41 minutes 24 seconds and 38 minutes 41 seconds. The five Lean-generated C files and the compiled `PentSweep` and `PentFive` theorem objects matched byte for byte across both builds. These timings are indicative. The arithmetic stage may print nothing until it finishes. The proof sources occupy about 282 MB uncompressed, mainly the finite certificates.

## How to read the audit

* [The extractor](../../seis/dinamica/lean/verificar.py) checks the source digest, retains the original license and copies lines 40–43 into a small module with the necessary imports and namespace. The reference file is used only as text. Its open general conjecture, including the upstream placeholder, is outside the extracted lines and never enters the proof.
* [The verifier](verify.py) builds with `lean -j1 -s65536` and an explicit import path. It checks the source closure, the expected dependency reports and the successful exit of each invocation. It does not import proof objects from other experiments. Mathlib and the toolchain remain trusted inputs.
* For the full run, Lean itself emits C from [PentTuple](PentTuple.lean), [PentMeter](PentMeter.lean), [PentExterior](PentExterior.lean), [PentSieve](PentSieve.lean) and [PentEngine](PentEngine.lean). The matching `leanc -DLEAN_EXPORTING -O3 -shared` builds an unmodified library. Lean loads it only for the closed finite computation. No custom C or C++ function, external solver, transcript of answers or prebuilt project binary is used.
* [The interface check](audit_interface.py) separately spells out the original conclusion, the two ranges, and the precise Boolean premise. It checks the expanded statements by applying the theorems, prints their dependencies again and checks the **type** of the generated dependency in the full run. [The mutation tests](test_audit.py) exercise the rejection of a shortened interval, an altered predicate, misplaced reports and unexpected dependencies.
* [The kernel controls](PentGuards.lean) exercise the two exceptional words, rank loss, short lifts and sieve boundaries. The large embedded tables are candidate witnesses whose meaning and coverage are checked within Lean. Their generation scripts are unnecessary for verification.
* Output goes to `.cache/lean5-review/`. Read `full.json`, `kernel.json` or `sweep.json` after a successful run. Each records the toolchain, input digests, declarations, reused modules and measured times. `compiled_seconds` includes the earlier elapsed compilation time of reused modules. `elapsed_seconds` refers only to the current invocation. The per-module logs, `ExternalInterface.lean` and, on the full run, `NativeBoundary.lean` are there for inspection. A failing invocation does not validate any report from a previous run.

As an optional additional check after a successful build, run `python3 -B "$proof/replay.py"` or `python3 -B "$proof/replay.py" --kernel` for the corresponding mode. [The replay script](replay.py) invokes the release's `leanchecker-paranoid` on selected compiled modules without the arithmetic plugin. It checks declarations against their imported prerequisites. It does not recompute the finite equality or remove its generated dependency.

On 23 December 2026 the staged rebuild covered 392 kernel-branch modules with 350 dependency reports and 394 modules with 353 reports overall. Two sources were refined during the build. After detecting a change, the verifier recompiled the two affected modules and reused 390 matching results. The separate arithmetic check reused the six numerical dependencies and ran the complete seventh module. The final join reused 393 verified modules and compiled the last one. The independent interface check ran on the resulting objects.

This work concerns a single cardinality of problem 475. It makes no claim of historical priority, acceptance by an external project or independent human review.
