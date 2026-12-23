# Five missing steps in a prime cyclic group

This note describes the argument formalized in Lean. It concerns a single cardinality in Erdős problem 475. It makes no claim of priority. The final finite computation and its trust boundary are described below.

## Statement

Let $p$ be prime and $A\subseteq\mathbb Z/p\mathbb Z$ with $0\notin A$ and $\lvert A\rvert+6=p$. Thus five of the $p-1$ nonzero residues are missing. There is a listing $a_1,\dots,a_{p-6}$ of $A$ without repetition such that
$$
  \sum_{i=1}^{m} a_i\ne\sum_{i=1}^{n}a_i
  \quad(1\le m<n\le p-6).
$$
The empty sum is excluded. Zero can occur once. There is no hypothesis on the total sum.

For example, with $p=11$, remove $2,6,7,8,10$. The order $1,3,4,5,9$ has nonempty sums $1,4,8,2,0$ modulo 11. The last zero is allowed because the initial zero is outside the comparison.

[PentFive.lean](PentFive.lean) gives this formulation as `Erdos475.omit_five`. The equivalent subtraction convention for primes at least seven, `Erdos475.five_all`, also covers the empty set at $p=2,3,5$ by truncated natural subtraction. The proof uses the [original predicate](https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/475.lean#L40-L43) verbatim. The verifier compares both conclusions with the expanded predicate in a fresh process.

## From four omissions to five

The preceding dense constructions of [Josep Tormo Costa](https://github.com/jotorcos/erdos-475-results/blob/35c92d46f03676a0cf794d3f8abd451bd35170e4/followup-hx29xm/README.md) and [Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/1651633ef313674018085b99981d1bd808da56c7/erdos/475-graham-rearrangement/notes/paired-quartet.md) cover four omissions, or $p-5$ available elements. Here we allow five omissions, or $p-6$ available elements. In the example above, the omissions sum to zero modulo 11 and no two are opposites. All five omissions are therefore unpaired, beyond the limit of four in the earlier construction.

## Where the case split comes from

Write $C=\mathbb F_p^\times\setminus A$. Permuting the entries of $C$ and multiplying by a common unit preserve solvability. If the sum of $C$ is nonzero, rescale it to one. Choose a missing step $x>1$ whose predecessor is available. Replace $x$ by $x-1$ in the omissions. This gives a zero-sum instance. Rotate its cycle to begin with $x$, then change that first step to $x-1$. This translates every nonempty partial sum by the same amount. [General.lean](../../seis/dinamica/lean/General.lean) handles existence of the predecessor and the reduction. A pair of opposite omissions leaves at most three unpaired omissions, so [CuatroLibres.lean](../../seis/dinamica/lean/CuatroLibres.lean) applies.

* For $p\ge22490$ the earlier [effective bound](../../seis/dinamica/lean/Omisiones.lean) applies directly. In the zero-sum argument a collision in a discrete ball produces integer representatives with sum zero after rescaling. If the positive mass is $S$ and $8S+7\le p$, two paths in integer intervals give the required cycle.
* For $p\le509$ there is a separate kernel-checked finite proof. The first stage through 127 normalizes to include 1. It checks 458,526 rows by the opposite-pair result, strict descent or an explicit ordering. The second stage treats the 66 primes from 131 to 509. It certifies 23,062,930 ordinary representatives and 16 exceptional representatives. Their images cover 9,464,700,146 distinct zero-sum five-element sets across those 66 primes. These counts refer to sets of omissions, before the general reduction to arbitrary sums.
* For $509<p<22490$, the obstruction argument below gives a finite predicate on explicit integers. The 2,418 primes here run from 521 to 22,483. Only this part uses compiler evaluation.

For the second finite stage, the elementary symmetric coefficients of degrees two through five give an injective key after normalization on the chosen representatives. The proof shows scaled images have the asserted sizes and no overlaps. It separately treats short orbits and identifies the total with the number of zero-sum sets by a counting recurrence. A successful entry supplies an opposite pair, a construction below, or a full list whose steps and prefix sums are checked. The packing proof includes carry, borrow and reduction bounds. See [Fin5Coverage.lean](finito/Fin5Coverage.lean), [Fin5TableSound.lean](finito/Fin5TableSound.lean) and [Fin5Through509.lean](finito/Fin5Through509.lean).

## Three sufficient constructions

Write $p=2n+3$. Choose two of the five coordinates, let $P$ be the negative of their sum, and scale by $q/P$ for $q\in\{1,2,3\}$. The absence of opposite pairs makes $P$ nonzero. We seek centered representatives
$$
 (x,-x-q,\ \varepsilon s,-\varepsilon(s+g),\ q+\varepsilon g).
$$
Put $h=n-s-g$. [Fin5Gate.lean](finito/Fin5Gate.lean) specifies the sign convention, positivity, size constraints and six distinct magnitudes, including the auxiliary magnitude $g$. It excludes $x\in\{q,g-q,g\}$ and $s-q\le x\le s$. The other conditions are as follows. Excluded intervals contain both endpoints.

| $q$ | Minima for $g,h,s-g$ | Exclude for $h-g$ | Exclude for $s-2g$ | Also exclude for $x$ |
|---|---|---|---|---|
| 1 | 12, 11, 13 | $[-9,7]$ | $[-7,9]$ | $g+1,g+2,s+g+1$ |
| 2 | 9, 9, 9 | $[-13,7]$ | $[-15,8]$ | $n-3,s+2,s-4$ |
| 3 | 7, 7, 7 | $[-8,6]$ | $[-8,8]$ | $2$ |

A symmetric cycle missing the two steps $\pm q$ is built by joining blocks and reversing one traversal. Three disjoint contractions restore those two steps and the auxiliary step. Each contraction deletes an intermediate vertex, so simplicity is preserved. [PentApply.lean](PentApply.lean) states exactly the adjacency requirements, and [PentGate.lean](PentGate.lean) derives them from the inequalities.

The formal proof uses a common block construction for all three scales. Finite masks certify which additional adjacent indices can be requested one at a time. [PentBook.lean](semillas/PentBook.lean) certifies the positive entries from explicit paths, joins and symmetries. [PentGlobal.lean](PentGlobal.lean) reduces unbounded lengths to finitely many inclusion tests using order, parity and distance from endpoints. [PentCuts.lean](semillas/PentCuts.lean) discharges them with five grids, 2,065 batches and 1,051,100 inclusions. The final result [PentRows.lean](PentRows.lean) has no outstanding table premise.

## Eliminating possible failures

For a fixed pair, at least one of the three scales unwraps the other three coordinates to integer sum $q$. If the first scale wraps, all three have the same sign and at least two magnitudes exceed $p/4$. Doubling works when exactly two do, tripling when all three do. Boundary coordinates and the exceptional negative pair at $q=3$ are retained. The classification is in [PentScaleShape.lean](escala/PentScaleShape.lean).

A failed test at such a scale gives a short linear equation. For example, $g=t$ gives $e=q+\varepsilon t$ on the normalized triple, hence $qz_e-(q+\varepsilon t)P=0$ in the original coordinates. The [raw reduction](escalaFilas/PentRaw.lean) handles the three regular alternatives and the special restrictions used below. [PentNormal.lean](normal/PentNormal.lean) proves that the 984, 1,082 and 856 raw rows reduce to a family of 891 linear forms for the chosen pair. A constant row vanishes on the zero-sum hyperplane. Each scaling factor used in the reduction is invertible, and a discarded equation would force a zero, repeated or opposite coordinate. Up to permutation and the stated equivalences there are 176 types.

1. Choose the least type attained by any counterexample at the fixed prime. Permute coordinates so its canonical row $u$ vanishes. No row of smaller type can vanish on a permuted counterexample. This minimality is proved in [PentLeast.lean](PentLeast.lean).
2. Pick a pair and enumerate all remaining choices of a second row $v$. In the four coordinates left after eliminating the fifth, take the skew matrix $W$ of complementary minors of $u,v$. Check that its rank witness survives the relevant primes. A row $f$ with $Wf=0$ kills the entire plane. A forbidden such row or one of smaller type eliminates that branch.
3. Choose a pair for which each remaining third row $f$ has $Wf\ne0$ over the integers. When necessary, a verified identity restricts the allowed scales. In coordinates reordered to put the pair first, the three identities are $4z_3=P$, $3(z_3-z_4)=P$ and $z_3=-6P$, using one-based indices. The corresponding sets of scales are $\{1,3\}$, $\{1,2\}$ and $\{2,3\}$. The checker verifies the identity and the nonvanishing conditions in the branch where they are used.
4. Put $v'=Wf$, and let $g'$ be the gcd of its coordinates. For every candidate prime dividing $g'$, keep the **whole plane**. Two columns $X,Y$ with a checked nonzero minor give all projective points as $X$ and $tX+Y$ for $0\le t<p$. This step precedes any test for a degenerate integer vector. Otherwise the primitive vector $v'/g'$ spans the possible line. [PentBlade.lean](exterior/PentBlade.lean) proves all three linear algebra implications.
5. On a nondegenerate line, look for a pair whose admissible rows all have nonzero integer dot products with its generator. A failing input must have prime dividing at least one such product. The divisor table is constructed inside Lean. [PentSieveOK.lean](PentSieveOK.lean) proves inclusion of every relevant divisor. A zero argument or index outside the table makes a divisor check fail. The bound 3,694,084 therefore does not enter the proof as a trusted estimate.
6. If needed, test the full prime range below the lifting threshold on that line. A candidate point can be discarded by degeneracy, a gate, a short lift, or a certified exceptional ordering. The evaluator's inverse routine only proposes a multiplier. Soundness follows from the actual scaled coordinates. [PentProbe.lean](PentProbe.lean) and [PentReject.lean](PentReject.lean) verify these implications.

The Lean enumeration does not rely on the earlier program's symmetry reduction of planes, deduplication of lines, sieve counts, or external list of answers. It can try different pairs. The proof uses the fact that **every** chosen pair of a counterexample has an obstruction. One successful exhaustive branch suffices.

## Checks and scope of trust

[PentGuards.lean](PentGuards.lean) checks the two exceptional classes at 541 and 577, failure on zero or out-of-range sieve queries, and two short lifts at 569 and 571. A separate enumeration of rank losses found just two points that escaped the gates in 1,193,678 projective points. As a focused check, the kernel evaluates the complete projective families containing these points, 570 and 572 tests respectively, with an empty list of exceptional words. In the first family, rejecting the degenerate integral direction before checking lost rank would skip the whole family in that branch. Removing the corresponding word at 541 or 577 makes its test fail. [PentWords.lean](PentWords.lean) verifies 535 and 571 steps respectively.

The unbounded mathematical proof and all other finite certificates reduce the assertion to a single closed Boolean equality. [PentConditional.lean](PentConditional.lean) proves that implication with only the usual base dependencies. [PentSweep.lean](PentSweep.lean) uses `native_decide` to evaluate the equality itself. Lean 4.37.1 reports one generated dependency for that evaluation. This step requires trust in compilation and execution. A reviewer requiring only kernel reduction can check the implication and both outer ranges, with the finite equality still a premise in the middle range.

[Adrián González Mesa · Citation](../../../../CITATION.cff) · [CC BY 4.0](../../../../LICENSE-CC-BY-4.0)
