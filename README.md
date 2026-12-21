# Three binary observations certify four-arm spiral alignment

**Can three local observations certify a symmetry of an entire continuous pattern?** Yes for these four spiral arms. Two observations always leave a false match.

Unroll the plane using angle $t$ in radians and log radius $y$. For each slope $k$ in $\{1/2,3/4,1,5/4\}$ the windings lie on $y=k(t+2\pi m)$ for integer $m$. Measure the perpendicular distance to each family. The score is the second smallest of the four distances, counting ties. A zero score is a crossing of at least two arms.

Add the same unknown shift $(a,b)$ to each of three locations. Ask only whether the score is zero.

| Probe | Angle | Log radius | Candidates left in one period cell after a yes |
|---|---:|---:|---:|
| First | $0$ | $0$ | 40 |
| Second | $\pi$ | $15\pi/4$ | 8 |
| Third | $0$ | $2\pi$ | 1 |

The counts illustrate the geometry. On a half-open cell with sides $2\pi$ and $30\pi$, the crossing sites have coordinates $(-i\pi/3, i\pi/12)$ modulo the cell, where $0\le i<360$ and at least one of $20,24,36,45$ divides $i$. Keep the indices for which adding 45 still gives a crossing, then those for which adding 24 does too.

## Why this settles the continuous question

Solving pairs of winding equations puts every crossing in the four arithmetic families described above. Three positive tests force the height index to be divisible by both 45 and 24, hence by 360. The angle is then an integer number of full turns. Conversely, shifts in $2\pi\mathbb Z\times30\pi\mathbb Z$ preserve every arm distance, hence the entire score.

The lower bound lets the observer pick **any two real points**. For two hits the proof uses reflection and exchange, with a separate argument when that shift is a period. With one hit it constructs alternative placements on the crossing families. Two misses remain misses under a sufficiently small displacement. Thus even recording negative answers cannot reduce the minimum to two.

A witness set distinguishes one chosen pattern from every competitor. Choosing one set that distinguishes every possible pair is a different problem. The distinction explains why this three-test result and the 42-test result for a finite rotation family can coexist.

## What Lean checks

- `ElasticSpiral.Limits.exact_three` proves both the exact period lattice criterion and a counterexample for every pair of real locations.
- `ElasticSpiral.Recovery.three_iff_period` equates the three positive readings with invariance of the full real-valued score at every point.

This is certification of a given reference up to a period, for exact crossing bits at fixed real locations. The translation is common to every probe. The result does not recover an arbitrary real translation, estimate prime gaps or analyze finite precision.

[Read the independent statements](Challenge.lean) · [Inspect the proofs](Solution.lean) · [Review the comparison](comparator.json)

## Reproduce

The project pins Lean and Mathlib v4.37.1. From a fresh checkout with elan installed, run the following commands. The cache step is optional.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Comparator uses Linux and bubblewrap. The deliberate `sorry` placeholders in the independent Challenge mark the statements to compare. The Solution and its proof dependencies have no holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Origin

This result appears in *Elastic Spiral I* by Cassandra Gustafson (Elastic_Spiral_01.pdf, pp. 4–5, “Three checks recognize a match” and “How the three checks work”, 19 December 2026). The private source is cited for provenance. This repository contains the full definitions and proofs needed to read and check the claims.

Cassandra Gustafson directed the work in natural language. AI systems developed the mathematical arguments and generated the Lean statements, proofs, examples and exposition. The work has had no independent human peer review. Historical priority remains open. See [sources and methods](formalization.yaml).

[Apache License 2.0](LICENSE)
