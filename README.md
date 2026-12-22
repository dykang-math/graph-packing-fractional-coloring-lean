# Graph packing and fractional chromatic number

**Paper authors** — Dong Yeap Kang, Jaehoon Kim and Lu-Ming Zhang

**Lean formalization**

This is the Lean formalization of the work (https://arxiv.org/abs/2612.33206) by Dong Yeap Kang, Jaehoon Kim and Lu-Ming Zhang.

The Lean formalization was developed by Dong Yeap Kang with substantial assistance from OpenAI Codex.

This repository contains the Lean 4 statements and proofs of all four theorems and five lemmas in *Graph packing and fractional chromatic number*. The results include both parts of Theorem 1.2.

[Lean entry point](Papers/Paper02/Main.lean) · [Combined results](Papers/Paper02/Results.lean) · [Theorem index](#theorem-index) · [Build and check](#build-and-check)

## Abstract

Let $H$ and $G$ be graphs on $n$ vertices with maximum degrees $\Delta(H),\Delta(G)\geq1$, and let $\Delta_0=\min\lbrace \Delta(H),\Delta(G)\rbrace$. If one of them has fractional chromatic number at most $r\geq2$, then $H$ and $G$ pack whenever

$$
\Delta(H)\Delta(G)\leq cn\max\left\lbrace 1,\frac{\log\Delta_0}{\log r}\right\rbrace
$$

for an absolute constant $c>0$. This answers a question of Allen, Böttcher, Skokan and Sudakov for graphs of bounded chromatic number. The bound is sharp up to an absolute constant even when both graphs have chromatic number at most $r$. It suffices that every neighborhood in one of the graphs induces a graph of fractional chromatic number at most $r$, so triangle-free graphs admit the same logarithmic improvement as bipartite graphs. For arbitrary graphs, a simpler version of the proof gives a packing when $\Delta_0$ is sufficiently large and

$$
\Delta(H)\Delta(G)\leq(1-\Delta_0^{-1/100})n.
$$

## Theorem index

[Graph packing](Papers/Shared/GraphTheory/Packing.lean#L30-L34) means that a bijection of the vertex sets maps each edge of the first graph to a nonedge of the second. Write $d=\min\lbrace \Delta(H),\Delta(G)\rbrace$ and $B=\max\lbrace \Delta(H),\Delta(G)\rbrace$. For real $r\ge 2$, $L_r(s) := \max\lbrace 1,\log s/\log r\rbrace$ for $s>0$, with $L_r(0)=1$.

**Theorem 1.2** gives absolute constants $c>0$ and $C\ge 1$ that work for every positive integer $n$ and every real $r\ge 2$.

1. Let $H$ and $G$ be graphs on $n$ vertices. If $\chi_f(H)\le r$ and $dB\le cnL_r(d)$, then $H$ and $G$ pack. The graph $H$ may have the larger maximum degree. The formal statement also covers $d=0$ and $d=1$.
2. For any prescribed maximum degrees $1\le d\le B<n$ with $dB\ge CnL_r(d)$, there are two graphs on $n$ vertices with exactly those maximum degrees and chromatic numbers at most $r$ that do not pack. The two degrees may be assigned in either order.

The [fractional coloring condition](Papers/Paper02/Fractional.lean#L20-L22) uses weights on independent sets. It is [equivalent](Papers/Paper02/Applications/FractionalNumber.lean#L86) to the existence of a random independent set containing each vertex with probability exactly $1/r$. See also [Theorem 1.2 stated with numerical chromatic numbers](Papers/Paper02/Applications/RealForm.lean#L19).

The declarations in the table are in `Papers.Paper02`. The links in the last two columns point to the proposition and its proof, respectively.

| Result | Scope | Statement | Proof |
| --- | --- | --- | --- |
| Theorem 1.2 | Both bounds with a single choice of the two constants | [`Theorem12`](Papers/Paper02/Statements.lean#L46) | [`theorem12`](Papers/Paper02/Results.lean#L19) |
| 1.2(i) | Packing under the [global fractional coloring hypothesis](Papers/Paper02/Statements.lean#L18-L25) | [`MainPartI`](Papers/Paper02/Statements.lean#L42) | [`mainPartI`](Papers/Paper02/LocalPacking.lean#L72) |
| 1.2(ii) | [Nonpacking examples](Papers/Paper02/Statements.lean#L29-L38) with the prescribed maximum degrees | [`MainPartII`](Papers/Paper02/Statements.lean#L43) | [`mainPartII`](Papers/Paper02/Results.lean#L16) |
| Theorem 1.3 | The bound in (i) when [each neighborhood](Papers/Paper02/Fractional.lean#L126-L127) satisfies $\chi_f(H[N_H(z)])\le r$ | [`Theorem13`](Papers/Paper02/Statements.lean#L48) | [`theorem13`](Papers/Paper02/LocalPacking.lean#L70) |
| Theorem 1.4 | For sufficiently large $d$, arbitrary graphs pack if $dB\le (1-d^{-1/100})n$ | [`Theorem14`](Papers/Paper02/Statements.lean#L50-L56) | [`theorem14`](Papers/Paper02/Polynomial.lean#L50) |
| Lemma 3.1 | Extend a [good state](Papers/Paper02/Discount.lean#L101) by one round | [`Lemma31`](Papers/Paper02/LocalPacking.lean#L24-L33) | [`lemma31`](Papers/Paper02/LocalPacking.lean#L35) |
| Lemma 3.2 | Complete a final good state while preserving all committed assignments | [`Lemma32`](Papers/Paper02/Finish.lean#L48-L58) | [`lemma32`](Papers/Paper02/Finish.lean#L60) |
| Lemma 3.3 | Construct a doubly stochastic matrix with entrywise bounds from rectangle and line estimates | [`Lemma33`](Papers/Paper02/Balance.lean#L106-L111) | [`lemma33`](Papers/Paper02/Balance.lean#L113) |
| Lemma 4.1 | A [single outcome](Papers/Paper02/Outcome.lean#L35) meets the conflict, size, degree, fourth-order, line and edge conditions | [`Lemma41`](Papers/Paper02/OutcomeLemma.lean#L39-L55) | [`lemma41`](Papers/Paper02/OutcomeLemma.lean#L57) |
| Lemma 5.1 | A two-sided deviation bound for functions of independent trials, using the effect of replacing one outcome by its inactive value | [`Lemma51`](Papers/Paper02/Deviation.lean#L81-L90) | [`lemma51`](Papers/Paper02/Deviation.lean#L92) |
| Theorem 7.1 | The examples in (ii) already exist when $dB\ge CnL_r(n/B)$, with [real division](Papers/Paper02/Statements.lean#L40) | [`Theorem71`](Papers/Paper02/Statements.lean#L58) | [`theorem71`](Papers/Paper02/Results.lean#L13) |

Theorem 1.3 implies Theorem 1.2(i), and Theorem 7.1 implies Theorem 1.2(ii). The declaration [`explicit_constants`](Papers/Paper02/Results.lean#L21-L25) gives $c=10^{-5}$ and $C=10^{10}$. Theorem 1.4 uses a [separate weight update](Papers/Paper02/SurvivalRound.lean) and shares the outcome and completion arguments. The [uniform estimates](Papers/Paper02/UniformErrors.lean#L207) in Lemma 4.1 use a threshold chosen before the graphs and trials.

## Build and check

The project uses [Lean 4.36.0](lean-toolchain) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [Lake manifest](lake-manifest.json) pins the dependencies.

With Git and [Elan](https://github.com/leanprover/elan) installed, clone the repository and enter the project directory.

```bash
git clone https://github.com/dykang-math/graph-packing-fractional-coloring-lean.git
cd graph-packing-fractional-coloring-lean
```

From the repository root, fetch the Mathlib cache and build the project.

```bash
lake exe cache get
lake build
```

To check the [root import](Papers.lean), inspect the joint proof and list its axioms, run the following in Bash.

```bash
lake env lean --stdin <<'LEAN'
import Papers
#check Papers.Paper02.explicit_constants
#print Papers.Paper02.all_results
#print axioms Papers.Paper02.explicit_constants
#print axioms Papers.Paper02.all_results
LEAN
```

To inspect the statements directly through the paper's entry point, run

```bash
lake env lean --stdin <<'LEAN'
import Papers.Paper02.Main
open Papers.Paper02
#print Theorem12
#print MainPartI
#print MainPartII
#print Theorem13
#print Theorem14
#print Theorem71
#print Lemma31
#print Lemma32
#print Lemma33
#print Lemma41
#print Lemma51
#check all_results
LEAN
```

The combined proof [`all_results`](Papers/Paper02/Results.lean#L30-L33) has type

```lean
Theorem12 ∧ Theorem13 ∧ Theorem14 ∧ Theorem71 ∧
  Lemma31 ∧ Lemma32 ∧ Lemma33 ∧ Lemma41 ∧ Lemma51
```

Both `explicit_constants` and `all_results` depend only on `propext`, `Classical.choice` and `Quot.sound`.

### Full audit

On Linux or WSL with Python 3.10 or newer, the [audit](Scripts/Paper02/audit.py) checks [expanded statements](Scripts/Paper02/Expanded.lean), [type and proof dependencies](Scripts/Paper02/Kernel.lean) and the axioms of 961 declarations in the [paper](Scripts/Paper02/Audit.lean) and [shared modules](Scripts/Paper02/SharedAudit.lean). It writes its results to `Logs/Paper02/`.

```bash
python3 -B Scripts/Paper02/audit.py
```

For additional checks after the audit, [recompile from isolated sources](Scripts/Paper02/rebuild.py) and [replay the exported proof dependencies](Scripts/Paper02/replay.py) with the pinned toolchain.

```bash
python3 -B Scripts/Paper02/rebuild.py -j 3
python3 -B Scripts/Paper02/replay.py
```

## License and acknowledgements

The original Lean formalization and verification scripts in this repository are licensed under the [Apache License, Version 2.0](LICENSE) (`Apache-2.0`). This grant covers the code only. It does not extend to the paper or its abstract.

The two adapted graph theory modules retain their original copyright notices and [Apache 2.0 license](LICENSES/Apache-2.0.txt). See [NOTICE.md](NOTICE.md) for their sources and a summary of the changes.
