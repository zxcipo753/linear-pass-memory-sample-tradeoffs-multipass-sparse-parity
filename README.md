# Linear pass dependence in memory-sample tradeoffs for multipass sparse parity

Qian Peng (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and Peiwei Wu  
December 27, 2026

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

The learner scans the same word of $T$ independent labeled examples in the same order $p$ times. A branching program retains $M$ bits between examples, including at pass boundaries and at the output. Transition computation is unrestricted. We ask for exact recovery with probability at least $2/3$. All logarithms below are binary.

## Results

| Setting | Bound | Scope |
| --- | --- | --- |
| Dense linear recovery over $\mathbb F_q$ | $\Theta_\alpha((n+n^2/p)\log q)$ bits | All $p\ge1$, $\alpha n\le k\le n/2$ for fixed $\alpha>0$, budgets from $n+4$ to $2^{o(n)}$ examples. The upper bound uses $n+4$ examples. |
| Binary weight one | $\Theta(\log n+n/(pM))$ examples | All $p\ge1$ and $M\ge\lceil\log n\rceil$, for sufficiently large $n$. |
| Boolean polynomials of fixed degree at most $d$ | $pM=\Omega_d(nD_d)$ or $T=2^{\Omega_d(n)}$ | $D_d=\sum_{j=0}^d\binom nj$. The one-pass buffer matches the space order for fixed $p$ at sufficient subexponential budgets. |

For a binary secret of weight $1\le k\le n/2$, Theorem 1 gives a transcript bound at every width. For $n\ge 2^{20}$ and $pM\le 2^{-20}nk$ it also gives

$$
\log T\ge\frac{k}{6144}\min\left\{\log\frac nk,\log\frac{nk}{pM}\right\}
-\frac{\log p+2}{3}-1.
$$

Theorem 2 specifies where the bounds match on the logarithmic scale. For $k=\Theta(\log n)$ and fixed $p\ge2$, polynomial sample budgets still leave a gap between $\Omega_p(n\log n)$ necessary bits and $O(n\log^2 n)$ sufficient bits. Equation (21) is an unproved sufficient condition. No theorem assumes it.

**Full-data optimum.** Write $N_q=\binom nk(q-1)^k$. For any slice with $2^M\ge N_q$, $p\ge P(N_q,M)$ suffices to attain the optimal average success available from the entire word. Section 6.4 defines the batch count $P(N_q,M)$ only on this width domain. With six targets and width four the proposed recurrence would stall, and no learner of that width can return more than four distinct answers for fixed coins.

## Reproduction

Use Python 3.10 or newer for the native `int.bit_count()` operation and keep assertions enabled. The program uses only the standard library. It includes a fallback on interpreters without the native operation. From this directory run the commands below.

```sh
OMP_NUM_THREADS=1 python3.13 -B -s verify.py
tectonic -X compile main.tex
```

Any Python 3.10 or newer may replace `python3.13`. Do not use `-O` or `PYTHONOPTIMIZE`. Successful verification ends with `All exact finite checks passed.` and exit code zero. The bibliography is embedded in `main.tex`. Tectonic uses its standard package bundle.

## What the checks cover

- Six fixed two- and three-pass programs give 26,594 complete words and 912 consistent targets. The checks compare direct counts with propagated masses and test the bounds before, at and after an interval endpoint.
- The script enumerates 3,098 proper subspaces over the prime fields of orders 2, 3 and 5. Of 156 individual projected block trials, all 80 with compressed rank $n$ recover the vector. The script retains explicit products for comparison. These trials do not measure the persistent memory of the twelve-trial algorithm.
- The script checks 144 admissible batch schedules with $2^M\ge N_q$, rejects the width-four counterexample and enumerates 116,580 binary weight-one occupancy cases, counting repeats across memory values.
- Other checks cover small coordinate covers, coding thresholds, rectangle averages, polynomial distances and derivative identities. Section 10 gives the precise scope. The universal bounds and asymptotic probability estimates are analytic.

## Citation

Qian Peng and Peiwei Wu. *Linear pass dependence in memory-sample tradeoffs for multipass sparse parity*. 2026. See [CITATION.cff](CITATION.cff) for author identifiers and software citation details.


## Lean 4 Companion Archive (v1.0.0)

The release archive `multipass-sparse-parity-lean4-v100.tar.gz` (24,415 checked declarations across 565 roots in Lean 4.35.0, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) certifies all five numbered results (Theorems 1–3, Lemma 4, Corollary 5, including all four regimes of Theorem 2, both parts of Theorem 3, and interval estimates (7), (10), (11), (11a)) in the finite program model. See `SCOPE.md` inside the archive for exact scope boundaries and excluded auxiliary displays (12), §6 alternatives, (19), twelve-trial/determinant variants, polynomial bias-tail induction, §9/§10. Note: `manuscript.sha256` inside the archive records the hash of the staged manuscript prior to inserting the `Formalization` paragraph; all mathematical sections (1–10) are identical.
