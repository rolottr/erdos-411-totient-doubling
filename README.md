# Erdős #411 · Eventual doubling under $g(n)=n+\varphi(n)$

**v0.2.0 · Partial results.** The full [Erdős–Graham problem](https://www.erdosproblems.com/411)
and the Cambie variant remain open. Nicolas Fernando Martini
([nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com)).

For positive integers $n,r$, suppose that $g^{k+r}(n)=2g^k(n)$ for every
sufficiently large $k$, where powers denote iteration. Cambie's conjecture
in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/411.lean)
says this happens exactly when $r=2$ and some iterate $g^j(n)$ equals
$2^\ell q$ with $j\ge0$, $\ell\ge1$ and $q\in\{2,3,5,7,35,47\}$.
The entry condition matters. For example, 18 has odd part 9, but
$g(18)=24=2^3\cdot3$.

## What v0.2.0 proves in Lean

[`Erdos411.effective_reduction`](Erdos411/Effective.lean) proves that the
local `Cambie` equality holds **if and only if both searches below fail for
every value of their outer parameter**. Write $\omega(m)$ for the number of
distinct prime factors of $m$.

1. **Period two.** For $k\ge7$, set $C=3k+2$. Seek odd $m$ with
   $\omega(m)=k$, $Cm\le C^{2^k}$, $3\varphi(m)=2(m+1)$ and
   $3p=4m+1$ for a prime $p$. When $k=7$, require $35\mid m$.
   A hit gives a counterexample with $(n,r)=(2m,2)$.
2. **Higher periods.** For a prime $p>10^{60}$ congruent to 7 modulo 8,
   take $2\le s$, $s+1\le15+4\log(1+\log p)$ and $1\le e\le s$.
   Start at $u_0=p^{e-1}(3p-1)/4$. Seek $s$ strictly increasing odd steps
   $u_{i+1}=u_i+\varphi(u_i)/2$ with $4\mid\varphi(u_i)$ and endpoint
   $u_s=p^e$. A hit gives $(n,r)=(2u_0,s+1)$.

Each search is finite at fixed $k$ or $p$. Both parameters remain unbounded.
[The proof outline](REDUCTION.md) explains the reductions and the remaining gap.

All names below lie in the `Erdos411` namespace.

| Result | Theorems |
| --- | --- |
| The four odd solutions with $\omega(m)\le6$ are $5,35,1295,1679615$. Only 5 and 35 have prime partners. Seven factors require $35\mid m$. | [`odd_r2_eq_card_le_six`, `period_two_gap`](Erdos411/Classification.lean) |
| The period-two equivalence holds when the odd parts of all sufficiently late iterates have at most six distinct prime factors. | [`period_two_alternative`, `erdos_411_r2_iff_cambie_of_card_le_six`](Erdos411/Classification.lean) |
| An obstruction or a rising arc reconstructs an actual orbit. | [`Obstruction.counterexample`, `RisingArc.solution`, `cambie_reduction`](Erdos411/Reduction.lean) |
| The exponent is at most $s=r-1$. The period has the logarithmic bound above. | [`exact_bottleneck`, `RisingArc.exponent_bound`](Erdos411/Drift.lean), [`RisingArc.period_bound`](Erdos411/Period.lean) |
| The initial ratio satisfies $3\varphi(u_0)<2u_0$ when $s\ge2$. The inequality alone does not force a factor of 11. | [`RisingArc.first_ratio`, `RisingArc.second_step`, `missing_eleven`](Erdos411/FirstRatio.lean) |
| For every prescribed length and exponent, arbitrarily large prime starts allow that many slow rises with $8u_s<7p^e$. These paths miss the endpoint. | [`Slow.sparse`, `Slow.primes`, `Slow.retain`, `Slow.undershoot`](Erdos411/Slow.lean) |

The two auxiliary files `FirstRatio` and `Slow` are separate imports.
The [41-name audit list](scripts/lean/audit-v020.txt) includes the remaining
supporting results and witnesses. We also audit `RisingArc.exponent_bound`
directly.

## Computational evidence (Gate 0)

[Methods, scripts and exact domains](gate0/README.md) are separate from the
Lean proofs. The following stronger lower bounds apply to the prime at the
drop of a hypothetical cycle. They give no bound on the initial seed.

| Period | Computational lower bound | Check |
| --- | --- | --- |
| 3 | $p>10^{695}$ | [Two cases](gate0/bounds/verify.py) |
| 4 | $p>10^{38000}$ | [Four cases](gate0/bounds/verify.py) |
| 5 | $p>10^{650000}$ | [Eight cases](gate0/bounds/period5.py) |

Python also rules out $\omega(m)=8$ with least prime at least 7.
Python and JavaScript agree on 3,627 reverse tests. The larger search report
records no solutions for seven factors or for the specified eight-factor
branches covering 797,873 prefixes. This release reproduces the prefix
counts only for those larger searches. The final two-prime checks from
that report remain unverified here.

## What is preserved from v0.1.0

The [six original modules](https://github.com/rolottr/erdos-411-totient-doubling/tree/b3599f29a27e35dd7b33eee70cdd7e537657cf41/Erdos411)
and [36 named checks](scripts/lean/audit-v010.txt) cover parity, impossibility
of $r=1$, sufficiency of orbit entry, the prime-power reduction, the
four-factor classification, $p>10^{60}$ for all higher periods and explicit
witnesses. The [original C searches](search/) and [published v0.1.0 logs](logs/)
remain available. The [earlier README](https://github.com/rolottr/erdos-411-totient-doubling/blob/v0.1.0/README.md)
gives the original search ranges.

## Reproduce the results

Use Linux with elan, Git, Python 3.10 or later, Node.js 22, a C compiler and
GNU coreutils. Lean and Mathlib are pinned to **v4.34.1**. From the repository root run

```bash
sha256sum --check SHA256SUMS
lake exe cache get
./verify.sh
```

The verifier scans the sources, builds `Erdos411`, `Erdos411.FirstRatio` and
`Erdos411.Slow`, checks package pins and replays all 22 local modules with
`leanchecker`. It audits 71 distinct names (seven overlap between the two
lists, plus the separate exponent check). The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. The original Python checks,
C self-tests and Gate 0 scripts run next. The full historical C searches
are outside this command. To run only the new arithmetic checks use
`bash gate0/verify.sh`.

The text of [`Cambie`](Erdos411/Reduction.lean) matches the upstream theorem
type after splitting on whitespace (Git blob
`797badbbb3679e9bd625218e38435d425154ce64`). This comparison uses the local
definition of `g`. There is no kernel bridge to the upstream module.

## Prior work and citation

The problem is due to Erdős and Graham, and the proposed classification
to Stijn Cambie. See [Steinerberger](https://arxiv.org/abs/2504.08023) on
period two, [Hercher](https://arxiv.org/abs/2504.19915) on the auxiliary
totient equation, [Wilder](https://github.com/jaredwilder/erdos-graham-203-411-corpus)
on finite exclusion trees, [Balsa](https://github.com/davidbp87-droid/erdos-411-r34-bottleneck)
on earlier bounds for periods three and four, and
[White and Claude](https://erdosproblemaday.com/report/411) on transient
families. We make no priority claim. See the [status check](PRIOR_WORK.md).

Licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).
