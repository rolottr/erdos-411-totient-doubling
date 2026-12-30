# Gate 0 arithmetic checks

Run `bash gate0/verify.sh` from the repository root with Python 3 and Node.js 22.
The scripts use the standard libraries. Expected violations in the self-tests
must be followed by successful positive controls. Comparisons use integer
arithmetic. Printed decimal approximations are for orientation only.

## Period two

For an odd solution of $3\varphi(m)=2(m+1)$, write the distinct prime
factors in increasing order as $q_1,\ldots,q_k$. Coprimality with the totient
forces squarefreeness and rules out any $q_i\mid q_j-1$. See the
[calibration argument](calibration/proof.md) for the next-prime bounds.

| Domain | Result | Replay here |
| --- | --- | --- |
| $k\le6$ | $5,35,1295,1679615$ | Lean and both Python programs |
| $k=7$, $35\nmid m$ | No solutions | Lean and [calibration](calibration/verify.py) |
| $k=8$, $q_1\ge7$ | No solutions in 1,758 search nodes | [Python enumeration](bounds/verify.py) |

In the enumeration let $P$ denote the prefix product and $F=\varphi(P)$.
With $j\ge2$ factors still to come, the smallest remaining prime $q$ satisfies
$3F(q-1)^j<2Pq^j+2$. Divide by $q^j$ to see that this test becomes stricter
as $q$ increases. The strict inequality uses the distinctness of the remaining
factors. For a nonempty prefix and two remaining factors $q,t$, set
$f=F/2$ and $d=3f-P$. The final equation gives

$$
(dq-3f)(dt-3f)=(3P+3)f-P.
$$

The verifier scans the short intervals directly and uses divisor pairs for
long intervals. Some intermediate integers exceed 64 bits. The primality
test uses the first twelve prime bases and stops outside the range proved by
[Sorenson and Webster](https://arxiv.org/abs/1509.00864).

### Larger searches with partial replay

A separate C++ search reported zero solutions for each row below. The
original terminal search program is unavailable here. [prefixes.py](bounds/prefixes.py)
regenerates and counts the sorted prefixes with two primes left to choose.
Agreement on these counts does **not** check the last two factors or certify
the reported exclusions.

| Domain reported | Prefixes |
| --- | ---: |
| All $k=7$ | 272,676 |
| $k=8$, $35\nmid m$ | 18,909 |
| $k=8$, $(q_1,q_2)=(5,7)$ and $q_3\ge79$ | 109,661 |
| $k=8$, $(q_1,q_2)=(5,7)$ and $q_3\in\{53,59,73\}$ | 669,303 |

The three eight-factor rows total 797,873 prefixes. The report left
$(5,7,q_3)$ with $q_3\in\{37,47,67\}$ unresolved. In particular,
the seven-factor count also appears in [Wilder's corpus](https://github.com/jaredwilder/erdos-graham-203-411-corpus).
No larger-search exclusion is a premise of the Lean proofs.

## Higher periods

The following checks combine the [rising arc argument](../REDUCTION.md)
with exact product inequalities. The lower bounds concern the prime $p$
at the drop, for any exponent $e$. They do not refer to the initial seed.

| Period | Bound on $p$ | Intermediate divisibility patterns | Replay |
| --- | --- | ---: | --- |
| 3 | $p>10^{695}$ | 2 | [verify.py](bounds/verify.py), B |
| 4 | $p>10^{38000}$ | 4 | [verify.py](bounds/verify.py), C |
| 5 | $p>10^{650000}$ | 8 | [period5.py](bounds/period5.py) |

Let $s=r-1$. For $0\le i<s$, remove all factors of $p$ from $u_i$ to
obtain $A_i$. Since $u_i<p^e$ and at least $\max(0,e-1-i)$ copies of $p$
survive, $A_i<p^{i+1}$. A prime chain in $A_i$ has length at most $s-i$
by `RisingArc.chain_bound`. Write Y if $3\mid u_i$ and N otherwise.
Both endpoints have state N. At any change of state, `RisingArc.switch`
excludes factors congruent to 1 modulo 3 at the departure state.

Assume $10^8<p\le10^E$ for the exponent $E$ in the table. The smaller
range is already excluded by Lean. For each state pattern, the programs
bound $\varphi(A_i)/A_i$ from below by $a_i$. They compare

$$
\prod_{i=0}^{s-1}\left(1+\frac{(1-1/P_0)a_i}{2}\right)
>\frac{4P_0}{3P_0-1},\qquad P_0=10^8.
$$

This contradicts the exact product $4p/(3p-1)$ because stripping powers
of $p$ costs at most the factor $1-1/p$ and the right side decreases
with $p$. No inference about unbounded $p$ follows.

For a fixed list of allowed primes, the first primes minimize the totient
ratio at fixed support size. The first prefix whose product reaches
$10^{(i+1)E}$ is too long. Rounding products and ratios down gives a
conservative bound. To impose the chain restriction the verifier enumerates
supports through 37. It rules out a larger prime $t$ if a chain of maximum
allowed length already ends at a divisor of $t-1$.

The period-five program rechecks the reported exponent directly in Python.
It gives primes above 37 the full size allowance. Its preliminary estimate
uses every allowed prime through 50,000 and then a separate unrestricted
tail above 50,000. It only skips a more precise calculation if this lower
estimate already meets the current bound. The original C++ report gave
1.334041 for the weakest pattern NNN. The Python calculation uses its own
conservative estimates and gives 1.335539 for NNN. Both values are rounded.
For comparison, the smallest products in the large-prime ranges at periods
three and four are approximately 1.333477 and 1.333883.

## Other finite tests

* [Calibration](calibration/proof.md) covers 577 prime powers through 20,000
  and small tests of chain decay, divisor mass and slow starts. The Python
  and JavaScript reverse tests must agree on all 3,627 sorted rows and their
  SHA-256 digest. Neither implementation asserts that the proposed partners
  are prime.
* Check D verifies, for odd $q$ coprime to 3, that
  $(1+\varphi(q)/(2q))^{r-1}\le4/3$ forces $q>10^E$ with
  $(r,E)=(3,85),(4,1809),(5,34633)$. These are single-step thresholds,
  distinct from the prime bounds above. It also checks local implications
  on odd inputs from 3 through 2,001.
