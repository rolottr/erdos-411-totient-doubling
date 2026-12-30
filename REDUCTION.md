# Why two arithmetic searches suffice

[`effective_reduction`](Erdos411/Effective.lean) reduces the orbit-entry
conjecture to two exclusions, one indexed by the number of prime factors
and one by a prime. The [README](README.md) gives both search domains.
This note explains the forward bounds and how a hit in either domain
would produce a counterexample.

## From doubling to an odd-part cycle

Write a sufficiently late iterate as $2^a u$ with $u$ odd and $a\ge1$.
One application of $g$ gives $2^{a-1}(2u+\varphi(u))$.
Over a doubling period the odd part returns to its starting value and the
net gain in the exponent of 2 is one. Outside the cycle $\{1,3\}$, the
[odd-part analysis](Erdos411/OddPart.lean) gives exactly one drop per
period. At the drop $u=p^e$ for a prime $p\equiv7\pmod 8$, and
$2u+\varphi(u)$ has 2-adic valuation two. At every other step it has
valuation one.

Put $s=r-1$ and start just after the drop. The odd states form a
[`RisingArc`](Erdos411/Drift.lean) with

$$
u_0=p^{e-1}(3p-1)/4,\qquad
u_{i+1}=u_i+\varphi(u_i)/2,\qquad u_s=p^e.
$$

Each of the $s$ rising steps has $4\mid\varphi(u_i)$. Telescoping
differences and ratios gives

$$
2\sum_{i<s}\varphi(u_i)=p^{e-1}(p+1),\qquad
\prod_{i<s}\left(1+\frac{\varphi(u_i)}{2u_i}\right)=\frac{4p}{3p-1}.
$$

Each step loses at most one copy of $p$. If $e>s$, every rising argument
would be divisible by $p$. Then $p-1$ would divide every totient, whereas
the right side of the sum identity is 2 modulo $p-1$. Thus $e\le s$.

Conversely, [`RisingArc.doubles`](Erdos411/Reduction.lean) shows that the
seed $2u_0$ doubles after $s+1$ steps at every index. For $s\ge2$ the
period alone contradicts the conjectured classification.

## Period two

Now $s=e=1$ and $m=(3p-1)/4$ satisfies $3\varphi(m)=2(m+1)$.
A common odd prime of $m$ and $\varphi(m)$ would divide 2. Hence $m$
is squarefree and no distinct primes $q,t\mid m$ satisfy $q\mid t-1$.
Also $3\nmid m$. Write $k=\omega(m)$ and add to $k$ the number of prime
factors congruent to 1 modulo 4 to get $w$. The [dyadic bounds](Erdos411/Cascade.lean)
give $2^w\mid\varphi(m)$, $2^{w-1}\mid m+1$ and $2^{w+1}\mid p+1$.

For a prefix of the sorted primes let $D$ be its product, $A=3\varphi(D)$
and $B=2D$. If $j$ primes remain, the least one $x$ satisfies

$$
A>B,\qquad A<(A-B)x\le jA+2.
$$

The upper bound follows from $1-\prod_q(1-1/q)\le j/x$ over the remaining
primes. With $C=3k+2$ this gives $x\le CD$, so $C(Dx)\le(CD)^2$.
Starting from $D=1$ and iterating yields [`effective_size`](Erdos411/Finite.lean),
$Cm\le C^{2^k}$.

[Coverage](Erdos411/Coverage.lean) and the kernel computations in
[Cutoff](Erdos411/Cutoff.lean) and [Seven](Erdos411/Seven.lean)
exclude five and six factors, and seven factors unless $35\mid m$.
Only 5 and 35 among the four smaller solutions have prime partners.
For any remaining obstruction with $3p=4m+1$ and $p$ prime,
[`Obstruction.counterexample`](Erdos411/Reduction.lean) proves that $2m$
doubles at period two without entering the specified families. No uniform
upper bound on $k$ follows.

## Higher periods

At state $u_i$ a chain of prime divisors with each dividing the next
minus one and head different from $p$ has total multiplicity at most
$s-i$. When an odd prime $q$ enters or leaves the support, $q$ cannot
divide $\varphi(u_i)$. This excludes $q^2\mid u_i$ and factors
congruent to 1 modulo $q$. See [Chains](Erdos411/Chains.lean).

For $s\ge2$, [FirstRatio](Erdos411/FirstRatio.lean) proves
$3\varphi(u_0)<2u_0$ using $3\varphi(u_1)>2p^{e-1}$ in the sum identity.
This local test does not force the divisor 11. For example, $p=607$ and
$m=455=5\cdot7\cdot13$ give $3\varphi(m)=864<910=2m$ and $3\nmid m$.
This example makes no claim about returning to $p$.

To [bound the period](Erdos411/Period.lean), weight the squarefree divisors
$d$ of $2u$ by $1/d$ for odd $u$. Their total weight is at least
$u/\varphi(u)$. The [weighted mean](Erdos411/Mean.lean) of $\log d$ is
$\sum_{q\mid 2u}\log(q)/(q+1)$ over primes $q$. Counting prime powers in
$Y!$ bounds this by $\log Y+\log(2u)/Y$ for positive integers $Y$.
At least half the weight has $\log d$ at most twice this bound. A harmonic
sum gives $u\le(6+4\log Y)\varphi(u)$ when $Y\ge\log(2u)$.

Take $Y=(s+1)\lceil\log p\rceil$. The sum identity yields
$5s\le4(6+4\log Y)$. Using $\log x\le x-1$ at $x=(s+1)/16$ gives
$s+1\le15+4\log(1+\log p)$. All logarithms are natural. Together with
$e\le s$, this leaves finitely many deterministic paths for each $p$.

### Why slow rises do not settle the question

[`Slow.undershoot`](Erdos411/Slow.lean) supplies arbitrarily large primes
for any prescribed $s,e\ge1$ and natural $L$. Each of the $s$ rises
satisfies the oddness and divisibility rules with $L\varphi(u_i)\le u_i$,
yet $8u_s<7p^e$. The construction chooses
$d=5\prod_{0\le i<n}(6i+1)$ with $(4s+L)\varphi(d)\le d$ using a
harmonic sum. Put $b=d^{2s+1}$ and apply Dirichlet's theorem in the
progression $p\equiv(4b+1)/3\pmod{8b}$. Each step loses at most one
power of $d$. These paths rule out a universal overshoot test based on
the local rules alone. The conjecture requires excluding exact returns.
