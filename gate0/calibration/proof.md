# Finite calibration of the two reductions

For each of the 577 powers p^e ≤ 20000 with p prime and p ≡ 7 mod 8, start immediately after the drop and follow strictly increasing odd steps until reaching or crossing p^e or failing the four-divisibility test. Check p-power survival at each step. The only returns are 7 and 47 in period two.

A rising path u₀,…,uₛ from p^(e−1)(3p−1)/4 to p^e has twice the sum of its rising totients equal to p^(e−1)(p+1). If every rising argument were divisible by p then p−1 would divide each totient. Reducing the sum identity modulo p−1 gives 0 ≡ 2, impossible. Each step loses at most one copy of p since p^(k+1) dividing u implies p^k dividing φ(u), and p is odd. Thus e ≤ s. The remaining product identity telescopes by division by the positive uᵢ.

For odd M satisfying 3φ(M)=2(M+1), the established coprimality with φ(M) forces squarefreeness and excludes any pair of prime factors q,t with q dividing t−1. For a sorted prefix D set A=3φ(D), B=2D. If k primes with minimum x remain, write P for their product and F for the product of their predecessors. Then AF=BP+2, so A>B, (A−B)x>A, and x(P−F) ≤ kP by the union bound. Hence (A−B)x ≤ kA+2 as P≥x. With one factor left it equals (A+2)/(A−B). This bounds the search for each fixed k. The Python check uses trial division, exact products and no randomness for up to 6 factors. It recovers 5, 35, 1295, 1679615. Only the first two have prime partners.

Run `python3 verify.py --self-test` for a planted omission and the restored control. The finite checks calibrate the Lean proof. They give no unlimited classification.

For odd inputs greater than one through the power cutoff above, independently compute the longest weighted prime chain with each initial prime before and after the rising operation. The head retains its entire multiplicity while its successor divides the input. The final prime can lose at most one copy. Repeat on longer chains with large powers of three. When divisibility by three changes, verify that nine does not divide the input and that no prime factor is one modulo three.

At length seven the additional search excludes the branch where 35 divides M from its scope. It tests all remaining possibilities. For the analytic bound, the verifier compares n/φ(n) for selected odd n to the mass A of squarefree divisors of 2n under weights 1/d. It tests A ≤ 2 + 4(log Y + log(2n)/Y) with rational lower sums for the logarithms, on n ≡ 1 modulo 100 up to the stated cutoff and the first 119 nonempty odd primorials. No floating-point arithmetic decides a test.

For k total primes, write C = 3k+2. With D the product of the chosen prefix, the next x satisfies x ≤ CD, since A ≤ 3D and A−B ≥ 1. Thus CD after appending x is at most its previous square. The check tests CM ≤ C^(2^k) on the recovered solutions.

## Reverse probe

Take the first j primes starting at 5, with j from 1 to 120. Keep the last prime, optionally omit one earlier prime, and set M to the product. Require M ≡ 2 modulo 3. This gives 3627 values of M. The largest proposed p=(4M+1)/3 has 280 digits. The probe treats p as hypothetically prime. It does not certify primality.

Let h be the larger of two and the length of the longest prime chain in M. A higher-period arc has at least h rising steps by chain_bound. At step zero the totient ratio is at least (1−1/p)φ(M)/M. At step i≥1, survives implies that removing all copies of p leaves an odd number below p^(i+1), since uᵢ < p^e. A lower bound for its totient ratio comes from taking the longest initial segment of the odd primes with product strictly below that threshold. Indeed no more primes can fit, and each actual prime is at least the corresponding prime of this segment. Multiply this bound by 1−1/p for the possible factor p. For the first h steps the product of one plus half each lower bound exceeds 4p/(3p−1) in every tested case. This is a finite Python probe separate from the kernel results. The reversed control deliberately permits one step, recovering the issue at M=5. A second implementation in reverse.mjs uses an Eratosthenes sieve, reverse chain propagation, and successively extended initial products. The two programs share the mathematics and author. Both replay every case and agree on the sorted rows M, p, height, strict-test result.

## Local restrictions and their limits

The sieve also checks x ≤ φ(x)² for odd x from 3 to the cutoff and 2p^(e−1) < 3φ(u₁) after an admissible first step when the next state is in range. These are the two inequalities used in FirstRatio.lean. At p=607 and M=455 the strict first ratio holds and 11 does not divide M. This is a counterexample to a proposed inference about factors alone.

To calibrate Slow.lean, check Hₙ φ(d) ≤ 6d for d = 5∏_{0≤i<n}(6i+1) at n from 1 to 13. For s in {1,2,4,10} and b=d^(2s+1), the residue (4b+1)/3 is an integer congruent to 7 modulo 8 and coprime to 8b. For d from 5 to 199 congruent to 5 modulo 30 and k from 0 to 3, try x = c d^(k+1) with c in {1,3,5,7,11,21,65}. Verify 4 divides φ(x), d^k divides φ(x)/2 and dφ(x) ≤ xφ(d). These small cases test the algebra. The infinite construction uses Dirichlet’s theorem in Lean.
