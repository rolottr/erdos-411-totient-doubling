# Erdős #411 status check · 30 December 2026

The sources checked below showed no settlement of the full **orbit-entry**
version of Cambie's conjecture. This is a dated literature check. It cannot
establish priority or exclude an unindexed proof.

| Source | Finding |
| --- | --- |
| [Erdős Ledger API](https://erdosledger.com/api/problems/411) | The 26 December snapshot lists the problem as open. Steinerberger's shift-two reduction and Hercher's restrictions on further solutions are partial. |
| [Erdős Problems AI](https://erdosproblems.ai/problems/411) | Open. The exceptional shift-two case remains. |
| [Erdős Problem a Day](https://erdosproblemaday.com/report/411) | Transient families explain why one must allow entry after the starting index. Its [finite search review](https://erdosproblemaday.com/submission/fq88jj) through $2^{28}$ leaves the general question open. |
| [Math Mining](https://mathmining.xyz/) | Open. The four indexed submissions for this problem are partial. |
| [Palomar Registry](https://data.palomar-registry.org/api/v1/results?q=erdos_411) | Revision 4680. Searches for `erdos_411`, `411` and `totient` revealed no relevant full solution. |
| [GitHub repository search](https://github.com/search?q=erdos-411&type=repositories) | Seven results. These include the previous release, [Balsa's bounds](https://github.com/davidbp87-droid/erdos-411-r34-bottleneck) and [Wilder's retraction](https://github.com/jaredwilder/erdos411-retraction-record). No full proof found. |
| [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/411.lean) and [open pull requests](https://github.com/google-deepmind/formal-conjectures/pulls?q=is%3Apr+is%3Aopen+411) | Both research statements are marked open. Searches on the problem number, file and declaration names found no solution PR. |
| [Formal Conjectures AI Review](https://github.com/BoltonBailey/formal-conjectures-ai-review/blob/f8283af4375fe25618d75b115a5e95e4513fb7dc/audits/FormalConjectures/ErdosProblems/411/Erdos411-erdos_411-variants-cambie.json) | The statement review confirms the orbit-entry reading. It supplies no proof. |

## Comparing the statements

The live upstream file had Git blob `797badbbb3679e9bd625218e38435d425154ce64`,
matching the [pinned source](https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/ErdosProblems/411.lean).
The theorem type after `theorem erdos_411.variants.cambie :` up to its proof
matches the body of [`def Cambie`](Erdos411/Reduction.lean) up to
`lemma cambie_iff` after splitting on whitespace (65 tokens).
The [local function](Erdos411/Basic.lean) uses `Nat.totient` explicitly.
The [witnesses](Erdos411/Witnesses.lean) check the local definitions and
examples. The comparison with upstream is textual.

## Selected earlier results

* [Steinerberger](https://arxiv.org/abs/2504.08023) analyzed the period-two problem.
* [Hercher](https://arxiv.org/abs/2504.19915) obtained the seven-factor lower bound for additional solutions of the auxiliary equation, including a computational search.
* [Wilder's corpus](https://github.com/jaredwilder/erdos-graham-203-411-corpus) describes a seven-factor exclusion tree with 272,676 terminal cases. The scope of the present kernel replay is narrower at seven factors.
* [Balsa](https://erdosproblemaday.com/submission/fw2slx) gives earlier computational bounds of $10^{300}$ and $10^{5000}$ for periods three and four.
