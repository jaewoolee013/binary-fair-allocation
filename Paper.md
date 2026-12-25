# Truthful full allocation of binary goods for two agents

**Jaewoo Lee** · Research note · 26 December 2026 · Version 0.1.0

**Abstract.** Can two agents divide every good fairly and efficiently without giving either agent a reason to lie? For binary additive valuations the answer is yes, regardless of the number of goods. The key choice concerns a good that neither agent requests. A rotating priority rule assigns it to the agent who currently ranks second. We prove two characterizations of this rule and show that neutrality of utilities under renaming goods is compatible with full allocation, strategyproofness, EF1 and Pareto optimality exactly when there are at most three goods. The main results have accompanying Lean 4 proofs.

## 1. The question

Halpern, Procaccia, Psomas and Shah [1, Appendix B] report a feasible integer program for six goods and a computational obstacle at seven. They ask about a deterministic rule with all the properties above, including assignment of goods that neither agent values. Their negative result for maximum Nash welfare adds a separate constraint. The rule here need not maximize Nash welfare.

**Model.** Fix an ordered set of m goods, where m is any nonnegative integer. Each agent reports a subset, possibly empty. A true type T values a bundle X at |T ∩ X|. A full allocation is a partition of the goods into two labeled bundles. There are no payments. The rule processes two complete reports. The sequential descriptions below impose restrictions on computation. The incentive condition always holds the opponent’s entire report fixed.

**Strategyproofness (SP)** means that no replacement of one’s report increases one’s true utility. **Pareto optimality (PO)** rules out a disjoint allocation that weakly improves both utilities and strictly improves at least one, even if goods may be discarded in the comparison. **Envy-freeness up to one good (EF1)** allows removing one good from a nonempty rival bundle before comparing. Here it is equivalent to valuing the rival’s bundle at most one unit above one’s own.

### The allocation rule

Start with either agent first in a queue. Give the good to the first agent if that agent requests it, and to the second agent otherwise. Move the recipient to the back. The table names the current head H and the current second agent S.

| H requests | S requests | Recipient | Next head |
|---|---|---|---|
| 1 | 1 | H | S |
| 1 | 0 | H | S |
| 0 | 1 | S | H |
| 0 | 0 | S | H |

This is an AI-assisted research note. Section 6 identifies the contributions and the scope of the machine checks.

## 2. Existence and the unclaimed good

**Theorem 1.** For every m, the queue rule gives a full, deterministic, SP, EF1 and PO allocation. The initial head never envies the other agent.

**Proof.** Every requested good goes to a requester. The sum of utilities equals the size of the union of the reports, an upper bound even for partial allocations. This proves PO. In particular, the two agents cannot jointly misreport to improve both weakly and at least one strictly.

After losing a desired good, an agent has priority until receiving a desired good. Thus two losses of desired goods are separated by at least one gain. For the initial head even the first loss is preceded by a gain. These counts give the two envy bounds.

Fix either agent, that agent’s true type and the other report. On a suffix let d be the truthful utility starting first minus that starting second. It is zero on the empty suffix. Prepending a common good replaces d by 1 − d. Prepending an unclaimed good leaves d unchanged. A sole request replaces it by zero. Thus d always belongs to {0, 1}.

Induct backwards on the length. Whatever the current report, a truthful continuation is optimal by induction in the resulting state. When second, one’s current bit changes neither the recipient nor the next state. When first, hiding a desired good costs one now and recovers at most one later. Claiming an undesired good gains nothing now and gives up priority. This proves SP against arbitrary changes of the full report.

### Why completion matters

On every requested good the queue agrees with the two-agent additive binary case of Marginal-Greedy in Wang and Wei [2]. Their algorithm leaves an unclaimed good unassigned without changing the order. An auxiliary modification in their welfare proof assigns it to fixed agent 1, also leaving the order unchanged. That modification illustrates why a separate incentive argument is needed.

Let A be agent 1 and initially first. A wants both goods, B only the second. Compare truth with A hiding the first good. Each entry lists the recipients in order and A’s true utility.

| Rule | Truth | A hides the first good |
|---|---|---|
| Marginal-Greedy [2] | A, B (1) | Unassigned, A (1) |
| Fixed agent 1 in the proof of [2] | A, B (1) | A, A (2) |
| Queue completion | A, B (1) | B, A (1) |

The fixed-agent modification serves a different purpose in [2]. The example concerns its use as a truthful full rule.

## 3. When the queue is forced

**Theorem 2.** Fix the initial queue order. Consider a deterministic full protocol that preserves the Marginal-Greedy recipient on every requested good at every report. It may remember the entire past, but has no lookahead, no horizon information and the same start and transition functions at all lengths. It is SP at all lengths if and only if its outputs coincide with the queue rule.

**Proof.** After any fixed prefix, let p be the reference queue head. Suppose the next unclaimed good would go to p. Append two goods, both desired by p and only the second by the other agent. Truth gives the first to p and the second to the other agent. Hiding the first gives p both, since the reference order is unchanged after the unclaimed good. All prefix allocations stay fixed. This contradicts SP and forces the recipient on every unclaimed good. The converse follows from Theorem 1. Only outputs are determined.

**Boundary.** If the final position is known, one may instead give the last unclaimed good to a fixed agent. For any deviation, restoring just the last bit to truth cannot lower utility. A desired final good against a zero is won by claiming it, and against a one it cannot be won by hiding it. With the last bit truthful, utility agrees with that under the queue rule. Theorem 1 now gives SP.

### A sharp test for two states

**Theorem 3.** Suppose the recipient and next state depend only on one bit of state and the current pair of reports, with a fixed initial state. Passing SP, EF1 and PO at all lengths through four forces the queue rule up to state names and initial priority. Four is the least universal test length in this class.

**Proof.** Write C for a common good and Z for an unclaimed one. On CC the winners must differ by EF1. Hence the two states have different C winners and the first C changes state. On CCCC failure to switch back would give a 1–3 split. Name each state by its C winner. On CZC the other state must stay fixed under Z. On ZCZC a Z switch from the initial state would give both C goods to the same agent. Thus Z preserves both states.

PO forces sole requesters to win. Both states can be reached with at most one leading C. If changing one agent’s bit keeps the current recipient fixed, it must keep the next C winner fixed. Otherwise that agent could profit in one direction by valuing the next C and changing the current bit. If Z awarded the good to the head, a head-only request would have to preserve the state like Z and switch it like C. Hence Z awards to the second agent. The same comparison forces both sole-request transitions.

For sharpness start with A first. Follow the queue until A first requests a good, then keep B first forever. Checking all eight types for each agent and all eight alternative reports at length three gives SP, EF1 and PO. Leading Z goods cover shorter lengths. On CCCC the split is 1–3. The finite check is included in the Lean proof.

## 4. The neutrality threshold

Simultaneous renaming of goods preserves each agent’s own utility under a **neutral** rule [3, Definition 2.6]. Bundles need not transform equivariantly. Minimal completeness in [3, Definition 2.4] leaves all unvalued goods unassigned. Here all goods must be assigned.

**Theorem 4.** A neutral full deterministic rule satisfying SP, EF1 and PO exists exactly for m ≤ 3. For m ≥ 4 every neutral SP full deterministic rule gives a utility gap of at least two at some identical pair of types of size two, three or four. The latter claim requires no efficiency assumption.

**Proof.** Restrict to four goods by padding the remaining positions with goods desired by neither agent and ignoring those positions in the output. This preserves SP, neutrality and the asserted balance on small identical types. Suppose the gap at all such profiles is at most one.

If agent i gets two desired goods at identical type R, let T consist of two such goods. Against R, an agent i of type T could secure two by reporting R. Thus truth gives two. By neutrality, i gets two at every nested pair of those same sizes when i has the smaller type.

Let D be a pair. At (D,D) each agent gets one good in D. The two outside goods must be split. Otherwise their recipient could secure three by reporting D when truly wanting all four against D. The other agent with type D must secure two against the full type by the preceding implication at the full/full profile. This exceeds four in total.

At identical types of size three, some agent i gets two desired goods. At (D,D), let e be the outside good received by the other agent j. Give i type D and j type D ∪ {e}. The implication forces two for i. Agent j secures two by reporting D and must therefore get at least two truthfully. Only three goods are desired, a contradiction.

### A witness on three goods

Index types by masks 0 through 7 with bit weights 1, 2 and 4. Rows give A’s type, columns B’s type. The entry gives A’s bundle and B takes its complement.

| A / B | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 | 2 |
| 3 | 3 | 6 | 5 | 5 | 3 | 3 | 3 | 3 |
| 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 | 4 |
| 5 | 5 | 6 | 5 | 5 | 3 | 3 | 5 | 5 |
| 6 | 6 | 6 | 5 | 6 | 3 | 6 | 3 | 6 |
| 7 | 7 | 6 | 5 | 5 | 3 | 3 | 3 | 3 |

At each cell the two scores sum to the union size, obey the envy bounds and depend only on the two type sizes and the intersection size. Comparing each row and column deviation at the original true type verifies SP. Lean checks these finite assertions. Padding gives the smaller cases.

## 5. A second construction by counting

For each position i let P(i) count A’s requests from the start through i and Q(i) count B’s from i through the end. Both counts include i. A sole requester wins. For a common good, A wins exactly when P(i) ≤ Q(i). For an unclaimed good, A wins exactly when P(i) > Q(i).

**Proposition 5.** This rule also satisfies full allocation, SP, EF1 and PO. Agent A has no envy. It can give different utilities from the queue rule.

**Direct proof.** Use the forward order for A and the reverse order for B. From either agent’s perspective write P for that agent’s prefix count in this order and Q for the other’s suffix count. Let δ be 0 for A and 1 for B. The agent wins a common good when P + δ ≤ Q and wins an unclaimed good when P + δ > Q.

At the first desired good i lost under truth, the agent has already won P(i) − 1 desired goods and can lose at most Q(i) in total. Since Q(i) < P(i) + δ, the envy bound is δ. With no loss the bound holds immediately. As in Theorem 1, the sum of utilities establishes PO.

Suppose a deviation newly wins some desired good. Let j be the last such good and P′ the reported prefix count. Then j is at or after i. The other agent requests j, so winning requires a claim. Consequently,

**P′(j) + δ ≤ Q(j) ≤ Q(i) < P(i) + δ.**

Through j the deviating agent cannot win any unclaimed good, since the prefix count only increases and the suffix count only decreases. All goods won through j are therefore reported, giving true utility at most P′(j) ≤ P(i) − 1. Truth already secures that many through j. After j there are no new desired gains. This proves SP for both agents.

For example, A wants goods 1 and 2, while B wants all three. With A initially first the queue gives A only good 1. Counting gives A both 1 and 2.

### Relation to cake cutting

This construction also follows by discretizing Bei, Huzhang and Suksompong [4, Mechanism 1]. Put unit cells in reverse order, with B on the left and A on the right. Density is one on desired cells and zero elsewhere. Their earliest balancing cut becomes the rightmost zero of A’s prefix value minus B’s suffix value in the original order.

Boundary values of the difference are integral and slopes are 0, 1 or 2. A split can only bisect a common cell. Round it entirely to A. On a common cell the midpoint difference is P(i) − Q(i). On an unclaimed cell the constant difference is P(i) − Q(i), and equality puts that cell on the original left side, giving it to B. This yields the stated rule. Even under a false report, true utility in cell units is rounded up for A and down for B. Monotonicity thus preserves SP. The direct Lean proof uses no cake-cutting theorem.

## 6. Verification and attribution

The accompanying distribution uses Lean 4.24.0 and its standard library. Run **sh verify.sh** from the source directory. The script compiles eight proof modules into a temporary directory, then replays their safe declarations with the same Lean kernel. It checks the named targets and restricts transitive axioms to the standard principles of propositional extensionality, classical choice and quotient soundness.

| Result | Main Lean declaration |
|---|---|
| Theorem 1 and Proposition 5 | M.both |
| Queue and partial allocation | Completion.comparison |
| Theorem 2 | Completion.Protocol.characterization |
| Theorem 3 | OneBit.Machine.finite_test |
| Sharpness of four | Audit.cutoff |
| Theorem 4 | Neutral.exact_threshold |
| Strengthened impossibility | Neutral.disparity |

**Scope.** M.both uses the entire complement as the second bundle and permits partial allocations as Pareto competitors. It fixes A as initial head for the queue. BinaryFair2.rule_works and the symmetric envy bounds cover both starts. The three-good witness and the three-step counterexample check are proved inside Lean. The comparison to published definitions, the known-horizon observation in Section 3 and the cake-cutting interpretation in Section 5 are informal. The formalization does not establish historical priority or certify peer review.

### Contributions and status

Jaewoo Lee selected the problem, set the general target, directed the AI-assisted investigation and requested cross-checks. Claude proposed the queue construction, its proof and the neutrality threshold. ChatGPT proposed the counting construction, developed the stronger neutrality obstruction and the characterizations, and checked the literature. Both systems generated proofs and Lean code. ChatGPT prepared the manuscript and ran the release checks. This working note makes no claim of independent human verification or first discovery. Corrections and references to earlier results are welcome.

### References

[1] D. Halpern, A. D. Procaccia, A. Psomas and N. Shah. [Fair Division with Binary Valuations: One Rule to Rule Them All](https://arxiv.org/abs/2007.06073). 2020. Extended version, Appendix B, p. 19.

[2] Y. Wang and T. Wei. [Online Fair Allocations with Binary Valuations and Beyond](https://arxiv.org/abs/2505.24321). 2025 preprint, Algorithm 2 and the adjustment on p. 10. [AAAI 2026](https://ojs.aaai.org/index.php/AAAI/article/view/38778), Algorithm 1 and Corollary 1.

[3] F. Brandl, W. Suksompong and N. Teh. [Fair Division with Binary Valuations: Characterizations](https://arxiv.org/abs/2607.10064). 2026. Definitions 2.4 and 2.6.

[4] X. Bei, G. Huzhang and W. Suksompong. [Truthful Fair Division without Free Disposal](https://arxiv.org/abs/1804.06923). 2018, revised 2020. Mechanism 1 and Theorem 1.
