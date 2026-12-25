# Truthful full allocation of binary goods for two agents

**Jaewoo Lee · Research note v0.1.0 · 26 December 2026**

[Read the paper (PDF)](BinaryFairAllocation.pdf) · [Read it on GitHub](Paper.md) · [Common formal specification](CommonSpecification.lean)

Can a deterministic mechanism give out every good, including those nobody wants, and still be strategyproof, EF1 and Pareto optimal? For two agents with binary additive values, **yes, for any finite number of goods**. This answers a question posed in [Halpern et al., Appendix B](https://www.cs.toronto.edu/~nisarg/papers/binaryMNW.pdf#page=19).

Maintain a two-person queue in a fixed order of goods. Give each good to the current head if requested by that head, otherwise to the other agent. Move the recipient to the back. This completes the two-agent binary case of [Wang and Wei’s Marginal-Greedy](https://arxiv.org/pdf/2505.24321#page=9). On an unclaimed good the current second agent receives it and the queue stays unchanged.

## Results and scope

| Claim | Lean source |
|---|---|
| Full allocation, EF1, PO against partial alternatives and SP for two constructions | [CommonSpecification](CommonSpecification.lean), [queue](BinaryFair2.lean), [counting](BinaryFairDivision.lean) |
| Unique truthful sequential completion preserving every requested recipient, with no horizon information or lookahead | [Completion](Completion.lean) |
| Characterization for stationary two-state rules and least universal test length of four | [OneBit](OneBit.lean), [Sharp](Sharp.lean) |
| Neutrality of both agents’ own utilities is compatible with these requirements exactly through three goods | [Neutral](Neutral.lean), [NeutralExact](NeutralExact.lean) |

Types are arbitrary subsets, including the empty set. SP compares any unilateral report change against a fixed opposing report. The two uniqueness results have different hypotheses. Neither asserts uniqueness among unrestricted offline mechanisms. The [paper](Paper.md) explains the connections with earlier work and the limits of the formalization.

## Reproduce the verification

Use Lean 4.24.0 with its bundled standard library and a POSIX shell. From a clean checkout with Lean available on PATH, run

```sh
lean --version
sh verify.sh
```

With [elan](https://github.com/leanprover/elan) installed, the included toolchain file selects the pinned version. No Mathlib, solver, prebuilt project modules or network connection is needed once the toolchain is installed. The build uses a temporary directory. Success ends with `PASS`.

[Replay.lean](Replay.lean) rechecks safe declarations with the same Lean kernel above the standard library. It skips compiler-generated partial implementation helpers. It rejects unexpected local axioms and checks that transitive dependencies use only `propext`, `Classical.choice` and `Quot.sound`. To check the distributed bytes, use `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.

For a separate finite check of the tables printed in the paper, run `python3 -B check_tables.py` with Python 3.10 or newer. It also checks both rules at lengths zero through six, including all unilateral reports. Only the Lean proofs establish the all-length claims.

## Provenance

Lee selected the problem, directed the investigation and requested verification. Claude and ChatGPT contributed the mathematical constructions, proofs and Lean source. ChatGPT prepared the manuscript and ran the checks. See [Section 6](Paper.md#6-verification-and-attribution) for details. This is an AI-assisted working note without a claim of peer review, independent human verification or historical priority. Reports of errors or earlier results are welcome.
