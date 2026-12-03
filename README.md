# Sharpness of the dimension condition for sums of invariant circle sets

Jacob Branch · Research preprint · 2 December 2026

[Read the four-page paper](lmp-question-four.pdf) · [LaTeX source](lmp-question-four.tex) · [Read the final Lean statement](proof/LmpQuestion.lean)

## What does the paper answer?

Fix an integer base $p\ge 2$. Think of each input set as a closed set on the circle that maps onto itself when every point is multiplied by $p$ modulo one. Prescribe its Hausdorff dimension $d_i$ in advance, with $0<d_i<1$.

Lindenstrauss, Meiri and Peres showed that if $\sum_i d_i/|\log d_i|$ diverges, **every** such choice of input sets has finite sum dimensions tending to one. They asked whether **every convergent sequence** permits a choice for which the limit stays below one. Their Example 10.3 gives this construction when the series is sufficiently small. Theorem 1 answers the question for every finite value of the series. The same gap below one works for every finite partial sum of the constructed sets. [Original paper, Corollary 1.2](https://arxiv.org/pdf/math/9905213#page=3) · [§10, Question 4 and Example 10.3, printed p. 900](https://arxiv.org/pdf/math/9905213#page=30)

## Where does the new argument enter?

Convergence makes the tail small, but the first few prescribed dimensions can be nearly one. Those first sets get repeating blocks of zeros. For any choice of points, the Chinese remainder theorem aligns those blocks on an arithmetic progression. A sparse sequence can fill one whole progression. The remaining sets therefore restrict their digits separately on **every** candidate progression. The table on page 3 shows exactly how the construction does that. Equations (1) and (2) convert the restriction into a bound for the actual sum, including carries.

## Which claims does Lean check?

| Paper | Checked source |
| --- | --- |
| The compact sets contain zero, are mapped onto themselves, have the prescribed dimensions, and obey a common bound below one for **every** finite initial sum. | `CantorTransfers.LMP.lmp_uniform_sharpness`, line 41 of [LmpQuestion.lean](proof/LmpQuestion.lean) |
| The Hausdorff dimensions of the sums converge to a number strictly less than one on the usual circle. | `CantorTransfers.LMP.lmp_question_four`, line 90 of [LmpQuestion.lean](proof/LmpQuestion.lean) |
| Exact dimensions inside the permitted block alphabets. The written proof gives an elementary choice of active blocks using differences of floors. Lean uses nested block alphabets for the construction it needs. | [LmpExact.lean](proof/LmpExact.lean) |
| A common residue class, sparse digits on each row, and the count for the actual sum. | [LmpHead.lean](proof/LmpHead.lean) · [LmpRows.lean](proof/LmpRows.lean) · [LmpWords.lean](proof/LmpWords.lean) |

The file [MissingInterval.lean](proof/MissingInterval.lean) is shared with the [Hochman 4.10 formalization](https://github.com/oakplank/zero-length-cantor-projections).

## Reproduce the proof

Install Python 3.11 or newer, Git, and [elan](https://github.com/leanprover/elan). Clone or download this repository. From its top-level directory, run

```sh
python check.py
```

On Windows, `py -3 check.py` also works. The first run uses the internet to obtain pinned dependencies. It checks the hashes of the included proof files and compiles the 17 Lean modules in a fresh temporary output directory. It requires both final declarations and checks their axiom reports. The expected final message is `Question 4 verified from source. 70 distinct axiom reports.` The clean rebuild of these 17 sources on 2 December 2026 finished at 23:29 UTC. [Verification transcript](verification.log)

The toolchain is Lean 4.33.1. The mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. The output directory for proof objects is fresh even when the mathlib cache is reused. To reuse an existing Lake project with identical dependency locks, run `python check.py --mathlib-project PATH`. [Dependency lock](proof/lake-manifest.json) · [Proof file hashes](proof/SHA256SUMS)

Two optional exact controls check digit carries and the block counts. Run `python proof/lmp-controls.py` and `python proof/lmp-level-controls.py`. To typeset the paper, run `tectonic lmp-question-four.tex`. The LaTeX file includes its bibliography.

## Authorship

Jacob Branch directed the research. OpenAI Codex developed the argument, Lean formalization, and checks.
