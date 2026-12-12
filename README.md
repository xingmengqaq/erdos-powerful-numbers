# Three powerful numbers cannot cluster at subpower distances

**Erdős's 1976 power-gap conjecture · Lean 4**

For some absolute $c>0$, every three positive powerful integers $x<y<z$ satisfy

$$
z-x>x^c.
$$

A positive integer is powerful if the square of every prime dividing it also divides it. In particular, if $u_k$ is the $k$th powerful number, then $u_{k+2}-u_k>u_k^c$ for every $k$.

This is the spacing conjecture on [page 31 of Erdős's 1976 paper](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7), listed as [`Erdos364.erdos_364.variants.strong` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems/364.lean#L35-L49).

**Scope.** This implies that only finitely many triples can have any given bounded diameter. [Problem 364](https://www.erdosproblems.com/364) also asks whether even one triple of consecutive positive powerful integers exists. That existence question remains open here. The proof gives no practical numerical exponent. This repository does not assert publication priority or peer review.

[Read the proof](PROOF.md) · [Lean theorem](Erdos364.lean) · [Verification record](VERIFICATION.md) · [中文方法与选题](方法与选题.md) · [Other results](OTHER_RESULTS.md)

## 中文摘要

若正整数的每个素因子都至少出现两次，就称它为强力数。这里证明存在一个与三个数都无关的常数 $c>0$，使任意三个正强力数 $x<y<z$ 满足 $z-x>x^c$。这回答了埃尔德什在 1976 年提出、题库列在第 364 题下的间距猜想。它允许有限个小例外仍有间距 2，因此“是否存在三个连续的正强力数”还没有解决。

证明的关键是对 $-(y-x)/x$ 和 $-(z-x)/x$ 一起计数。它们共用分母，分母中的每个素因子只需计算一次。OpenAI 的联合根基估计留下一个例外多项式。把它限制到过原点的直线上，再对有限条特殊直线应用有效 abc 界，就能覆盖每个三元组。

## Proof guide

The formal proof uses [OpenAI's joint radical bound](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) and [effective log-radical bound](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/ABC/Effective/Main.lean). The shorter argument in [the first section of the proof](PROOF.md#a-short-proof-using-moving-binary-forms) uses the moving binary forms theorem from the paper. The Lean route handles the exceptional polynomial directly.

| File | What it establishes |
| --- | --- |
| [TripleBase.lean](TripleBase.lean) | A common logarithmic bound, cancellation of the gcd, and the quadratic remainder estimate |
| [JointCost.lean](JointCost.lean) | An upper bound for the joint radical of two rational points via the product formula |
| [FixedSlope.lean](FixedSlope.lean) | A uniform bound for each fixed ratio of the two offsets |
| [Slopes.lean](Slopes.lean) | Finiteness of the slopes on which the exceptional polynomial vanishes identically |
| [LineHeight.lean](LineHeight.lean) | Height bounds for the remaining roots |
| [TripleBound.lean](TripleBound.lean) | A single positive exponent, plus the equivalence of the two predicates for powerful numbers |
| [Erdos364.lean](Erdos364.lean) | Instantiation with both proved upstream theorems and the result for the indexed sequence |

The original problem statement and [the definition in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjecturesForMathlib/Data/Nat/Full.lean) are linked for comparison. This project is standalone. It does not import the conjecture as an assumption.

## Further results

* [Erdos936.lean](Erdos936.lean) proves explicit cutoffs and a distance limit. If $X_n$ is independently chosen from $2^n,n!$ at each index and $D(X)$ is the distance to the nearest **other** positive powerful integer, then $\log D(X_n)/\log X_n\to1/2$. The four original finiteness assertions of [Erdős 936](https://www.erdosproblems.com/936) already have [a separate proof](https://github.com/steven-khimba/palomar936).
* [TwoTriples.lean](TwoTriples.lean) answers [MathOverflow 508886, question 1](https://mathoverflow.net/questions/508886) with two explicit triples. It uses Mathlib alone. Run `python search_examples.py` to recover both hits from selected ranges.

## Reproduction

Use Lean **4.34.1** with Lake, Git and Python 3.9 or later. The toolchain and Mathlib revision are pinned. From the root of a fresh checkout run the following commands.

```sh
python prepare_upstream.py
lake exe cache get
lake build
lake env python audit.py
```

The preparation script streams a large archive from [openai/math at the pinned commit](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c), stages only the 750 required Lean modules under `upstream/`, and checks their Git blob IDs against [the source list](upstream-files.txt). Rerunning it reuses matching files. If you have a checkout of that revision with LF line endings, use `python prepare_upstream.py --lean-dir /path/to/math/lean` instead. Upstream files retain their [upstream license](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/LICENSE). The full build is substantial. A short local checkout path and limited parallelism are helpful on Windows.

To check only the two numerical witnesses, skip the upstream preparation, run `lake exe cache get`, then `lake build TwoTriples` and `lake env python audit.py TwoTriples`.

[`audit.py`](audit.py) imports the built modules and requests Lean's transitive axiom lists for the two upstream inputs and 13 result declarations. It fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`, including a proof placeholder. Source preparation and axiom checks complement the Lean build. They do not check the historical novelty of a theorem.
