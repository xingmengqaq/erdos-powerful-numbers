# Two further consequences and a separate computation

## A quantitative refinement around Erdős 936

[Erdős 936](https://www.erdosproblems.com/936) asks for finiteness of powerful terms in the four sequences $2^n\pm1$ and $n!\pm1$. There is already a [Lean proof of these four statements by Steven Kearney](https://github.com/steven-khimba/palomar936). See also the earlier abc-based literature on [Mersenne numbers](https://arxiv.org/abs/1611.01192) and [factorial neighbours](https://arxiv.org/abs/2005.07321). We include our derivation to explain the explicit bounds and the stronger distance statement. We do not claim priority.

Let $R$ be the product of the distinct prime factors. For $0<\eta<1/2$ define

$$
W=2^{\lceil64000/\eta\rceil},\qquad
L=2^{W^{50}},\qquad H_\eta=2^{L^3}.
$$

[OpenAI's effective result](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/ABC/Effective/Statement.lean) gives $(1-\eta)\log c<\log R(abc)$ when $a,b$ are coprime positive integers, $a+b=c$ and $\log c\ge H_\eta$. The threshold is on the logarithm. Its size rules out direct enumeration as a practical way to list the exceptions.

### Uniform exclusion at distance one

Let $X$ be either $2^n$ or $n!$. For $n\ge\max(131072,2H_{1/4})$ we have $R(X)^4\le X$ and $\log X\ge H_{1/4}$. For factorials use

$$
R(n!)=\prod_{p\le n}p\le4^n,\qquad
n!\ge 65536^{n-65536}\ge256^n.
$$

The power of two case is immediate, and $\log 2>1/2$ handles the logarithmic threshold. If $Y=X\pm1$ were powerful, $R(Y)^2\le Y$ would give $R(XY)^4\le\max(X,Y)^3$. This contradicts the strict effective bound applied to the smaller number plus 1. The four cases share the same threshold. See [`Erdos936Reduction.lean`](Erdos936Reduction.lean).

### Nearest other powerful number

For $X\ge4$ write $D(X)$ for the least **positive** distance from $X$ to a positive powerful integer. For each integer $k\ge5$, if

$$
n\ge\max(k,2\cdot16^k,4H_{1/k}),
$$

then

$$
X^{k-4}<D(X)^{2k},\qquad D(X)^2\le 4X.
$$

Here is the lower bound. More generally let $Y$ be positive and powerful, $d=|X-Y|>0$, and $\log X\ge2H_\eta$. We claim

$$
(1/2-\eta)\log X<\log R(X)+\log d.
$$

If it fails, $d\le\sqrt X$. With $M=\max(X,Y)$ we then have $\log M-\log d\ge H_\eta$. Dividing the sum $\min(X,Y)+d=M$ by the gcd as in [the proof for three powerful integers](PROOF.md) gives the strict inequality

$$
(1-\eta)\log M<\log R(X)+\log R(Y)+\log d.
$$

Since $2\log R(Y)\le\log M$ and $M\ge X$, this contradicts failure of the claim. Now use $\eta=1/k$. The stated cutoff ensures $X\ge2^n$ and $R(X)^k\le X$, using $n!\ge(16^k)^{n-16^k}\ge(4^k)^n$ for factorials. This gives $D(X)>X^{1/2-2/k}$.

For the upper bound take the largest square strictly less than $X$. Its distance is at most $2\sqrt X$, even if $X$ is itself square. Hence for any sequence $X_n\in\{2^n,n!\}$, with the choice allowed to vary at every index,

$$
\lim_{n\to\infty}\frac{\log D(X_n)}{\log X_n}=\frac12.
$$

The Lean files are [`GrowingGap.lean`](GrowingGap.lean), [`NearestPowerful.lean`](NearestPowerful.lean), and [`Erdos936.lean`](Erdos936.lean).

## MathOverflow 508886, first question

[Đào Thanh Oai's first question](https://mathoverflow.net/questions/508886) asks for coprime positive integers $a+b=c$ with $c>902576261010649$ and $S=1/h(a)+1/h(b)+1/h(c)<1$. Here $h$ denotes the **minimum exponent** in the prime factorization, with $1/h(1)=0$. The answer is yes. Two identities are

$$
667^7+16611044806^2=11^4\cdot283799^3=334659627361425212759,
$$

$$
5^9\cdot179^7+42876681^3=300541178296^2=90324999851548061463616.
$$

In each row $\gcd(a,b)=1$, which also gives coprimality with $c$. In some order the three minimum exponents are at least 7, 3 and 2. Therefore $S\le1/7+1/3+1/2=41/42$. No claim is made about the second question.

The search used the fact that a number all of whose prime exponents are at least 2 can be written as $d^3u^2$. For the other two terms we varied a coefficient times a cube and a number all of whose prime exponents are at least 7. Modular square tests ruled out most candidate cube roots before exact integer checks. [`search_examples.py`](search_examples.py) replays two small slices containing the reported hits. The two witnesses are independently certified by [`TwoTriples.lean`](TwoTriples.lean), which only imports Mathlib. The computation does not use abc.
