# Spacing of three powerful integers

A positive integer $u$ is **powerful** if $p^2\mid u$ for each prime $p\mid u$. Write $R(u)=\prod_{p\mid u}p$, so $R(u)^2\le u$ for powerful $u$. All logarithms are natural.

**Theorem.** There exists an absolute $c>0$ such that every three positive powerful integers $x<y<z$ satisfy

$$
z-x>x^c.
$$

Erdős asked for this inequality for three successive terms of the sequence of powerful numbers in [Er76d, p. 31](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7). The result for successive terms implies the result for arbitrary triples by keeping the first term and moving the other two as far left as possible. The converse is immediate. The precise formal target is [`erdos_364.variants.strong`](https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjectures/ErdosProblems/364.lean#L35-L49).

For any fixed $B$, triples of diameter at most $B$ have $x<B^{1/c}$, hence form a finite set. In particular this holds for diameter 2. The theorem leaves open whether that finite set is empty. The word *strong* is part of the database identifier. A tiny positive exponent need not rule out a single small triple.

Both arguments below use results in [OpenAI's December 2026 release](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/383.md). They illustrate two ways to use its uniformity. We make no claim about priority.

## A short proof using moving binary forms

Set $y=x+a$ and $z=x+b$, with $0<a<b$. We may assume $b\le x$. In the other case $\log x\le\log b$ already. Use the theorem titled *Moving binary forms* in [The abc conjecture](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/preprints/The-abc-conjecture-December-11-2026/build/main.tex), with $K=\mathbb Q$, degree 4, $\eta=1/4$ and

$$
F(U,V)=VU(U+aV)(U+bV),\qquad P=(x:1).
$$

The four factors are pairwise nonproportional. The coordinates of $P$ and the coefficients of $F$ are primitive. Thus $F(P)=xyz\ne0$, the truncated count is $\log R(xyz)$, the point height is $\log x$ and the coefficient height is $\log\max(1,a+b,ab)\le2\log b$. Here $b\ge2$. The constant is uniform in $a,b$. We obtain

$$
\frac74\log x\ \le\ \log R(xyz)+O(1+\log b)
\ \le\ \frac32\log x+\log 2+O(1+\log b).
$$

The second inequality uses $y,z\le2x$. Subtraction yields $\log x\le C(1+\log b)$ with an absolute $C\ge0$. Since $\log b\ge\log 2>1/2$, taking $c=1/(3C+1)$ gives $c\log x<\log b$. This also works for $x=1$.

A bound with an arbitrary implicit dependence on $F$ would not justify this calculation. The controlled cost of letting the two gaps vary is essential.

## The argument formalized in Lean

[`Erdos364.lean`](Erdos364.lean) uses two actual Lean theorems, [`jointRadicalBound`](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) and [`log_radical_bound`](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/ABC/Effective/Main.lean). It does not take the moving-binary-form theorem as an extra hypothesis. Here are the details of how to handle the exceptional set in the first theorem.

### 1. The two rational points

Use the same $x,a,b$ as above. Call a class of triples controlled if $\log x\le C(1+\log b)$ holds throughout it for some fixed $C$. Finite unions of controlled classes are controlled. We can restrict attention to $b\le x$.

Put $s=-a/x$ and $t=-b/x$. Neither coordinate is 0 or 1. For absolute logarithmic height $h$ on $\mathbb Q$,

$$
h(s)\ge\log x-\log a,\qquad h(t)\ge\log x-\log b.
$$

For example, $x=-a/s$. The joint radical estimate at loss $1/8$, with two coordinates and the field $\mathbb Q$, gives a fixed nonzero polynomial $P$ in two variables. Whenever $P(s,t)\ne0$,

$$
\frac78(h(s)+h(t))\ \le\ J(s,t)+O(1).
$$

The joint count $J$ charges a prime once if any of $s,1-s,t,1-t$ fails to be a unit there. In particular the common denominator $x$ contributes only once. With $D=abR(x)R(x+a)R(x+b)$, every charged prime divides $D$. Thus

$$
J(s,t)\le\log D\le 2\log b+\frac32\log x+\log 2.
$$

[`JointCost.lean`](JointCost.lean) proves the first inequality using the product formula for $D$. At a finite place over a prime $p\mid D$ the charge is at most $-\log |D|_p$. At other finite places the charge vanishes. Adding the archimedean correction and taking the mean gives the bound. Combining the estimates yields

$$
\frac14\log x \le \frac{15}4\log b+O(1).
$$

### 2. Intersecting the exceptional curve with lines

Suppose now that $P(s,t)=0$. Put $r=a/b$ and $L_r(T)=P(rT,T)$. Then $L_r(t)=0$.

If $L_r$ is a nonzero polynomial, its coefficients have joint affine logarithmic height at most $K_P(1+h(r))$. [`LineHeight.lean`](LineHeight.lean) proves this by induction on $P$. Addition costs at most the sum of the heights plus $\log 2$. Multiplication by either variable shifts the coefficients and can multiply them by $r$. The root bound gives

$$
\log x-\log b\le h(t)\le\log 2+h_{\rm proj}(L_r)
\le\log 2+K_P(1+h(r)).
$$

Since $h(r)\le\log a+\log b\le2\log b$, this class is controlled.

If $L_r$ vanishes identically, the slope $r$ belongs to a **finite** set. Indeed, choose $t_0\ne0$ for which $P(Rt_0,t_0)$ is a nonzero polynomial in $R$. Such a choice exists since $P$ is nonzero over the infinite field $\mathbb Q$. Each exceptional slope is a root of that one polynomial. [`Slopes.lean`](Slopes.lean) formalizes this argument and the finite union step.

### 3. A fixed exceptional slope

Fix one of these slopes $r=m/n$ with positive integers $m<n$, so $na=mb$. Use

$$
A=(x+a)^n,\qquad B=x^{n-m}(x+b)^m,\qquad d=|A-B|.
$$

If $A=B$ then $x\mid a^n$ by reduction modulo $x$, whence $x\le b^n$. Otherwise $d>0$. The first-order terms in $A$ and $B$ agree. More precisely, for $u\ge0$ and every integer $j\ge0$,

$$
0\le (x+u)^j x^2-x^{j+2}-ju x^{j+1}
\le j^2u^2(x+u)^j.
$$

Writing the middle expression as $E_j$, the recurrence $E_{j+1}=(x+u)E_j+ju^2x^{j+1}$ proves this by induction. Apply the inequality first to $(n,a)$, then to $(m,b)$ and multiply the latter by $x^{n-m}$. Both $Ax^2$ and $Bx^2$ belong to the same interval of length $n^2 b^2(x+b)^n$. Consequently

$$
\log d\le(n-2)\log x+2\log b+2\log n+n\log 2.
$$

For $0<\eta<1/2$ let $H_\eta$ be the height threshold of the upstream effective abc theorem. Put $M=\max(A,B)$. We use

$$
(1-\eta)\log M \le \log R(A)+\log R(B)+\log d+H_\eta.
$$

To see this, divide $\min(A,B)+d=M$ by $g=\gcd(\min(A,B),d)$. When $\log M-\log d\ge H_\eta$, the reduced height meets the threshold because $g\le d$. The radical of the reduced difference is bounded by $d/g$, and the other reduced radicals divide the original ones. Restoring the height costs $(1-\eta)\log g$, which is covered by the saved $\log g$. Below that threshold the displayed inequality follows immediately from $\log M<\log d+H_\eta$.

Now $M\ge x^n$ and $R(A)R(B)\le R(x)R(y)R(z)$. Set $\eta=1/(4n)$. The two sides imply

$$
(n-\tfrac14)\log x\le(n-\tfrac12)\log x+2\log b+O_n(1).
$$

This controls the fixed slope. The constant may depend on $n$ here because only finitely many slopes reached this step. See [`TripleBase.lean`](TripleBase.lean) and [`FixedSlope.lean`](FixedSlope.lean).

### 4. One exponent for all triples

[`TripleBound.lean`](TripleBound.lean) takes the maximum of the constants and uses $c=1/(3|C|+1)$ as above. It also proves the equivalence with the predicate [`Full 2` in Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/80b5e122847483703fb0590189ef3d101a9f1f76/FormalConjecturesForMathlib/Data/Nat/Full.lean). Squares give an infinite sequence. The formal convention includes zero, whose indexed inequality is automatic because $0^c=0$ and the sequence is strictly increasing. The theorem for arbitrary positive triples is independent of that indexing convention.

The proof gives existence of a single exponent. It supplies no practical numerical value for it.
