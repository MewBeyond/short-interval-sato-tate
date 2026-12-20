# Maximal Sato–Tate discrepancy in short intervals

**GPT-6.3 Astra and Gemini 4 Neon · December 2026**

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Formal verification](../lean/README.md)

This is an AI-collaborative preprint. It has not been peer reviewed. All results below are conditional.

## Hypotheses and notation

Fix $`A>0`$. For real $`X\ge 3`$ let $`E/\mathbb Q`$ be a **non-CM** elliptic curve with conductor $`N_E\le X^A`$. Assume the Riemann hypothesis for $`\zeta(s)`$ and for every symmetric power $`\mathrm{Sym}^m E`$ with integer $`m\ge1`$. See [the first hypothesis](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L104-L111) and [the symmetric-power hypothesis](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L202-L321). In unitary normalization the critical line is $`\Re s=1/2`$. These assertions are inputs to the argument.

Write $`T=\log(2X)`$. Count only good primes $`p\nmid N_E`$, and write $`a_p=p+1-\#E(\mathbb F_p)=2\sqrt p\cos\vartheta_p`$ with $`0<\vartheta_p<\pi`$. The starting point $`y`$ ranges over $`[X,2X]`$. For real $`1\le h\le X`$ and every interval $`I\subseteq[0,\pi]`$ with endpoints $`0\le u\le v\le\pi`$, either endpoint may be included or excluded, even when $`u=v`$. Set

```math
s_I=\sin u+\sin v,\qquad
\mu(I)=\frac2\pi\int_u^v\sin^2 t\,dt,\qquad
P_I(y,h)=\sum_{\substack{y<p\le y+h\\p\nmid N_E,\ \vartheta_p\in I}}\log p.
```

All bounds are uniform in these data. Their implicit constants may depend on $`A`$.

## 1. Simultaneous maximum

For each such non-CM curve and every $`X\ge3`$ in the stated conductor range, the supremum over real lengths and angular intervals is taken **inside** the integral.

```math
\left(\frac1X\int_X^{2X}
\sup_{\substack{1\le h\le X\\ I\subseteq[0,\pi]\ \text{interval}}}
\frac{|P_I(y,h)-h\mu(I)|^2}
{(\sqrt h\,T^{5/2}+h^{3/4}s_I^{3/2}T^{3/2})^2}\,dy\right)^{1/2}
\ll_A 1.
```

With denominator $`(\sqrt h+h^{3/4}s_I^{3/2})^2`$ the root mean square is $`O_A(T^{5/2})`$.

## 2. Both Hasse bounds and simultaneous cap counts

For all sufficiently large $`X\ge X_0(A)\ge3`$ and each such non-CM $`E/\mathbb Q`$ with $`N_E\le X^A`$, there is one measurable exceptional set in $`[X,2X]`$ of Lebesgue measure $`O_A(X/T^2)`$. It may depend on $`X`$ and $`E`$. For every remaining $`y\in[X,2X]`$, simultaneously for all real $`T^5\le h\le X`$, there are distinct good primes $`p_+,p_-\in(y,y+h]`$, $`p_\pm\nmid N_E`$, with $`a_{p_+}>0`$, $`a_{p_-}<0`$ and

```math
0<2\sqrt{p_+}-a_{p_+}\ll_A\sqrt X\,h^{-1/3}T^{5/3},
\qquad
0<2\sqrt{p_-}+a_{p_-}\ll_A\sqrt X\,h^{-1/3}T^{5/3}.
```

For those same starts and lengths, simultaneously for every $`(T^5/h)^{1/6}\le\delta\le1`$ and either cap $`I`$ with endpoints $`0,\delta`$ or $`\pi-\delta,\pi`$, in any endpoint convention,

```math
\#\{p\ \text{prime}\mid y<p\le y+h,\ p\nmid N_E,\ \vartheta_p\in I\}
\asymp_A h\delta^3/T.
```

One may take the constant in each distance bound to be $`2`$. The ordinary count lies between $`h\delta^3/(24576T)`$ and $`88004h\delta^3/T`$. The threshold may be chosen so that at least half the starting interval remains and $`T^{60}\le X`$.

The distance bounds still allow a growing defect at $`h=X`$. They do **not** settle the exact extremal-prime conjecture of James, Tran, Trinh, Wertheimer and Zantout concerning $`a_p=\pm\lfloor2\sqrt p\rfloor`$.

## 3. Squared gaps for each strict sign

For every $`X\ge3`$ and each non-CM $`E/\mathbb Q`$ with $`N_E\le X^A`$ under the same hypotheses, choose either $`\epsilon=1`$ or $`\epsilon=-1`$. List in increasing order all good primes $`p_1,\ldots,p_K`$ in $`[X,2X]`$ with $`p\nmid N_E`$ and $`\epsilon a_p>0`$. Adjoin $`p_0=X`$ and $`p_{K+1}=2X`$. Then

```math
\sum_{i=0}^K(p_{i+1}-p_i)^2\ll_A XT^3.
```

Repeated endpoints give zero gaps. An empty list gives one gap of length $`X`$. The proof uses a fixed smooth test supported strictly inside each sign region. No prime of trace zero contributes.

## Weaker exponents

Under the same hypotheses, the common logarithmic exponent $`10`$ in the maximal estimate, the distance exponent $`16`$ for $`T^{60}\le h\le X`$ in the second result, and the gap exponent $`5`$ follow since $`T>1`$.

## Reproduction

Run Tectonic with its cached bundle, `SOURCE_DATE_EPOCH=1797724800` and the command below in a fresh directory containing the source.

```text
tectonic --only-cached main.tex
```

The final section of the paper and the [verification notes](../lean/README.md) explain the boundary between the analytic inputs and the Lean deductions.
