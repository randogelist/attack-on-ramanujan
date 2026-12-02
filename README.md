# Attack on Ramanujan

## Level-one Maass forms at a fixed prime

Fix a rational prime $p$. For weight-zero Hecke–Maass cusp forms of level one and trivial central character, Ramanujan at $p$ means that the normalized Hecke eigenvalue satisfies $|\lambda_\pi(p)|\le 2$ for every form $\pi$.

The B-Tier derivation gives the following unconditional equivalence.

$$
\bigl(\forall \pi,\ |\lambda_\pi(p)|\le 2\bigr)
\quad\Longleftrightarrow\quad
\bigl(\forall N\ge 1,\ \exists k\ge N,\ T_p(k)<k^2\bigr).
$$

For $m=p^k$, the arithmetic quantity is the finite sum

$$
T_p(k)=\sum_{c\le m^2}\frac{S(1,m^2;c)}{c}
             g\!\left(\frac{4\pi m}{c}\right),
\qquad
g(x)=\frac{2i}{\pi}\int_{\mathbb R}J_{2ir}(x)\,r e^{-r^2}\,dr .
$$

Kuznetsov gives every cusp form a fixed positive weight. A tempered spectrum makes the sum grow at most linearly in $k$. One exceptional form forces exponential growth for every sufficiently large $k$. The finite modulus cutoff costs $O(p^{-k})$.

**The open arithmetic step** is to prove that the inequality holds at arbitrarily large exponents for the same prime. A rigorous upper enclosure below $k^2$ witnesses one exponent. The note also derives the three-power sum of squares and explains how quadratic Dedekind RH controls the contributions from each field paired with itself. The signed correlation between distinct fields remains open.

[Read the B-Tier derivation, finite witness specification, and quadratic-field reduction](B-Tier/GL2_FIXED_PRIME_FINITE_KLOOSTERMAN_CERTIFICATE.txt)
