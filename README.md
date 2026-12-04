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

**The open arithmetic step** is to prove that the inequality holds at arbitrarily large exponents for the same prime. A rigorous upper enclosure below $k^2$ witnesses one exponent. The note also derives the three-power sum of squares and explains how quadratic Dedekind RH controls the contributions from each field paired with itself. The signed correlation between distinct fields remains open on that route.

[Read the B-Tier derivation, finite witness specification, and quadratic-field reduction](B-Tier/GL2_FIXED_PRIME_FINITE_KLOOSTERMAN_CERTIFICATE.txt)

## AHVRPNT + QQRH arithmetic–regularity transfer

The new B-Tier architecture separates the remaining work into two complementary systems:

- **AHVRPNT** supplies the actual prime-power, completed-$L$, character and zero/Hilbert arithmetic realization.
- **QQRH** supplies a positive coherent Gram energy, an arbitrary-$\varepsilon$ terminal regularity estimate and the cofinal closure mechanism.

For

$$
\mathcal E_p(K)=1+\sum_{k\le K}|T_p(k)|^2,
$$

the fixed-prime exponent satisfies

$$
\lim_{K\to\infty}\frac{\log \mathcal E_p(K)}{K}
=4\Theta(p)\log p.
$$

The conditional transfer theorem states that an exact AHVRPNT realization of the Kuznetsov packet, together with a coherent QQRH energy embedding of subexponential distortion, gives

$$
\Theta(p)\le \frac{\kappa\sigma}{4\log p},
$$

where $\sigma$ is the residual normalized QQRH energy rate and $\log Z_K\le \kappa K+o(K)$. Arbitrary-$\varepsilon$ QQRH closure forces $\sigma=0$, hence $\Theta(p)=0$ and Ramanujan at $p$.

This is a **conditional B-Tier closure**, not an unconditional proof. The two open bridges are the exact global arithmetic/profile match and the normalized QQRH source-energy domination with all capacity and control conditions preserved.

[Read the AHVRPNT–QQRH Ramanujan exponent transfer theorem and obligation ledger](B-Tier/AHVRPNT_QQRH_RAMANUJAN_EXPONENT_TRANSFER.txt)

## Top-down proof mode

The active construction now starts from the root $\Theta(p)=0$ as a **calibration hypothesis**. It derives the exact subexponential Kuznetsov energy that a successful AHVRPNT–QQRH realization must reproduce, then removes the root assumption and proves an independent receiving theorem under three open bridge contracts:

1. `CLASSICAL_KLOOSTERMAN_CUBIC_GLOBAL_PROFILE_MATCH`;
2. `CUBIC_THETA_GRAM_TO_POSITIVEAT_NORMALIZED_ENERGY`;
3. `AHVRPNT_ACTUAL_KUZNETSOV_PACKET_REALIZATION`.

The root assumption is forbidden in those bridge contracts. Once they are discharged independently, the receiving theorem gives the Ramanujan exponent zero.

[Read the top-down B-Tier subspine](B-Tier/TOP_DOWN_AHVRPNT_QQRH_RAMANUJAN_SUBSPINE.txt) · [Machine-readable node and work-batch register](B-Tier/TOP_DOWN_AHVRPNT_QQRH_RAMANUJAN_SUBSPINE.json)

## Lean-facing endpoint

The first formal target is now frozen as

```lean
AttackOnRamanujan.AHVRPNT_QQRH_RAMANUJAN_ENDPOINT
```

The theorem concludes `FixedPrimeRamanujan θ`, definitionally $\theta=0$, from one independently constructed `AHVRPNTQQRHRamanujanCertificate p θ`. The certificate contains the Kuznetsov lower-rate detector, the actual AHVRPNT packet domination, the coherent QQRH receiver, and subexponential normalized control. The root conclusion is not a field of the certificate.

[Read the endpoint package and attack ledger](Endpoint/README.md) · [Lean source](Endpoint/RamanujanEndpoint.lean) · [Machine-readable endpoint](Endpoint/endpoint.json)

The source is pinned to Lean 4.33.0 and Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`. Construction of the source is not a compiler pass; native E: verification remains outstanding.

## Unramified $\mathrm{GL}_n$ and the Bernstein criterion

Fix a unitary cuspidal representation $\pi$ and an unramified finite place $v$. Let $\rho$ be the largest modulus of its normalized Satake parameters. The degree-$N$ Bernstein row of the local Rankin–Selberg moments has total variation $V_N$ with exact growth

$$
\lim_{N\to\infty} V_N^{1/N}=\frac{\rho^2+\rho^{-2}}{2}.
$$

Thus local Ramanujan is equivalent to $H_{X,Y}$ for any fixed nonnegative integer $X$ and finite $Y\ge 0$. This condition bounds $(N+1)(V_{N+1}-V_N)$ by $YV_N$ at every degree $N\ge X$. The even-degree alternating sum $B_{2m}$ is a sum of squares of genuine Hecke power sums. The open arithmetic step is a subexponential upper bound along one sequence for the chosen representation and place.

[Read the B-Tier proof, the one-eigenvalue $\mathrm{GL}_2$ formula, and the spectral weight condition](B-Tier/GLN_LOCAL_H_XY_BERNSTEIN_CRITERION.txt)

## Pinned upstream theorem register

[`attack-on-stokes`](attack-on-stokes) is included as a pinned Git submodule for the existing AHVRPNT, QQRH, HVR, positive-Gram, representation and regularity declarations used by the transfer program. The Ramanujan repository owns the new cross-project adapters and exponent endpoint. Submodule presence does not promote a candidate, conditional theorem or work pass into final certification.

Initialize it after cloning with:

```sh
git submodule update --init --recursive
```

The repository records an exact gitlink commit. The `branch = main` entry in `.gitmodules` is an update hint only; the submodule does not move until the parent repository explicitly updates its gitlink.

## Native E: Test workflow

The project now mirrors the implemented `attack-on-stokes` separation between immutable research source and the private Test scheduler. The exact operational contract is in [CI_WORKFLOW.md](CI_WORKFLOW.md), with machine-readable records in [`ci/workflow.json`](ci/workflow.json) and [`ci/environment.json`](ci/environment.json).

The `Endpoint` package carries a committed dependency lock. A project push does not compile Lean. Each attempt is a fresh five-field request on `randogelist/test/main`, bound to an exact source commit, package, target and explicit `leaner-e-XX` worker. An exit-zero native build is a work pass for the conditional endpoint source only; axiom audit, final certification and the open AHVRPNT/QQRH providers remain separate.
