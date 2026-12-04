# Fixed-prime Ramanujan equivalence endpoint

Active declaration:

```lean
AttackOnRamanujan.RAMANUJAN_IFF_KUZNETSOV_ENERGY_SUBEXPONENTIAL
```

The theorem states, under a two-sided cumulative Kuznetsov exponent bridge,

```text
FixedPrimeRamanujan theta
  iff
KuznetsovEnergySubexponential targetEnergy.
```

The arithmetic side is the subexponential cumulative-energy criterion. The
bridge packages the lower and upper exponential rates with base rate
`4 * theta * log p`.

This is the first isolated Lean work-check target. A successful native build
checks only this abstract equivalence theorem. It does not construct the
Kuznetsov bridge for the actual automorphic family, prove AHVRPNT/QQRH
identification, or prove Ramanujan unconditionally.

Build target:

```text
+RamanujanEquivalence:leanArts
```
