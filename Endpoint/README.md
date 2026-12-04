# AHVRPNT–QQRH Ramanujan endpoint

This package freezes the first Lean-facing target for the top-down proof.

## Root theorem

```lean
AttackOnRamanujan.AHVRPNT_QQRH_RAMANUJAN_ENDPOINT
```

Its conclusion is

```lean
AttackOnRamanujan.FixedPrimeRamanujan θ
```

which is definitionally `θ = 0`.

The theorem assumes only `1 < p`, `0 ≤ θ`, and an independently constructed

```lean
AttackOnRamanujan.AHVRPNTQQRHRamanujanCertificate p θ
```

The certificate has three energy sequences and four proof fields:

1. `detector`: the cumulative Kuznetsov energy has every lower exponential rate below `4 θ log p`;
2. `arithmetic`: the actual AHVRPNT packet dominates the target Kuznetsov energy;
3. `receiver`: one QQRH coherent energy dominates the arithmetic packet;
4. `control`: that normalized QQRH energy is subexponential.

The Ramanujan root is not a field of the certificate and may not be used to construct it.

## Attack order

```text
E1  HasKuznetsovLowerRate                         B-Tier supplied
E2  AHVRPNTActualPacket                           open bridge
E3  QQRHCoherentReceiver                          open bridge
E4  EventuallySubexponential                      open control ledger
E5  AHVRPNT_QQRH_RAMANUJAN_ENDPOINT               source constructed
```

The first implementation target is therefore to construct the certificate for the actual fixed-prime Kuznetsov packet, using the pinned `attack-on-stokes` theorem register without promoting any upstream evidence status.

## Pinned foundation

```text
Lean:    4.33.0
Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
```

Planned native build target:

```text
+RamanujanEndpoint:leanArts
```

From this directory, the ordinary Lake command is:

```sh
lake build RamanujanEndpoint
```

## Evidence state

```text
[!=!] Endpoint theorem source constructed
[!=!] Root assumption excluded from certificate
[    ] Native E: work pass
[    ] Theorem-level axiom audit
[    ] Final certification
[    ] Independent construction of E2, E3 and E4
```

No local Lean, Lake or kernel execution was used to prepare this source.
