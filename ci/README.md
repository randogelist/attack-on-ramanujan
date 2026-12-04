# CI contract

This directory records the native E: work-check contract for `attack-on-ramanujan`.

- [`workflow.json`](workflow.json) is the machine-readable scheduler and evidence contract.
- [`environment.json`](environment.json) records the package foundation and runner boundary.
- [`../CI_WORKFLOW.md`](../CI_WORKFLOW.md) is the human-readable operational specification.

## Registered endpoint

```text
repository:  randogelist/attack-on-ramanujan
package:     Endpoint
target:      +RamanujanEndpoint:leanArts
declaration: AttackOnRamanujan.AHVRPNT_QQRH_RAMANUJAN_ENDPOINT
Lean:        4.33.0
Mathlib:     db584cd6d46c92f209a44c0f1c829460d327499d
```

A research-repository push never starts Lean. A new compilation attempt is an immutable five-field request published to `randogelist/test/main`. The Test scheduler assigns one explicit `leaner-e-XX` worker and records request-bound diagnostics.

A successful native build is a work pass for the exact conditional endpoint source. It is not final certification and does not discharge the open AHVRPNT or QQRH providers.
