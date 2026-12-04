# Native E: CI workflow for Attack on Ramanujan

**Operational contract — adapted from the pinned `attack-on-stokes` Test flow.**

## 1. Authority and scope

The private `randogelist/test` repository is the sole scheduler-facing repository for native Lean work on the E: Leaner pool. `randogelist/attack-on-ramanujan` publishes immutable source revisions and package contracts; a source push does not itself schedule compilation.

This contract establishes a **native work check**, not final certification. It does not change the pinned `workflows-paradise` provider revision, promote B-Tier evidence, discharge the AHVRPNT/QQRH bridge hypotheses, or claim Ramanujan.

## 2. First registered package

| Field | Exact value |
|---|---|
| Source repository | `randogelist/attack-on-ramanujan` |
| Package | `Endpoint` |
| Lake target | `+RamanujanEndpoint:leanArts` |
| Declaration | `AttackOnRamanujan.AHVRPNT_QQRH_RAMANUJAN_ENDPOINT` |
| Lean | `leanprover/lean4:v4.33.0` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Dependency lock | `Endpoint/lake-manifest.json` |
| Scheduler | `randogelist/test/main` |
| Scheduler workflow | `.github/workflows/unified-leaner.yml` |
| Native controller | `ci/build_package.py` |
| Execution host | Native Debian WSL2 `Leaner` on `E:\\WSL` |
| GitHub-hosted Lean | forbidden |
| Docker / Netcup fallback | none |
| Artifact uploads | disabled |

The package lock and toolchain are source-controlled. The controller must check the exact source commit, package directory, target, toolchain and dependency revisions before invoking Lake.

## 3. Submission

A new attempt is one immutable file:

```text
randogelist/test/main:requests/<unique-request-id>.json
```

containing exactly:

```json
{
  "repository": "randogelist/attack-on-ramanujan",
  "commit": "<40-character source commit>",
  "package": "Endpoint",
  "target": "+RamanujanEndpoint:leanArts",
  "worker": "leaner-e-01"
}
```

The worker is bound explicitly per request. A correction or retry uses a fresh request ID and a fresh exact source/target binding. Never overwrite an earlier request.

## 4. Native execution boundary

The Test workflow checks out the exact source commit on the assigned registered worker and runs the named Lake target in a private writable checkout. The installed Lean release and compatible compiled Mathlib imports must already be present on E:. The controller may reuse only a compatible cache and retains compiled outputs on E:.

No Lean, Lake or kernel audit is run in the assistant workspace, GitHub-hosted runners, Netcup or Docker.

## 5. States

| State | Required evidence |
|---|---|
| `SUBMITTED` | Immutable request publication acknowledged |
| `QUEUED` | Matching scheduler acknowledgement |
| `PREPARING_OR_TRANSITION` | Matching native controller binding |
| `RUNNING` | Matching request-bound compiler process |
| `FINISHED` | Matching terminal receipt with actual exit code and phase |
| `UNKNOWN` | Missing, stale, unavailable or unbound observation |

A status read does not start or restart a build. Missing or stale observation is `UNKNOWN`, never pass.

## 6. Evidence boundary

An exit-zero build of the exact source/package/target establishes only a native **work pass** for the conditional endpoint source. It does not establish:

- construction of the open AHVRPNT packet bridge;
- construction of the open QQRH coherent receiver;
- subexponential control of the actual arithmetic energy;
- theorem-level axiom audit;
- final dual-compiler certification;
- database admission;
- an unconditional Ramanujan theorem.

The endpoint remains conditional until its certificate fields are independently supplied.

## 7. Diagnostics

Native diagnostics are request-bound under `/var/lib/leaner-ci-diagnostics`. One-shot inspection may use the host-installed reader with the exact slot, request ID, workflow run and attempt. GitHub polling is not part of this contract.

## 8. Provenance

This file mirrors the implemented scheduling and evidence separation documented by:

- `attack-on-stokes/CI_WORKFLOW.md`;
- `attack-on-stokes/ci/workflow.json`;
- `randogelist/test/CI_WORKFLOW.md`.

The pinned Stokes submodule remains a theorem/status register. Its workflow is reused operationally, not as proof evidence for Ramanujan.
