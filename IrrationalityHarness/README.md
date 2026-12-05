# UNIFORM_SEEDED_SINGLE_NEGATIVE_IRRATIONALITY — arccos(0)

State: source candidate only. No native compiler or theorem-level audit result is asserted.
This is a separate research harness; it does not alter the Ramanujan project goal, existing endpoints, submodule or provider adoption state.

## Foundation and first native work target

- Package: IrrationalityHarness
- Target: +ArccosHarness:leanArts
- Lean: leanprover/lean4:v4.33.0
- Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d
- Dependency lock: copied from Endpoint/lake-manifest.json at 5e7e60277b464738b9e0c4ea2385d6a001dff8d6, with only the package name changed.
- Scheduler: private randogelist/test/main, immutable five-field request, explicit user-assigned leaner-e-XX worker.
- No local Lean/Lake/kernel audit, hosted Lean, Netcup, or Docker fallback. Retain compatible cache on E:.

## Files

- ArccosHarness.lean: finite exact seed space, integer witness, generic single-negative implication, concrete integral, explicit analytic proof obligations, conditional assembly and exact seed-count theorem candidate. No admitted theorems or custom axioms; no invocation of irrational_pi.
- ArccosReference.lean: separate known-theorem calibration, using Mathlib's irrational_pi. Not imported by the harness. Never use this reference to discharge independent gates.
- Sample.ps1: one unbiased uniform draw from 0..35 using rejection of bytes 252..255; uses exact arithmetic, does not execute Lean or claim a verified proof.

## Frozen seed map

For s=0,...,35: k=1+floor(s/12), u=1+floor((s mod 12)/4), v=s mod 4.
W=2(u+v)-k^k. Negative seeds: 12 and 24..35; exact success probability 13/36 under independent uniform draws.
Seed 12 yields W=-2; seed 0 yields W=1. Nonnegative is UNDETERMINED.

## Independent on-paper bridge

Let alpha=arccos(0)=pi/2. Under hypothetical alpha=a/b with a=q.num in Z and b=q.den in N, b>0, set n=2kb^2. Define P(t)=t^n(a-bt)^n/n!, w(t)=u cos(t)+v sin(t), J=integral_0^alpha P(t)w(t) dt.

1. Positivity: alpha>0, a=b alpha>0, and on 0<t<alpha all of t, a-bt and cos(t) are positive. Since u>=1 and v>=0 and sin(t)>=0 there, J>0.
2. Integrality: expand P(t) at zero. All derivatives at zero are integers: below n they vanish, and above or at n each is an integer times j!/n!. At alpha use P(alpha-t)=P(t), so derivatives are integral there as well. F=Σ_{i=0}^n (-1)^i P^(2i) satisfies F''+F=P by telescoping and degree 2n. Since w''=-w, J=[F'w-Fw']_0^alpha. Boundary values w(0)=u,w'(0)=v,w(alpha)=v,w'(alpha)=-u are integral. Thus J is a positive integer.
3. Uniform bound: alpha<=2, t(a-bt)=b t(alpha-t)<=b alpha^2/4<=b, and w<=u+v. Therefore J<=2(u+v)b^n/n!. Set m=kb^2, so (2m)!>=m^m and b^(2m)/(2m)!<=1/k^m<=1/k^k. Hence J*k^k<=2(u+v). This is denominator-independent. Non-strict upper bound is sufficient.
4. A negative seed implies J*k^k<k^k, contradicting J>=1. The three analytic steps still need to be implemented as Lean theorems.

## Native work acceptance

First elaborate ArccosHarness.lean via the normal native work-check route in the pinned environment. Check the exact seed-count theorem and generic soundness gate. The optional reference is a separate target +ArccosReference:leanArts and is not required for this request. Then implement the three independent obligations IntegralPositivity, IntegralIntegrality and IntegralUniformBound. No invoking irrational_pi or the reference theorem to discharge these obligations.

A native pass would verify conditional assembly, not independent unconditional irrationality, final certification, database admission or binary publication. No provider pin change is implied.
