# Independent single-negative Arccos endpoint

Source candidate, not native verification. The existing conditional harness
and its already published E07 request remain immutable.

Native target: `+ArccosIndependent:leanArts`, package `IrrationalityHarness`.
Uses the exact existing Lean 4.33.0 / Mathlib lock, unchanged.

## Dependency chain

- ArccosHarness: original exact seed arithmetic and conditional receiving gate.
- ArccosBounds: positivity and denominator-independent bound.
- ArccosPolynomial: normalized integer-coefficient polynomial endpoint jets,
  reflection, finite oscillator inverse and exact integral boundary formula.
- ArccosIndependent: unconditional-in-type receiving declarations:
  `UniformSeededArccos.ARCCOS_SINGLE_NEGATIVE_UNCONDITIONAL`,
  `UniformSeededArccos.ARCCOS_SEED12_UNCONDITIONAL`,
  `UniformSeededArccos.accept_sound`.

Neither ArccosReference nor a preexisting theorem asserting the irrationality
of pi is used by these modules. All three analytical gates have candidate Lean
proof terms. The source has not yet been elaborated; tactics and elaboration
may require repairs on the assigned native E worker.

## Arithmetic argument

For the actual target alpha=arccos(0), hypothetically alpha=a/b with b>0,
let n=2kb^2, m=kb^2. The normalized polynomial is
P(t)=t^n(a-bt)^n/n!. Its raw coefficient below degree n is zero; for j>=n
the derivative at zero is j!/n! times an integer. Reflection P(alpha-t)=P(t)
gives the endpoint derivative at alpha=(-1)^j times that integer.
The finite inverse F=sum_{i=0}^n (-1)^i P^(2i) obeys F''+F=P.
For w=u cos+v sin, J=[F'w-Fw']_0^alpha is therefore integral.
On the interval [0,alpha], P>=0 and w>=0, with strict positivity in
the interior. Moreover t(a-bt)<=b and alpha<=2.
The exact natural number inequality

    b^(2kb^2) k^k <= (2kb^2)!

follows from m>=k, b^(2m)k^m=m^m and m^m<=(2m)!.
It gives J*k^k<=2(u+v). Hence J>=1 implies the frozen witness
W=2(u+v)-k^k is nonnegative. One negative witness is a contradiction.

This is not a numerical denominator search or a statistical assertion.
No final irrationality theorem is imported as the proof.

## Evidence boundary

New native target requires explicit worker assignment. Source publication is
not an E-worker work pass, axiom audit, final certification, database admission
or theorem-binary publication. No provider pin, research project goal, existing
CI request or dependency revision is changed.
