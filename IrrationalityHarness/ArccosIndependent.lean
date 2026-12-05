import ArccosPolynomial

/-!
Frozen endpoint, independent Niven-type candidate. All three analytical gates
are instantiated with proof terms, with no additional theorem premises.
No known-theorem calibration module is imported.
-/

namespace UniformSeededArccos

/-- Necessary nonnegativity for every seed under rationality. -/
theorem arccos_rationality_barrier : RationalityBarrier target witness :=
  barrier_of_integer_bound
    (arccos_integer_bound_of_gates arccos_integral_positivity
      arccos_integral_integrality arccos_integral_uniform_bound)

/-- A single negative seed is sufficient. There are no analytic hypotheses. -/
theorem ARCCOS_SINGLE_NEGATIVE_UNCONDITIONAL
    (s : Seed) (hn : witness s < 0) :
    Irrational (Real.arccos 0) :=
  single_negative_sound arccos_rationality_barrier s hn

/-- Explicit reproducible certificate using seed 12 and W=-2. -/
theorem ARCCOS_SEED12_UNCONDITIONAL : Irrational (Real.arccos 0) :=
  ARCCOS_SINGLE_NEGATIVE_UNCONDITIONAL firstNegative first_negative

/-- The exact Boolean checker is sound; rejection is not a rationality claim. -/
theorem accept_sound (s : Seed) (h : accept s = true) :
    Irrational (Real.arccos 0) := by
  apply ARCCOS_SINGLE_NEGATIVE_UNCONDITIONAL s
  simpa only [accept, decide_eq_true_eq] using h

end UniformSeededArccos
