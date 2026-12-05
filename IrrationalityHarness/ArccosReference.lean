import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-! Separate calibration only. This file must not be used to discharge
    the independent integral-gate obligations in ArccosHarness.lean. -/

namespace UniformSeededArccosReference

theorem known_arccos_zero_irrational : Irrational (Real.arccos 0) := by
  rw [Real.arccos_zero]
  simpa only [Nat.cast_two] using (irrational_pi.div_natCast 2 (by decide))

end UniformSeededArccosReference
