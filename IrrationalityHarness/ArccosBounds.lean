import ArccosHarness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
Independent proof candidate for the two analytic inequalities of the frozen
36-seed harness. This module does not import the known-theorem reference.
The hypothetical rational denominator is unbounded; the final estimate
eliminates it exactly, rather than testing a finite set of denominators.
-/

namespace UniformSeededArccos

open Set intervalIntegral
open scoped Nat

noncomputable section

private theorem target_pos' : 0 < target := by
  rw [target_eq]
  exact Real.pi_div_two_pos

private theorem target_le_two : target ≤ 2 := by
  rw [target_eq]
  linarith [Real.pi_le_four]

theorem seed_k_pos (s : Seed) : 0 < k s := by
  unfold k
  omega

theorem seed_u_pos (s : Seed) : 0 < u s := by
  unfold u
  omega

/-- Arithmetic numerator relation for every hypothetical rational input. -/
theorem numerator_eq (q : ℚ) (hq : (q : ℝ) = target) :
    (q.num : ℝ) = (q.den : ℝ) * target := by
  have hb : (q.den : ℝ) ≠ 0 := by
    have := q.pos
    positivity
  have he : (q.num : ℝ) / (q.den : ℝ) = target := by
    calc
      _ = (q : ℝ) := by exact_mod_cast (Rat.num_div_den q)
      _ = target := hq
  simpa only [mul_comm] using (div_eq_iff hb).mp he

/-- The trigonometric weight and its derivative, with the original seed. -/
def weight (s : Seed) (t : ℝ) : ℝ :=
  (u s : ℝ) * Real.cos t + (v s : ℝ) * Real.sin t

def weightDerivative (s : Seed) (t : ℝ) : ℝ :=
  -(u s : ℝ) * Real.sin t + (v s : ℝ) * Real.cos t

theorem weight_hasDerivAt (s : Seed) (t : ℝ) :
    HasDerivAt (weight s) (weightDerivative s t) t := by
  convert ((Real.hasDerivAt_cos t).const_mul (u s : ℝ)).add
    ((Real.hasDerivAt_sin t).const_mul (v s : ℝ)) using 1 <;>
      simp only [weight, weightDerivative] <;> ring

theorem weightDerivative_hasDerivAt (s : Seed) (t : ℝ) :
    HasDerivAt (weightDerivative s) (-weight s t) t := by
  convert ((Real.hasDerivAt_sin t).const_mul (-(u s : ℝ))).add
    ((Real.hasDerivAt_cos t).const_mul (v s : ℝ)) using 1 <;>
      simp only [weight, weightDerivative] <;> ring

private theorem weight_nonneg (s : Seed) {t : ℝ} (ht : t ∈ Icc 0 target) :
    0 ≤ weight s t := by
  have hhi : t ≤ Real.pi / 2 := by simpa only [target_eq] using ht.2
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [ht.1, Real.pi_pos]) hhi
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [Real.pi_pos])
  unfold weight
  positivity

private theorem weight_le (s : Seed) (t : ℝ) :
    weight s t ≤ (u s : ℝ) + (v s : ℝ) := by
  unfold weight
  calc
    _ ≤ (u s : ℝ) * 1 + (v s : ℝ) * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.sin_le_one _) (by positivity))
    _ = _ := by ring

private theorem kernel_nonneg (s : Seed) (q : ℚ) (hq : (q : ℝ) = target)
    {t : ℝ} (ht : t ∈ Icc 0 target) :
    0 ≤ kernel s q.num q.den t := by
  have hb : 0 ≤ (q.den : ℝ) := by positivity
  have hl : 0 ≤ (q.num : ℝ) - (q.den : ℝ) * t := by
    rw [numerator_eq q hq, ← mul_sub]
    exact mul_nonneg hb (sub_nonneg.mpr ht.2)
  unfold kernel
  exact div_nonneg
    (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg hl _)) (by positivity)

private theorem integrand_cont (s : Seed) (q : ℚ) :
    Continuous (fun t => kernel s q.num q.den t * weight s t) := by
  unfold kernel weight
  fun_prop

/-- Gate 1: strictly positive auxiliary integral, for all seeds. -/
theorem arccos_integral_positivity : IntegralPositivity := by
  intro s q hq
  change 0 < ∫ t in (0 : ℝ)..target, kernel s q.num q.den t * weight s t
  refine intervalIntegral.integral_pos target_pos' (integrand_cont s q).continuousOn
    (fun t ht => ?_) ?_
  · have htc : t ∈ Icc 0 target := ⟨ht.1.le, ht.2⟩
    exact mul_nonneg (kernel_nonneg s q hq htc) (weight_nonneg s htc)
  · let t : ℝ := target / 2
    have ht0 : 0 < t := by dsimp [t]; linarith [target_pos']
    have htt : t < target := by dsimp [t]; linarith [target_pos']
    have hb : 0 < (q.den : ℝ) := by
      have := q.pos
      exact_mod_cast this
    have hl : 0 < (q.num : ℝ) - (q.den : ℝ) * t := by
      rw [numerator_eq q hq, ← mul_sub]
      exact mul_pos hb (sub_pos.mpr htt)
    have hkp : 0 < kernel s q.num q.den t := by
      unfold kernel
      exact div_pos (mul_pos (pow_pos ht0 _) (pow_pos hl _)) (by positivity)
    have hhi : t < Real.pi / 2 := by simpa only [target_eq] using htt
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩
    have hsin : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith [Real.pi_pos])
    have hu : 0 < (u s : ℝ) := by exact_mod_cast seed_u_pos s
    have hwp : 0 < weight s t := by
      unfold weight
      exact add_pos_of_pos_of_nonneg (mul_pos hu hcos)
        (mul_nonneg (by positivity) hsin)
    exact ⟨t, ⟨ht0.le, htt.le⟩, mul_pos hkp hwp⟩

/-- A natural-number inequality sufficient to clear every rational denominator.
No asymptotic convergence or approximate arithmetic is used. -/
theorem factorial_domination (K B : ℕ) (hK : 0 < K) (hB : 0 < B) :
    B ^ (2 * K * B ^ 2) * K ^ K ≤ (2 * K * B ^ 2).factorial := by
  let m := K * B ^ 2
  have hB2 : 0 < B ^ 2 := by positivity
  have hmK : K ≤ m := by
    have hh : K * 1 ≤ K * B ^ 2 :=
      Nat.mul_le_mul_left K (Nat.succ_le_of_lt hB2)
    simpa [m] using hh
  have hn : 2 * K * B ^ 2 = 2 * m := by dsimp [m]; ring
  have hpow : K ^ K ≤ K ^ m := Nat.pow_le_pow_right hK hmK
  calc
    _ ≤ B ^ (2 * K * B ^ 2) * K ^ m :=
      Nat.mul_le_mul_left _ hpow
    _ = m ^ m := by
      rw [hn, pow_mul, ← mul_pow]
      congr 1
      simp only [m, mul_comm]
    _ ≤ (m + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ m) _
    _ = 1 * (m + 1) ^ m := by simp
    _ ≤ m.factorial * (m + 1) ^ m :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.factorial_pos m))
    _ ≤ (m + m).factorial := Nat.factorial_mul_pow_le_factorial
    _ = _ := by rw [hn, two_mul]

private theorem kernel_le (s : Seed) (q : ℚ) (hq : (q : ℝ) = target)
    {t : ℝ} (ht : t ∈ Icc 0 target) :
    kernel s q.num q.den t ≤
      (q.den : ℝ) ^ order s q.den / (Nat.factorial (order s q.den) : ℝ) := by
  have hb : 0 ≤ (q.den : ℝ) := by positivity
  have hl : (q.num : ℝ) - (q.den : ℝ) * t = (q.den : ℝ) * (target - t) := by
    rw [numerator_eq q hq]
    ring
  have hnp : 0 ≤ t * ((q.num : ℝ) - (q.den : ℝ) * t) := by
    rw [hl]
    exact mul_nonneg ht.1 (mul_nonneg hb (sub_nonneg.mpr ht.2))
  have hsquare : target ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr target_le_two)
      (add_nonneg target_pos'.le (show (0 : ℝ) ≤ 2 by norm_num))]
  have hsmall : t * (target - t) ≤ 1 := by
    nlinarith [sq_nonneg (t - target / 2)]
  have hp : t * ((q.num : ℝ) - (q.den : ℝ) * t) ≤ (q.den : ℝ) := by
    rw [hl, ← mul_assoc, mul_comm t (q.den : ℝ), mul_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall hb
  unfold kernel
  rw [← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnp hp _) (by positivity)

/-- Gate 3: denominator-free upper bound, for the actual integral in the harness. -/
theorem arccos_integral_uniform_bound : IntegralUniformBound := by
  intro s q hq
  let n := order s q.den
  let R : ℝ := (q.den : ℝ) ^ n / (n.factorial : ℝ)
  let L : ℝ := R * ((u s : ℝ) + (v s : ℝ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hpoint : ∀ t ∈ Icc 0 target, kernel s q.num q.den t * weight s t ≤ L := by
    intro t ht
    dsimp only [L]
    exact mul_le_mul (kernel_le s q hq ht) (weight_le s t)
      (weight_nonneg s ht) hR
  have hJ : auxiliaryIntegral s q.num q.den ≤ target * L := by
    have h := intervalIntegral.integral_mono_on target_pos'.le
      ((integrand_cont s q).intervalIntegrable 0 target)
      (continuous_const.intervalIntegrable 0 target) hpoint
    simpa [auxiliaryIntegral, weight, smul_eq_mul] using h
  have hJ2 : auxiliaryIntegral s q.num q.den ≤ 2 * L :=
    hJ.trans (mul_le_mul_of_nonneg_right target_le_two hL)
  have hscale : 0 ≤ (scale s : ℝ) := by exact_mod_cast (scale_pos s).le
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hdom : (q.den : ℝ) ^ n * (scale s : ℝ) ≤ (n.factorial : ℝ) := by
    have h := factorial_domination (k s) q.den (seed_k_pos s) q.pos
    dsimp only [n, order, scale]
    exact_mod_cast h
  have hratio : R * (scale s : ℝ) ≤ 1 := by
    dsimp only [R]
    rw [div_mul_eq_mul_div, div_le_iff₀ hf, one_mul]
    exact hdom
  calc
    _ ≤ (2 * L) * (scale s : ℝ) :=
      mul_le_mul_of_nonneg_right hJ2 hscale
    _ = (2 * ((u s : ℝ) + (v s : ℝ))) * (R * (scale s : ℝ)) := by
      dsimp only [L]
      ring
    _ ≤ (2 * ((u s : ℝ) + (v s : ℝ))) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (cap s : ℝ) := by simp [cap]

end

end UniformSeededArccos
