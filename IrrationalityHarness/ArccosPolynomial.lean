import ArccosBounds
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
Independent Niven-type polynomial endpoint integrality candidate.
The integer endpoint jets are obtained by factorial divisibility and
polynomial reflection, not from any preexisting irrationality theorem.
-/

namespace UniformSeededArccos

open Polynomial intervalIntegral
open scoped Polynomial Nat

noncomputable section

/-- Unnormalized integer polynomial. -/
private def rawPolynomial (a : ℤ) (b n : ℕ) : ℤ[X] :=
  X ^ n * (C a - C (b : ℤ) * X) ^ n

/-- The normalized real polynomial is the original harness kernel. -/
private def normalizedPolynomial (a : ℤ) (b n : ℕ) : ℝ[X] :=
  C ((n.factorial : ℝ)⁻¹) * (X ^ n * (C (a : ℝ) - C (b : ℝ) * X) ^ n)

private theorem normalized_eval (a : ℤ) (b n : ℕ) (t : ℝ) :
    (normalizedPolynomial a b n).eval t =
      t ^ n * ((a : ℝ) - (b : ℝ) * t) ^ n / (n.factorial : ℝ) := by
  simp only [normalizedPolynomial, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    div_eq_mul_inv]
  ring

private theorem normalized_map (a : ℤ) (b n : ℕ) :
    normalizedPolynomial a b n =
      C ((n.factorial : ℝ)⁻¹) * (rawPolynomial a b n).map (Int.castRingHom ℝ) := by
  simp [normalizedPolynomial, rawPolynomial, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

private theorem normalized_degree (a : ℤ) (b n : ℕ) :
    (normalizedPolynomial a b n).natDegree ≤ 2 * n := by
  have hl : (C (a : ℝ) - C (b : ℝ) * X : ℝ[X]).natDegree ≤ 1 := by
    have hm : (C (b : ℝ) * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hm)
  have hp : ((C (a : ℝ) - C (b : ℝ) * X : ℝ[X]) ^ n).natDegree ≤ n := by
    simpa using natDegree_pow_le_of_le n hl
  unfold normalizedPolynomial
  exact (natDegree_C_mul_le _ _).trans
    (by simpa only [two_mul] using natDegree_mul_le_of_le
      (natDegree_X_pow_le (R := ℝ) n) hp)

/-- Every ordinary derivative of this polynomial at the point is integral. -/
private def IntegralJet (p : ℝ[X]) (x : ℝ) : Prop :=
  ∀ j : ℕ, ∃ z : ℤ, (z : ℝ) = (derivative^[j] p).eval x

/-- The coefficient of X^j in the raw polynomial vanishes below n.
Above n, n! divides j!, proving the entire normalized zero-jet integral. -/
private theorem normalized_jet_zero (a : ℤ) (b n : ℕ) :
    IntegralJet (normalizedPolynomial a b n) 0 := by
  intro j
  have he : (derivative^[j] (normalizedPolynomial a b n)).eval 0 =
      (n.factorial : ℝ)⁻¹ * ((j.factorial : ℝ) * ((rawPolynomial a b n).coeff j : ℝ)) := by
    rw [normalized_map, iterate_derivative_C_mul, iterate_derivative_map,
      eval_mul, eval_C, eval_zero_map, ← coeff_zero_eq_eval_zero,
      coeff_iterate_derivative]
    simp [Nat.descFactorial_self, nsmul_eq_mul]
  by_cases hj : n ≤ j
  · obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
    refine ⟨(c : ℤ) * (rawPolynomial a b n).coeff j, ?_⟩
    rw [he, hc]
    push_cast
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hn] <;> ring
  · have hz : (rawPolynomial a b n).coeff j = 0 := by
      simp [rawPolynomial, coeff_X_pow_mul', hj]
    exact ⟨0, by simp [he, hz]⟩

/-- Reflection about c/2 acts by (-1)^j on the jth derivative. -/
private theorem derivative_reflection (c : ℝ) (p : ℝ[X]) (j : ℕ) :
    derivative^[j] (p.comp (C c - X)) =
      C ((-1 : ℝ) ^ j) * (derivative^[j] p).comp (C c - X) := by
  have hd : derivative (C c - X : ℝ[X]) = C (-1 : ℝ) := by simp
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    simp only [Function.iterate_succ_apply, derivative_comp, hd,
      iterate_derivative_C_mul, ih, pow_succ, map_mul]
    ring

private theorem normalized_reflection (a : ℤ) (b n : ℕ) (c : ℝ)
    (ha : (a : ℝ) = (b : ℝ) * c) :
    (normalizedPolynomial a b n).comp (C c - X) = normalizedPolynomial a b n := by
  have hC : C (a : ℝ) = C (b : ℝ) * C c := by
    simpa only [map_mul] using congrArg (C : ℝ →+* ℝ[X]) ha
  have h1 : C (a : ℝ) - C (b : ℝ) * (C c - X) = C (b : ℝ) * X := by
    rw [hC]
    ring
  have h2 : (C (a : ℝ) - C (b : ℝ) * X : ℝ[X]) = C (b : ℝ) * (C c - X) := by
    rw [hC]
    ring
  simp only [normalizedPolynomial, mul_comp, pow_comp, C_comp, X_comp, sub_comp]
  rw [h1, h2, mul_pow, mul_pow]
  ring

private theorem integral_jet_reflection {p : ℝ[X]} {c : ℝ}
    (hs : p.comp (C c - X) = p) (h0 : IntegralJet p 0) : IntegralJet p c := by
  intro j
  have h := derivative_reflection c p j
  rw [hs] at h
  have he := congrArg (fun r : ℝ[X] => r.eval 0) h
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, sub_zero] at he
  obtain ⟨z, hz⟩ := h0 j
  refine ⟨(-1 : ℤ) ^ j * z, ?_⟩
  push_cast
  rw [hz, he, ← mul_assoc, ← mul_pow]
  norm_num

private theorem jet_derivative {p : ℝ[X]} {x : ℝ} (h : IntegralJet p x) :
    IntegralJet p.derivative x := by
  intro j
  simpa only [Function.iterate_succ_apply] using h (j + 1)

/-- Finite polynomial inverse to the oscillator operator 1+D².
The fuel is greater than half the degree. -/
private def oscillatorInverse : ℕ → ℝ[X] → ℝ[X]
  | 0, _ => 0
  | l + 1, p => p - oscillatorInverse l p.derivative.derivative

private theorem derivative_oscillator (l : ℕ) (p : ℝ[X]) :
    (oscillatorInverse l p).derivative = oscillatorInverse l p.derivative := by
  induction l generalizing p with
  | zero => simp [oscillatorInverse]
  | succ l ih => simp only [oscillatorInverse, derivative_sub, ih]

private theorem oscillator_identity (l : ℕ) (p : ℝ[X])
    (hz : derivative^[2 * l] p = 0) :
    oscillatorInverse l p + (oscillatorInverse l p).derivative.derivative = p := by
  induction l generalizing p with
  | zero =>
    have hp : p = 0 := by simpa using hz
    simp [oscillatorInverse, hp]
  | succ l ih =>
    have hn : 2 * (l + 1) = 2 * l + 1 + 1 := by omega
    have h2 : derivative^[2 * l] p.derivative.derivative = 0 := by
      rw [hn, Function.iterate_succ_apply, Function.iterate_succ_apply] at hz
      exact hz
    have hp := ih p.derivative.derivative h2
    simp only [derivative_oscillator] at hp
    simp only [derivative_oscillator, oscillatorInverse]
    linear_combination -hp

private theorem oscillator_eval_integer (l : ℕ) (p : ℝ[X]) (x : ℝ)
    (h : IntegralJet p x) : ∃ z : ℤ, (z : ℝ) = (oscillatorInverse l p).eval x := by
  induction l generalizing p with
  | zero => exact ⟨0, by simp [oscillatorInverse]⟩
  | succ l ih =>
    obtain ⟨z, hz⟩ := h 0
    change (z : ℝ) = p.eval x at hz
    obtain ⟨w, hw⟩ := ih p.derivative.derivative (jet_derivative (jet_derivative h))
    exact ⟨z - w, by simp only [Int.cast_sub, oscillatorInverse, eval_sub, hz, hw]⟩

/-- Fundamental-theorem-of-calculus step: the exact polynomial boundary
expression is the original seeded integral, not a surrogate. -/
private theorem oscillator_integral (s : Seed) (p F : ℝ[X])
    (hF : F + F.derivative.derivative = p) :
    (∫ t in (0 : ℝ)..target, p.eval t * weight s t) =
      (F.derivative.eval target * weight s target -
        F.eval target * weightDerivative s target) -
      (F.derivative.eval 0 * weight s 0 - F.eval 0 * weightDerivative s 0) := by
  let G (t : ℝ) :=
    F.derivative.eval t * weight s t - F.eval t * weightDerivative s t
  have hG (t : ℝ) : HasDerivAt G (p.eval t * weight s t) t := by
    have he : F.eval t + F.derivative.derivative.eval t = p.eval t := by
      simpa only [eval_add] using congrArg (fun q : ℝ[X] => q.eval t) hF
    convert ((F.derivative.hasDerivAt t).mul (weight_hasDerivAt s t)).sub
      ((F.hasDerivAt t).mul (weightDerivative_hasDerivAt s t)) using 1 <;>
        (try rfl) <;> (try rw [← he]) <;> ring
  have hc : Continuous (fun t => p.eval t * weight s t) := by
    unfold weight
    fun_prop
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hc.intervalIntegrable _ _)

/-- Gate 2: every hypothetical rational value produces an integer integral.
The proof is valid uniformly in the numerator, denominator and seed. -/
theorem arccos_integral_integrality : IntegralIntegrality := by
  intro s q hq
  let n := order s q.den
  let p := normalizedPolynomial q.num q.den n
  let F := oscillatorInverse (n + 1) p
  have hdegree : p.natDegree ≤ 2 * n := normalized_degree q.num q.den n
  have hzero : derivative^[2 * (n + 1)] p = 0 :=
    iterate_derivative_eq_zero (by omega)
  have hF : F + F.derivative.derivative = p := oscillator_identity (n + 1) p hzero
  have h0 : IntegralJet p 0 := normalized_jet_zero q.num q.den n
  have ht : IntegralJet p target :=
    integral_jet_reflection
      (normalized_reflection q.num q.den n target (numerator_eq q hq)) h0
  obtain ⟨z0, hz0⟩ := oscillator_eval_integer (n + 1) p 0 h0
  obtain ⟨zt, hzt⟩ := oscillator_eval_integer (n + 1) p target ht
  change (z0 : ℝ) = F.eval 0 at hz0
  change (zt : ℝ) = F.eval target at hzt
  have hd0 : ∃ z : ℤ, (z : ℝ) = F.derivative.eval 0 := by
    dsimp only [F]
    rw [derivative_oscillator]
    exact oscillator_eval_integer (n + 1) p.derivative 0 (jet_derivative h0)
  have hdt : ∃ z : ℤ, (z : ℝ) = F.derivative.eval target := by
    dsimp only [F]
    rw [derivative_oscillator]
    exact oscillator_eval_integer (n + 1) p.derivative target (jet_derivative ht)
  obtain ⟨d0, hd0⟩ := hd0
  obtain ⟨dt, hdt⟩ := hdt
  have hJ : auxiliaryIntegral s q.num q.den =
      (F.derivative.eval target * weight s target -
        F.eval target * weightDerivative s target) -
      (F.derivative.eval 0 * weight s 0 - F.eval 0 * weightDerivative s 0) := by
    simpa only [p, normalized_eval, n, weight, kernel, auxiliaryIntegral] using
      oscillator_integral s p F hF
  have hc : Real.cos target = 0 := by rw [target_eq, Real.cos_pi_div_two]
  have hs : Real.sin target = 1 := by rw [target_eq, Real.sin_pi_div_two]
  refine ⟨dt * (v s : ℤ) + zt * (u s : ℤ) - d0 * (u s : ℤ) + z0 * (v s : ℤ), ?_⟩
  rw [hJ]
  push_cast
  rw [hz0, hzt, hd0, hdt]
  simp only [weight, weightDerivative, hc, hs, Real.cos_zero, Real.sin_zero]
  ring

end

end UniformSeededArccos
