import RamanujanArithmeticCertificate
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positive-spectrum derivation of the arithmetic certificate bounds

This module constructs the linear and exponential estimates consumed by
RamanujanArithmeticCertificate from actual finite even-power sums and a
positive finite measure. No estimate of the full spectral integral is a
field of the input. The measure, local Satake selection, integrability,
positive exceptional atoms and the finite-cutoff approximation remain
explicit providers. The actual level-one Kuznetsov identity and Bessel
tail estimate are not asserted by this module.
-/

open Filter Topology MeasureTheory
open scoped BigOperators

namespace AttackOnRamanujan.KuznetsovBridge

open AttackOnRamanujan.ArithmeticCertificate

noncomputable section

/-- Real readout of the reciprocal-pair even Hecke moment:
1 + sum_{j=1}^k Re(alpha^(2j) + alpha^(-2j)). -/
def evenMoment (z : ℂ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k + 1), (z ^ (2 * j)).re) +
  ∑ j ∈ Finset.range k, (z⁻¹ ^ (2 * (j + 1))).re

private theorem unitPowerReBounds {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    -(1 : ℝ) ≤ (z ^ j).re ∧ (z ^ j).re ≤ 1 := by
  have hnorm : ‖z ^ j‖ = 1 := by rw [norm_pow, hz, one_pow]
  have h := Complex.abs_re_le_norm (z ^ j)
  rw [hnorm] at h
  exact abs_le.mp h

/-- The tempered bound is proved by summing the elementary unit-circle
power estimates. No trace formula or arithmetic positivity is assumed. -/
theorem EVEN_MOMENT_TEMPERED_BOUNDS {z : ℂ} (hz : ‖z‖ = 1)
    (k : ℕ) :
    -(2 * (k : ℝ) + 1) ≤ evenMoment z k ∧
      evenMoment z k ≤ 2 * (k : ℝ) + 1 := by
  have hi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have h₁lo : -((k : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (k + 1), (z ^ (2 * j)).re := by
    calc
      -((k : ℝ) + 1) =
          ∑ _j ∈ Finset.range (k + 1), (-1 : ℝ) := by
            simp [nsmul_eq_mul] <;> ring
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        (unitPowerReBounds hz (2 * j)).1
  have h₁hi : (∑ j ∈ Finset.range (k + 1), (z ^ (2 * j)).re) ≤
      (k : ℝ) + 1 := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => (unitPowerReBounds hz (2 * j)).2
      _ = (k : ℝ) + 1 := by simp [nsmul_eq_mul]
  have h₂lo : -(k : ℝ) ≤
      ∑ j ∈ Finset.range k, (z⁻¹ ^ (2 * (j + 1))).re := by
    calc
      -(k : ℝ) = ∑ _j ∈ Finset.range k, (-1 : ℝ) := by
        simp [nsmul_eq_mul] <;> ring
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
        (unitPowerReBounds hi (2 * (j + 1))).1
  have h₂hi : (∑ j ∈ Finset.range k, (z⁻¹ ^ (2 * (j + 1))).re) ≤
      (k : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ => (unitPowerReBounds hi (2 * (j + 1))).2
      _ = (k : ℝ) := by simp [nsmul_eq_mul]
  unfold evenMoment
  constructor <;> linarith

private theorem realEvenRe (r : ℝ) (j : ℕ) :
    ((r : ℂ) ^ (2 * j)).re = r ^ (2 * j) := by
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem realEvenNonneg (r : ℝ) (j : ℕ) :
    0 ≤ r ^ (2 * j) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg r) j

/-- Even powers of a real reciprocal pair cannot cancel each other.
The single largest-root term gives the exponential lower bound. -/
theorem EVEN_MOMENT_REAL_LOWER (r : ℝ) (k : ℕ) :
    ‖(r : ℂ)‖ ^ (2 * k) ≤ evenMoment (r : ℂ) k := by
  have h₁ : 0 ≤ ∑ j ∈ Finset.range k, ((r : ℂ) ^ (2 * j)).re := by
    apply Finset.sum_nonneg
    intro j _
    rw [realEvenRe]
    exact realEvenNonneg r j
  have h₂ : 0 ≤ ∑ j ∈ Finset.range k,
      ((r : ℂ)⁻¹ ^ (2 * (j + 1))).re := by
    apply Finset.sum_nonneg
    intro j _
    rw [← Complex.ofReal_inv, realEvenRe]
    exact realEvenNonneg r⁻¹ (j + 1)
  have heq : ‖(r : ℂ)‖ ^ (2 * k) =
      ((r : ℂ) ^ (2 * k)).re := by
    rw [Complex.norm_real, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (realEvenNonneg r k), realEvenRe]
  unfold evenMoment
  rw [Finset.sum_range_succ, heq]
  linarith

/-- A positive finite spectral measure with reciprocal local data.
The selected root has maximal modulus (at least one); exceptional roots
are real and exceptional cusp forms have strictly positive singleton mass.
Tempered continuous spectrum is allowed. -/
structure PositiveSpectrum (ι : Type*) [MeasurableSpace ι] where
  μ : Measure ι
  finite : IsFiniteMeasure μ
  alpha : ι → ℂ
  maximalRadius : ∀ i, 1 ≤ ‖alpha i‖
  exceptionalReal : ∀ i, 1 < ‖alpha i‖ → ∃ r : ℝ, alpha i = (r : ℂ)
  exceptionalAtom : ∀ i, 1 < ‖alpha i‖ → 0 < μ.real {i}
  integrableMoment : ∀ k : ℕ, Integrable (fun i => evenMoment (alpha i) k) μ

def Ramanujan {ι : Type*} [MeasurableSpace ι]
    (D : PositiveSpectrum ι) : Prop :=
  ∀ i, ‖D.alpha i‖ = 1

def spectralIntegral {ι : Type*} [MeasurableSpace ι]
    (D : PositiveSpectrum ι) (k : ℕ) : ℝ :=
  ∫ i, evenMoment (D.alpha i) k ∂D.μ

/-- Every spectral point has the same linear lower envelope, including
exceptional points; in the latter case the stronger nonnegative bound holds. -/
theorem SPECTRAL_POINT_LOWER {ι : Type*} [MeasurableSpace ι]
    (D : PositiveSpectrum ι) (i : ι) (k : ℕ) :
    -(2 * (k : ℝ) + 1) ≤ evenMoment (D.alpha i) k := by
  by_cases h : ‖D.alpha i‖ = 1
  · exact (EVEN_MOMENT_TEMPERED_BOUNDS h k).1
  · have hr : 1 < ‖D.alpha i‖ :=
      lt_of_le_of_ne (D.maximalRadius i) (Ne.symm h)
    obtain ⟨r, hr⟩ := D.exceptionalReal i hr
    rw [hr]
    have hn : 0 ≤ ‖(r : ℂ)‖ ^ (2 * k) := by positivity
    have hm := EVEN_MOMENT_REAL_LOWER r k
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith

/-- The tempered spectral upper bound is derived by integral monotonicity. -/
theorem TEMPERED_SPECTRAL_UPPER {ι : Type*} [MeasurableSpace ι]
    (D : PositiveSpectrum ι) (h : Ramanujan D) (k : ℕ) :
    spectralIntegral D k ≤ D.μ.real Set.univ * (2 * (k : ℝ) + 1) := by
  letI : IsFiniteMeasure D.μ := D.finite
  have hc : Integrable (fun _ : ι => 2 * (k : ℝ) + 1) D.μ :=
    integrable_const _
  have hb := integral_mono (D.integrableMoment k) hc
    (fun i => (EVEN_MOMENT_TEMPERED_BOUNDS (h i) k).2)
  change spectralIntegral D k ≤
    ∫ _ : ι, (2 * (k : ℝ) + 1) ∂D.μ at hb
  rw [integral_const, smul_eq_mul] at hb
  exact hb

/-- Isolate an exceptional positive-mass atom from the genuine measure
integral by shifting every moment by its universal lower envelope. -/
theorem EXCEPTIONAL_SPECTRAL_LOWER {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (D : PositiveSpectrum ι)
    (i : ι) (hi : 1 < ‖D.alpha i‖) (k : ℕ) :
    D.μ.real {i} * ‖D.alpha i‖ ^ (2 * k) -
        D.μ.real Set.univ * (2 * (k : ℝ) + 1) ≤ spectralIntegral D k := by
  letI : IsFiniteMeasure D.μ := D.finite
  let C : ℝ := 2 * (k : ℝ) + 1
  let F : ι → ℝ := fun j => evenMoment (D.alpha j) k + C
  have hc : Integrable (fun _ : ι => C) D.μ := integrable_const _
  have hF : Integrable F D.μ := (D.integrableMoment k).add hc
  have hFn : ∀ j, 0 ≤ F j := by
    intro j
    have h := SPECTRAL_POINT_LOWER D j k
    dsimp [F, C]
    linarith
  have hsingle := setIntegral_le_integral (s := {i}) hF (ae_of_all D.μ hFn)
  rw [integral_singleton F i] at hsingle
  change D.μ.real {i} • (evenMoment (D.alpha i) k + C) ≤
    ∫ j, (evenMoment (D.alpha j) k + C) ∂D.μ at hsingle
  rw [integral_add (D.integrableMoment k) hc, integral_const] at hsingle
  simp only [smul_eq_mul] at hsingle
  change D.μ.real {i} * (evenMoment (D.alpha i) k + C) ≤
    spectralIntegral D k + D.μ.real Set.univ * C at hsingle
  obtain ⟨r, hr⟩ := D.exceptionalReal i hi
  have hp : ‖D.alpha i‖ ^ (2 * k) ≤ evenMoment (D.alpha i) k := by
    rw [hr]
    exact EVEN_MOMENT_REAL_LOWER r k
  have ha := (D.exceptionalAtom i hi).le
  have hprod := mul_le_mul_of_nonneg_left hp ha
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hshift := mul_nonneg ha hC
  change D.μ.real {i} * ‖D.alpha i‖ ^ (2 * k) -
    D.μ.real Set.univ * C ≤ spectralIntegral D k
  linarith

/-- A uniform eventual finite-cutoff error suffices; the paper's O(p^(-k))
estimate is stronger than this hypothesis. -/
def BoundedCutoffError {ι : Type*} [MeasurableSpace ι]
    (D : PositiveSpectrum ι) (T : ℕ → ℝ) : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    |T k - spectralIntegral D k| ≤ E

/-- Construct the previous two-envelope certificate provider from the
positive measure and cutoff approximation. Neither spectral-integral
estimate is assumed. -/
theorem KUZNETSOV_BOUNDS_OF_POSITIVE_SPECTRUM {ι : Type*}
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : PositiveSpectrum ι) (T : ℕ → ℝ)
    (tail : BoundedCutoffError D T) :
    KuznetsovBounds (Ramanujan D) T := by
  obtain ⟨E, hE, N, htail⟩ := tail
  let M : ℝ := D.μ.real Set.univ
  have hM : 0 ≤ M := by dsimp [M]; exact measureReal_nonneg
  have hbudget (k : ℕ) :
      M * (2 * (k : ℝ) + 1) + E ≤
        (2 * M + E) * ((k : ℝ) + 1) := by
    have hk : 0 ≤ (k : ℝ) := by positivity
    nlinarith [mul_nonneg hE hk]
  constructor
  · intro h
    refine ⟨2 * M + E, by linarith, N, ?_⟩
    intro k hk
    have hU := TEMPERED_SPECTRAL_UPPER D h k
    change spectralIntegral D k ≤ M * (2 * (k : ℝ) + 1) at hU
    have ht := (abs_le.mp (htail k hk)).2
    exact le_trans (show T k ≤ M * (2 * (k : ℝ) + 1) + E by
      linarith) (hbudget k)
  · intro hn
    classical
    unfold Ramanujan at hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hr : 1 < ‖D.alpha i‖ :=
      lt_of_le_of_ne (D.maximalRadius i) (Ne.symm hi)
    have hw := D.exceptionalAtom i hr
    have hb : 1 < ‖D.alpha i‖ ^ 2 := by
      have hh := mul_pos (sub_pos.mpr hr)
        (show 0 < ‖D.alpha i‖ + 1 by linarith)
      nlinarith
    refine ⟨D.μ.real {i}, ‖D.alpha i‖ ^ 2, 2 * M + E,
      hw, hb, by linarith, N, ?_⟩
    intro k hk
    have hU := EXCEPTIONAL_SPECTRAL_LOWER D i hr k
    change D.μ.real {i} * ‖D.alpha i‖ ^ (2 * k) -
      M * (2 * (k : ℝ) + 1) ≤ spectralIntegral D k at hU
    have ht := (abs_le.mp (htail k hk)).1
    rw [← pow_mul]
    linarith [hbudget k]

/-- The cofinal arithmetic certificate with the quantitative growth law
derived from the positive-spectrum hypotheses. -/
theorem RAMANUJAN_IFF_COFINAL_CERTIFICATE_OF_POSITIVE_SPECTRUM
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : PositiveSpectrum ι) (T : ℕ → ℝ)
    (tail : BoundedCutoffError D T) :
    Ramanujan D ↔ CofinalPositive T :=
  RAMANUJAN_IFF_COFINAL_CERTIFICATE
    (KUZNETSOV_BOUNDS_OF_POSITIVE_SPECTRUM D T tail)

/-- Actual extended-real normalized liminf receiving theorem. -/
theorem RAMANUJAN_IFF_LIMINF_OF_POSITIVE_SPECTRUM
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : PositiveSpectrum ι) (T : ℕ → ℝ)
    (tail : BoundedCutoffError D T) :
    Ramanujan D ↔ normalizedLiminf T < ((1 : ℝ) : EReal) :=
  RAMANUJAN_IFF_NORMALIZED_LIMINF_LT_ONE
    (KUZNETSOV_BOUNDS_OF_POSITIVE_SPECTRUM D T tail)

/-- Finite arithmetic readout receiving theorem. S and g are still inputs;
this declaration does not assert their Kuznetsov approximation. -/
theorem RAMANUJAN_IFF_FINITE_READOUT_OF_POSITIVE_SPECTRUM
    {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (D : PositiveSpectrum ι) (p : ℕ) (S : ℕ → ℕ → ℕ → ℝ) (g : ℝ → ℝ)
    (tail : BoundedCutoffError D (finiteReadout p S g)) :
    Ramanujan D ↔ CofinalPositive (finiteReadout p S g) :=
  RAMANUJAN_IFF_COFINAL_CERTIFICATE_OF_POSITIVE_SPECTRUM D _ tail

end
end AttackOnRamanujan.KuznetsovBridge
