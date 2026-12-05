import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-! Candidate source: UNIFORM_SEEDED_SINGLE_NEGATIVE_IRRATIONALITY.
The integer gate is separate from the three analytic proof obligations.
No admitted theorems, custom axioms, or reference to irrational_pi.
This file has not been elaborated or compiled. -/

namespace UniformSeededArccos

/-- A seed is uniformly sampled from the 36-element finite space. -/
abbrev Seed := Fin 36

def k (s : Seed) : ℕ := s.val / 12 + 1
def u (s : Seed) : ℕ := (s.val % 12) / 4 + 1
def v (s : Seed) : ℕ := s.val % 4

def scale (s : Seed) : ℤ := (k s : ℤ) ^ k s
def cap (s : Seed) : ℤ := 2 * ((u s : ℤ) + (v s : ℤ))
def witness (s : Seed) : ℤ := cap s - scale s

def accept (s : Seed) : Bool := decide (witness s < 0)

/-- Generic single-witness soundness contract. -/
def RationalityBarrier {S : Type*} (α : ℝ) (W : S → ℤ) : Prop :=
  ∀ (s : S) (q : ℚ), (q : ℝ) = α → 0 ≤ W s

theorem single_negative_sound {S : Type*} {α : ℝ} {W : S → ℤ}
    (barrier : RationalityBarrier α W) (s : S) (hn : W s < 0) :
    Irrational α := by
  intro h
  obtain ⟨q, hq⟩ := h
  exact (not_lt_of_ge (barrier s q hq)) hn

/-- The arithmetic interface: a hypothetical rational representation would
    produce a positive integer satisfying the seed's bound. -/
def PositiveIntegerBound (α : ℝ) : Prop :=
  ∀ (s : Seed) (q : ℚ), (q : ℝ) = α →
    ∃ j : ℤ, 0 < j ∧ j * scale s ≤ cap s

theorem scale_pos (s : Seed) : 0 < scale s := by
  unfold scale k
  positivity

theorem barrier_of_integer_bound {α : ℝ}
    (h : PositiveIntegerBound α) : RationalityBarrier α witness := by
  intro s q hq
  obtain ⟨j, hj, hjb⟩ := h s q hq
  have hj1 : (1 : ℤ) ≤ j := by omega
  have hmul := mul_le_mul_of_nonneg_right hj1 (scale_pos s).le
  have hs : scale s ≤ cap s := by
    simpa only [one_mul] using hmul.trans hjb
  exact sub_nonneg.mpr hs

theorem certificate_of_negative_seed {α : ℝ}
    (h : PositiveIntegerBound α) (s : Seed) (hn : witness s < 0) :
    Irrational α :=
  single_negative_sound (barrier_of_integer_bound h) s hn

/-- Explicit reproducible witness: (k,u,v) = (2,1,0). -/
def firstNegative : Seed := ⟨12, by decide⟩

theorem first_negative_value : witness firstNegative = -2 := by decide

theorem first_negative : witness firstNegative < 0 := by decide

/-- Nonnegative does not certify rationality. -/
theorem rejected_seed_value : witness (⟨0, by decide⟩ : Seed) = 1 := by decide

/-- Exact enumeration, not a Monte Carlo estimate. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem negative_seed_count :
    (Finset.univ.filter (fun s : Seed => witness s < 0)).card = 13 := by
  decide

/-- The actual target, in radians. -/
noncomputable def target : ℝ := Real.arccos 0

theorem target_eq : target = Real.pi / 2 := Real.arccos_zero

def order (s : Seed) (b : ℕ) : ℕ := 2 * k s * b ^ 2

/-- Niven-type polynomial under the hypothetical rational representation a/b. -/
noncomputable def kernel (s : Seed) (a : ℤ) (b : ℕ) (t : ℝ) : ℝ :=
  t ^ order s b * ((a : ℝ) - (b : ℝ) * t) ^ order s b /
    (Nat.factorial (order s b) : ℝ)

noncomputable def auxiliaryIntegral (s : Seed) (a : ℤ) (b : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..target,
    kernel s a b t * ((u s : ℝ) * Real.cos t + (v s : ℝ) * Real.sin t)

/-- Obligation 1: the integral is strictly positive. -/
def IntegralPositivity : Prop :=
  ∀ (s : Seed) (q : ℚ), (q : ℝ) = target →
    0 < auxiliaryIntegral s q.num q.den

/-- Obligation 2: endpoint differentiation makes the integral integral-valued. -/
def IntegralIntegrality : Prop :=
  ∀ (s : Seed) (q : ℚ), (q : ℝ) = target →
    ∃ j : ℤ, (j : ℝ) = auxiliaryIntegral s q.num q.den

/-- Obligation 3: eliminate every unknown denominator from the upper bound. -/
def IntegralUniformBound : Prop :=
  ∀ (s : Seed) (q : ℚ), (q : ℝ) = target →
    auxiliaryIntegral s q.num q.den * (scale s : ℝ) ≤ (cap s : ℝ)

/-- Interface assembly: no use of the target's known irrationality. -/
theorem arccos_integer_bound_of_gates
    (hp : IntegralPositivity) (hi : IntegralIntegrality)
    (hb : IntegralUniformBound) : PositiveIntegerBound target := by
  intro s q hq
  obtain ⟨j, hj⟩ := hi s q hq
  have hjpos : (0 : ℝ) < (j : ℝ) := by
    rw [hj]
    exact hp s q hq
  have hjpos' : 0 < j := by exact_mod_cast hjpos
  have hjbound : (j : ℝ) * (scale s : ℝ) ≤ (cap s : ℝ) := by
    rw [hj]
    exact hb s q hq
  have hjbound' : j * scale s ≤ cap s := by exact_mod_cast hjbound
  exact ⟨j, hjpos', hjbound'⟩

/-- The frozen endpoint: one negative seed suffices once the three analytic
    obligations have independently been established. -/
theorem UNIFORM_SEEDED_SINGLE_NEGATIVE_IRRATIONALITY_ARCCOS
    (hp : IntegralPositivity) (hi : IntegralIntegrality)
    (hb : IntegralUniformBound) (s : Seed) (hn : witness s < 0) :
    Irrational (Real.arccos 0) :=
  certificate_of_negative_seed (arccos_integer_bound_of_gates hp hi hb) s hn

/-- Reproducible concrete seed closure, conditional only on the analytic gates. -/
theorem arccos_zero_seed12
    (hp : IntegralPositivity) (hi : IntegralIntegrality)
    (hb : IntegralUniformBound) : Irrational (Real.arccos 0) :=
  UNIFORM_SEEDED_SINGLE_NEGATIVE_IRRATIONALITY_ARCCOS
    hp hi hb firstNegative first_negative

end UniformSeededArccos
