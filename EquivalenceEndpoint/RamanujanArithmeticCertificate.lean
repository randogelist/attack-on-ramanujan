import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Cofinal arithmetic certificate for fixed-prime GL2 Ramanujan

An isolated receiving module for the B-Tier Kuznetsov certificate. No
automorphic conjecture is asserted. The two quantitative spectral estimates
are explicit hypotheses, not axioms, and neither is a certificate-sign
assumption. The exponential-versus-quadratic comparison is proved here.

The literal finite modulus readout is supplied with its Kloosterman and
Bessel-transform functions as parameters. Identifying those functions and
proving the quantitative bounds for the actual automorphic family are
separate analytic formalization obligations.
-/

open Filter Topology
open scoped BigOperators

namespace AttackOnRamanujan.ArithmeticCertificate

noncomputable section

/-- Finite arithmetic readout, with explicit real Kloosterman and Bessel
transform inputs. The intended indices are (1,p^(2*k)) and c <= p^(2*k). -/
def finiteReadout (p : ℕ) (S : ℕ → ℕ → ℕ → ℝ)
    (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 (p ^ (2 * k)),
    S 1 (p ^ (2 * k)) c / (c : ℝ) *
      g (4 * Real.pi * ((p ^ k : ℕ) : ℝ) / (c : ℝ))

/-- The arithmetic witness is positive when the finite sum lies below k². -/
def certificate (T : ℕ → ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 - T k

def CofinalBelow (T : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < k ∧ T k < c * (k : ℝ) ^ 2

def EventuallyBelow (T : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < k → T k < c * (k : ℝ) ^ 2

def EventuallyAbove (T : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < k → c * (k : ℝ) ^ 2 < T k

def CofinalPositive (T : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 0 < k ∧ 0 < certificate T k

def EventuallyPositive (T : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < k → 0 < certificate T k

/-- Use extended reals, since an exceptional spectrum may force +infinity. -/
def normalizedLiminf (T : ℕ → ℝ) : EReal :=
  Filter.liminf (fun k : ℕ => ((T k / (k : ℝ) ^ 2 : ℝ) : EReal)) atTop

/-- Exact quantitative input still to be supplied by the actual spectral
formula and the finite-tail estimate. The two estimates do not assume any
of the certificate equivalences. -/
structure KuznetsovBounds (RP : Prop) (T : ℕ → ℝ) : Prop where
  tempered :
    RP → ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ,
      ∀ k : ℕ, N ≤ k → T k ≤ A * ((k : ℝ) + 1)
  exceptional :
    ¬ RP → ∃ a b A : ℝ, 0 < a ∧ 1 < b ∧ 0 ≤ A ∧ ∃ N : ℕ,
      ∀ k : ℕ, N ≤ k →
        a * b ^ k - A * ((k : ℝ) + 1) ≤ T k

private theorem cast_le {i j : ℕ} (h : i ≤ j) :
    (i : ℝ) ≤ (j : ℝ) := by
  exact_mod_cast h

private theorem one_le_cast {k : ℕ} (h : 0 < k) :
    (1 : ℝ) ≤ (k : ℝ) := by
  have hk : 1 ≤ k := by omega
  exact_mod_cast hk

private theorem cast_pos {k : ℕ} (h : 0 < k) :
    (0 : ℝ) < (k : ℝ) := by
  exact_mod_cast h

/-- Unconditional certificate algebra: no spectral assumptions. -/
theorem COFINAL_POSITIVE_IFF_QUADRATIC_THRESHOLD (T : ℕ → ℝ) :
    CofinalPositive T ↔ CofinalBelow T 1 := by
  constructor
  · intro h N
    obtain ⟨k, hk, hp, hw⟩ := h N
    refine ⟨k, hk, hp, ?_⟩
    unfold certificate at hw
    simpa only [one_mul] using (sub_pos.mp hw)
  · intro h N
    obtain ⟨k, hk, hp, hw⟩ := h N
    refine ⟨k, hk, hp, ?_⟩
    unfold certificate
    apply sub_pos.mpr
    simpa only [one_mul] using hw

theorem EVENTUAL_POSITIVE_IFF_QUADRATIC_THRESHOLD (T : ℕ → ℝ) :
    EventuallyPositive T ↔ EventuallyBelow T 1 := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk hp => ?_⟩
    have hw := hN k hk hp
    unfold certificate at hw
    simpa only [one_mul] using (sub_pos.mp hw)
  · rintro ⟨N, hN⟩
    refine ⟨N, fun k hk hp => ?_⟩
    unfold certificate
    apply sub_pos.mpr
    simpa only [one_mul] using (hN k hk hp)

theorem EVENTUAL_BELOW_TO_COFINAL_BELOW {T : ℕ → ℝ} {c : ℝ}
    (h : EventuallyBelow T c) : CofinalBelow T c := by
  obtain ⟨N, hN⟩ := h
  intro M
  let k := max N M + 1
  have hNk : N ≤ k := by
    dsimp [k]
    omega
  have hMk : M ≤ k := by
    dsimp [k]
    omega
  have hkp : 0 < k := by
    dsimp [k]
    omega
  exact ⟨k, hMk, hkp, hN k hNk hkp⟩

/-- A cofinal arithmetic certificate is exactly an increasing sequence of
positive witnesses. This is purely logical and needs no Kuznetsov bridge. -/
theorem COFINAL_POSITIVE_IFF_WITNESS_SEQUENCE (T : ℕ → ℝ) :
    CofinalPositive T ↔ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ n : ℕ, 0 < f n ∧ 0 < certificate T (f n) := by
  constructor
  · intro h
    have hf : ∃ᶠ k : ℕ in atTop, 0 < k ∧ 0 < certificate T k :=
      frequently_atTop.mpr h
    exact extraction_of_frequently_atTop hf
  · rintro ⟨f, hf, hw⟩ N
    exact ⟨f N, hf.id_le N, (hw N).1, (hw N).2⟩

/-- The tempered linear envelope is eventually below every strictly
positive quadratic threshold. -/
theorem TEMPERED_EVENTUALLY_BELOW {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) (hRP : RP) {c : ℝ}
    (hc : 0 < c) : EventuallyBelow T c := by
  obtain ⟨A, hA, N, hN⟩ := B.tempered hRP
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * A / c)
  refine ⟨max N J, ?_⟩
  intro k hk hkp
  have hNk : N ≤ k := (le_max_left N J).trans hk
  have hJk : J ≤ k := (le_max_right N J).trans hk
  have hkr := cast_pos hkp
  have hk1 := one_le_cast hkp
  have h2 : 2 * A < c * (k : ℝ) := by
    have h := (div_lt_iff₀ hc).mp (lt_of_lt_of_le hJ (cast_le hJk))
    rw [mul_comm (k : ℝ) c] at h
    exact h
  calc
    T k ≤ A * ((k : ℝ) + 1) := hN k hNk
    _ ≤ A * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hA
    _ = (2 * A) * (k : ℝ) := by ring
    _ < (c * (k : ℝ)) * (k : ℝ) := mul_lt_mul_of_pos_right h2 hkr
    _ = c * (k : ℝ) ^ 2 := by ring

/-- The exceptional exponential lower envelope is eventually above every
strictly positive quadratic threshold. No sign dichotomy is assumed. -/
theorem EXCEPTIONAL_EVENTUALLY_ABOVE {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) (hRP : ¬ RP) {c : ℝ}
    (hc : 0 < c) : EventuallyAbove T c := by
  obtain ⟨a, b, A, ha, hb, hA, N, hN⟩ := B.exceptional hRP
  let D : ℝ := c + 2 * A + 1
  have hD : 0 < D := by
    dsimp [D]
    linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hb
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 2 / b ^ k < a / D :=
    hlim.eventually (Iio_mem_nhds (div_pos ha hD))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  refine ⟨max N J, ?_⟩
  intro k hk hkp
  have hNk : N ≤ k := (le_max_left N J).trans hk
  have hJk : J ≤ k := (le_max_right N J).trans hk
  have hkr := cast_pos hkp
  have hk1 := one_le_cast hkp
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hkr.le]
  have hbpow : 0 < b ^ k := pow_pos (lt_trans zero_lt_one hb) k
  have hdom : (k : ℝ) ^ 2 * D < a * b ^ k :=
    (div_lt_div_iff₀ hbpow hD).mp (hJ k hJk)
  have hlinear : A * ((k : ℝ) + 1) ≤ 2 * A * (k : ℝ) ^ 2 := by
    calc
      A * ((k : ℝ) + 1) ≤ A * (2 * (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hA
      _ = 2 * A * (k : ℝ) ^ 2 := by ring
  have hcompare : c * (k : ℝ) ^ 2 + A * ((k : ℝ) + 1) ≤
      (k : ℝ) ^ 2 * D := by
    dsimp [D]
    nlinarith [hlinear, sq_nonneg (k : ℝ)]
  have hs := lt_of_le_of_lt hcompare hdom
  nlinarith [hs, hN k hNk]

/-- Every fixed positive threshold gives the same cofinal criterion. -/
theorem RAMANUJAN_IFF_COFINAL_QUADRATIC_THRESHOLD {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) {c : ℝ} (hc : 0 < c) :
    RP ↔ CofinalBelow T c := by
  constructor
  · intro h
    exact EVENTUAL_BELOW_TO_COFINAL_BELOW (TEMPERED_EVENTUALLY_BELOW B h hc)
  · intro h
    by_contra hn
    obtain ⟨N, hN⟩ := EXCEPTIONAL_EVENTUALLY_ABOVE B hn hc
    obtain ⟨k, hk, hkp, hlt⟩ := h N
    exact (not_lt_of_ge (hN k hk hkp).le) hlt

theorem RAMANUJAN_IFF_EVENTUAL_QUADRATIC_THRESHOLD {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) {c : ℝ} (hc : 0 < c) :
    RP ↔ EventuallyBelow T c := by
  constructor
  · exact fun h => TEMPERED_EVENTUALLY_BELOW B h hc
  · exact fun h => (RAMANUJAN_IFF_COFINAL_QUADRATIC_THRESHOLD B hc).mpr
      (EVENTUAL_BELOW_TO_COFINAL_BELOW h)

theorem RAMANUJAN_IFF_COFINAL_CERTIFICATE {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) : RP ↔ CofinalPositive T :=
  (RAMANUJAN_IFF_COFINAL_QUADRATIC_THRESHOLD B zero_lt_one).trans
    (COFINAL_POSITIVE_IFF_QUADRATIC_THRESHOLD T).symm

theorem RAMANUJAN_IFF_EVENTUAL_CERTIFICATE {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) : RP ↔ EventuallyPositive T :=
  (RAMANUJAN_IFF_EVENTUAL_QUADRATIC_THRESHOLD B zero_lt_one).trans
    (EVENTUAL_POSITIVE_IFF_QUADRATIC_THRESHOLD T).symm

theorem RAMANUJAN_IFF_COFINAL_SMALL_QUADRATIC {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) :
    RP ↔ ∀ c : ℝ, 0 < c → CofinalBelow T c := by
  constructor
  · intro h c hc
    exact (RAMANUJAN_IFF_COFINAL_QUADRATIC_THRESHOLD B hc).mp h
  · intro h
    exact (RAMANUJAN_IFF_COFINAL_QUADRATIC_THRESHOLD B zero_lt_one).mpr
      (h 1 zero_lt_one)

/-- The actual extended-real Filter.liminf criterion, not a surrogate
definition of liminf by certificate signs. -/
theorem RAMANUJAN_IFF_NORMALIZED_LIMINF_LT_ONE {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) :
    RP ↔ normalizedLiminf T < ((1 : ℝ) : EReal) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := TEMPERED_EVENTUALLY_BELOW B h
      (show (0 : ℝ) < 1 / 2 by norm_num)
    have hev : ∀ᶠ k : ℕ in atTop,
        ((T k / (k : ℝ) ^ 2 : ℝ) : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
      apply eventually_atTop.mpr
      refine ⟨max N 1, ?_⟩
      intro k hk
      have hNk : N ≤ k := (le_max_left N 1).trans hk
      have h1k : 1 ≤ k := (le_max_right N 1).trans hk
      have hp : 0 < k := by omega
      have hsq : 0 < (k : ℝ) ^ 2 := pow_pos (cast_pos hp) 2
      exact EReal.coe_le_coe_iff.mpr
        ((div_lt_iff₀ hsq).mpr (hN k hNk hp)).le
    have hle : normalizedLiminf T ≤ ((1 / 2 : ℝ) : EReal) :=
      Filter.liminf_le_of_frequently_le' hev.frequently
    exact lt_of_le_of_lt hle
      (EReal.coe_lt_coe_iff.mpr (by norm_num))
  · intro h
    by_contra hn
    obtain ⟨N, hN⟩ := EXCEPTIONAL_EVENTUALLY_ABOVE B hn
      (show (0 : ℝ) < 1 by norm_num)
    have hev : ∀ᶠ k : ℕ in atTop,
        ((1 : ℝ) : EReal) ≤ ((T k / (k : ℝ) ^ 2 : ℝ) : EReal) := by
      apply eventually_atTop.mpr
      refine ⟨max N 1, ?_⟩
      intro k hk
      have hNk : N ≤ k := (le_max_left N 1).trans hk
      have h1k : 1 ≤ k := (le_max_right N 1).trans hk
      have hp : 0 < k := by omega
      have hsq : 0 < (k : ℝ) ^ 2 := pow_pos (cast_pos hp) 2
      exact EReal.coe_le_coe_iff.mpr
        ((le_div_iff₀ hsq).mpr (hN k hNk hp).le)
    have hge : ((1 : ℝ) : EReal) ≤ normalizedLiminf T := by
      unfold normalizedLiminf
      rw [Filter.liminf_eq]
      exact le_sSup hev
    exact (not_lt_of_ge hge) h

/-- Under the quantitative bridge the certificate tends to +infinity. -/
theorem RAMANUJAN_IFF_CERTIFICATE_TENDS_TO_TOP {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) :
    RP ↔ Tendsto (certificate T) atTop atTop := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := TEMPERED_EVENTUALLY_BELOW B h
      (show (0 : ℝ) < 1 / 2 by norm_num)
    apply tendsto_atTop.mpr
    intro L
    obtain ⟨J, hJ⟩ := exists_nat_gt (2 * L)
    apply eventually_atTop.mpr
    refine ⟨max (max N J) 1, ?_⟩
    intro k hk
    have hNk : N ≤ k := (le_max_left N J).trans ((le_max_left (max N J) 1).trans hk)
    have hJk : J ≤ k := (le_max_right N J).trans ((le_max_left (max N J) 1).trans hk)
    have h1k : 1 ≤ k := (le_max_right (max N J) 1).trans hk
    have hp : 0 < k := by omega
    have hkr := cast_pos hp
    have hk1 := one_le_cast hp
    have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hkr.le]
    have hL : 2 * L < (k : ℝ) := lt_of_lt_of_le hJ (cast_le hJk)
    have hbelow := hN k hNk hp
    unfold certificate
    linarith
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_gt_atTop (0 : ℝ))
    exact (RAMANUJAN_IFF_EVENTUAL_CERTIFICATE B).mpr
      ⟨N, fun k hk _ => hN k hk⟩

/-- Specialized finite-sum receiving endpoint. The actual S and g and their
Kuznetsov estimates must still be constructed from the arithmetic data. -/
theorem RAMANUJAN_IFF_FINITE_READOUT_CERTIFICATE
    {RP : Prop} (p : ℕ) (S : ℕ → ℕ → ℕ → ℝ) (g : ℝ → ℝ)
    (B : KuznetsovBounds RP (finiteReadout p S g)) :
    RP ↔ CofinalPositive (finiteReadout p S g) :=
  RAMANUJAN_IFF_COFINAL_CERTIFICATE B

/-- Six equivalent certificate formulations, including witness extraction. -/
theorem RAMANUJAN_CERTIFICATE_EQUIVALENCE_ATLAS {RP : Prop} {T : ℕ → ℝ}
    (B : KuznetsovBounds RP T) :
    (RP ↔ EventuallyPositive T) ∧
    (RP ↔ CofinalPositive T) ∧
    (RP ↔ normalizedLiminf T < ((1 : ℝ) : EReal)) ∧
    (RP ↔ ∀ c : ℝ, 0 < c → CofinalBelow T c) ∧
    (RP ↔ Tendsto (certificate T) atTop atTop) ∧
    (RP ↔ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ n : ℕ, 0 < f n ∧ 0 < certificate T (f n)) :=
  ⟨RAMANUJAN_IFF_EVENTUAL_CERTIFICATE B,
    RAMANUJAN_IFF_COFINAL_CERTIFICATE B,
    RAMANUJAN_IFF_NORMALIZED_LIMINF_LT_ONE B,
    RAMANUJAN_IFF_COFINAL_SMALL_QUADRATIC B,
    RAMANUJAN_IFF_CERTIFICATE_TENDS_TO_TOP B,
    (RAMANUJAN_IFF_COFINAL_CERTIFICATE B).trans
      (COFINAL_POSITIVE_IFF_WITNESS_SEQUENCE T)⟩

end
end AttackOnRamanujan.ArithmeticCertificate
