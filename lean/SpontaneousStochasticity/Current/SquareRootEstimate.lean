module

public import SpontaneousStochasticity.Interfaces.Twoform
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! # The norm estimate for positive square roots on a real Hilbert space -/

public section

namespace SpontaneousStochasticity.Current

open ContinuousLinearMap Interfaces.Twoform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem current_sq_rayleigh_le {S T : H →L[ℝ] H}
    (hS : S.IsPositive) (hT : T.IsPositive) {x : H} (hx : ‖x‖ = 1) :
    let a := inner ℝ ((S - T) x) x
    a ^ 2 ≤ ‖S * S - T * T‖ + ‖S + T‖ * Real.sqrt (‖S - T‖ ^ 2 - a ^ 2) := by
  intro a
  let D := S - T
  let A := S + T
  let E := S * S - T * T
  let e := D x - a • x
  have ha : |a| ≤ inner ℝ (A x) x := by
    change |inner ℝ (S x - T x) x| ≤ inner ℝ (S x + T x) x
    rw [inner_sub_left, inner_add_left, abs_le]
    constructor <;> linarith only [hS.inner_nonneg_left x, hT.inner_nonneg_left x]
  have hD : ‖D x‖ ≤ ‖D‖ := by simpa only [hx, mul_one] using D.le_opNorm x
  have he : ‖e‖ ≤ Real.sqrt (‖D‖ ^ 2 - a ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    change ‖D x - a • x‖ ^ 2 ≤ _
    rw [norm_sub_sq_real, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right]
    change ‖D x‖ ^ 2 - 2 * (a * a) + a ^ 2 ≤ _
    nlinarith only [(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hD]
  have hpair : inner ℝ (A x) (D x) = inner ℝ (E x) x := by
    change inner ℝ (S x + T x) (S x - T x) = inner ℝ (S (S x) - T (T x)) x
    rw [inner_sub_left, hS.isSymmetric.apply_clm (S x) x,
      hT.isSymmetric.apply_clm (T x) x, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_comm (T x) (S x)]
    ring
  have ht : a * inner ℝ (A x) x = inner ℝ (E x) x - inner ℝ (A x) e := by
    change _ = _ - inner ℝ (A x) (D x - a • x)
    rw [inner_sub_right, real_inner_smul_right, hpair, sub_sub_cancel]
  have hboundE : |inner ℝ (E x) x| ≤ ‖E‖ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖inner ℝ (E x) x‖ ≤ ‖E x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ‖E‖ := by simpa only [hx, mul_one] using E.le_opNorm x
  have hboundA : |inner ℝ (A x) e| ≤ ‖A‖ * Real.sqrt (‖D‖ ^ 2 - a ^ 2) := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ he (norm_nonneg _) (norm_nonneg _))
    simpa only [hx, mul_one] using A.le_opNorm x
  change a ^ 2 ≤ ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - a ^ 2)
  calc
    a ^ 2 = |a| * |a| := by rw [← sq, sq_abs]
    _ ≤ |a| * inner ℝ (A x) x := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    _ = |a * inner ℝ (A x) x| := by
      rw [abs_mul, abs_of_nonneg ((abs_nonneg _).trans ha)]
    _ ≤ |inner ℝ (E x) x| + |inner ℝ (A x) e| := by
      rw [ht, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact norm_sub_le _ _
    _ ≤ ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - a ^ 2) := add_le_add hboundE hboundA

private theorem current_positive_sq_sub_norm_sq_le {S T : H →L[ℝ] H}
    (hS : S.IsPositive) (hT : T.IsPositive) :
    ‖S - T‖ ^ 2 ≤ ‖S * S - T * T‖ := by
  let D := S - T
  let A := S + T
  let E := S * S - T * T
  let q := fun x => |D.rayleighQuotient x|
  let L : Set ℝ := {r | r ^ 2 ≤ ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - r ^ 2)}
  have hclosed : IsClosed L :=
    isClosed_le (f := fun r : ℝ => r ^ 2)
      (g := fun r => ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - r ^ 2)) (by fun_prop) (by fun_prop)
  have hL : Set.range q ⊆ L := by
    rintro _ ⟨x, rfl⟩
    by_cases hzero : x = 0
    · simp only [hzero, q, rayleighQuotient_apply_zero, abs_zero]
      change 0 ^ 2 ≤ ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - 0 ^ 2)
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzero)
    have hq : q x = |inner ℝ (D y) y| := by
      change |D.rayleighQuotient x| = _
      rw [← D.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hzero)),
        rayleighQuotient, reApplyInnerSelf_apply, show ‖‖x‖⁻¹ • x‖ = 1 from hy]
      simp only [one_pow, div_one, RCLike.re_to_real]
      rfl
    rw [hq]
    change |inner ℝ (D y) y| ^ 2 ≤ _
    simp only [sq_abs]
    exact current_sq_rayleigh_le hS hT hy
  have hmem : ‖D‖ ∈ closure (Set.range q) := by
    rw [D.norm_eq_iSup_rayleighQuotient (hS.isSymmetric.sub hT.isSymmetric)]
    exact csSup_mem_closure (Set.range_nonempty q) D.bddAbove_rayleighQuotient
  have h := closure_minimal hL hclosed hmem
  change ‖D‖ ^ 2 ≤ ‖E‖ + ‖A‖ * Real.sqrt (‖D‖ ^ 2 - ‖D‖ ^ 2) at h
  simpa only [sub_self, Real.sqrt_zero, mul_zero, add_zero] using h

/-- Positive square roots are Hölder continuous in operator norm with
constant one. The proof uses the Rayleigh quotients of their difference. -/
theorem current_positive_sqrt_norm_sub_le {B C S T : H →L[ℝ] H}
    (hS : isPositiveSquareRoot B S) (hT : isPositiveSquareRoot C T) :
    ‖S - T‖ ≤ Real.sqrt ‖B - C‖ := by
  have h := current_positive_sq_sub_norm_sq_le hS.1 hT.1
  have hSS : S * S = B := hS.2
  have hTT : T * T = C := hT.2
  rw [hSS, hTT] at h
  exact Real.le_sqrt_of_sq_le h

/-- The square-root estimate with the constant of
`sections/10-currents.tex:336`. -/
theorem currents_sqrt_estimate {B C S T : H →L[ℝ] H}
    (hS : isPositiveSquareRoot B S) (hT : isPositiveSquareRoot C T) :
    ‖S - T‖ ≤ (4 / Real.pi) * ‖B - C‖ ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  refine (current_positive_sqrt_norm_sub_le hS hT).trans ?_
  have hpi : 1 ≤ 4 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr
    (by simpa only [one_mul] using Real.pi_lt_four.le)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hpi (Real.sqrt_nonneg ‖B - C‖)

end SpontaneousStochasticity.Current
