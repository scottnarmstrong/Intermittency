module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.TiltedMatrix
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Analysis.Convex.Deriv
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.Thresholds
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap

/-! # Bounds on the tilted strain

Section 11, Steps 6a and 6e (`12-order.tex:269, 323`): `c_K = Λ_r'(K)` is bounded, it is at least
`c̲/2` for `K ∈ [Λ₀, Λ₁]` and a large truncation radius, and the tilted strain matrix has the norm
`c*^{1/2} |c_K|`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim
open QuenchedIntermittency.OrderTilt

namespace QuenchedIntermittency.OrderLowerBlock

variable {d : ℕ} [NeZero d]

/-- `|𝐃^{(K)} ξ| ≤ c*^{1/2} |v| |ξ|`. -/
theorem vecNorm_tiltedStrainMatrix_le (hd : 2 ≤ d) (cstar v : ℝ) (ξ : Vec d) :
    vecNorm (matVecMul (tiltedStrainMatrix d cstar v) ξ) ≤ Real.sqrt cstar * |v| * vecNorm ξ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine le_of_sq_le_sq ?_ (by have := vecNorm_nonneg ξ; positivity)
  rw [mul_pow, vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq]
  unfold vecNormSq vecDot
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : matVecMul (tiltedStrainMatrix d cstar v) ξ i =
      Real.sqrt cstar * v * (if i = 0 then 1 else -(1 / ((d : ℝ) - 1))) * ξ i := by
    change Matrix.mulVec (Matrix.diagonal _) ξ i = _
    rw [Matrix.mulVec_diagonal]
  have h2 : (if i = 0 then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) ^ 2 ≤ 1 := by
    split_ifs
    · norm_num
    · rw [neg_sq, div_pow, one_pow, div_le_one (by nlinarith only [hd'])]
      nlinarith only [hd']
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.sqrt cstar * |v| * ξ i))
  have h4 := sq_abs v
  calc _ = (Real.sqrt cstar) ^ 2 * v ^ 2 * (ξ i) ^ 2 *
        (if i = 0 then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) ^ 2 := by ring
    _ ≤ _ := by
      rw [← h4]
      linarith only [h3]

/-- `|Λ_r'(K)| ≤ C (1 + K)²` for `K ≥ 0`, uniformly in the truncation radius. -/
theorem exists_abs_deriv_logMGF_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ProbabilityMeasure (ShellField d)), IsModelZeroShellLaw cstar ρ →
      ∀ (r : ℕ) (K : ℝ), 0 ≤ K →
        |deriv (cgf (truncatedStrain (d := d) cstar r) ρ.toMeasure) K| ≤ C * (1 + K) ^ 2 := by
  obtain ⟨C, hC, h⟩ := truncatedStrain_logMGF d cstar hcstar
  refine ⟨C, hC, fun ρ hρ r K hK ↦ ?_⟩
  obtain ⟨-, -, hsm, -, hconv, hb, -, -⟩ := h ρ hρ r
  set L := cgf (truncatedStrain (d := d) cstar r) ρ.toMeasure
  have hdiff : DifferentiableAt ℝ L K := (hsm.differentiable (by simp)) K
  have h1 := hconv.deriv_le_slope (Set.mem_univ K) (Set.mem_univ (K + 1)) (by linarith) hdiff
  have h2 := hconv.slope_le_deriv (Set.mem_univ (K - 1)) (Set.mem_univ K) (by linarith) hdiff
  rw [slope_def_field, add_sub_cancel_left, div_one] at h1
  rw [slope_def_field, sub_sub_cancel, div_one] at h2
  rw [abs_le]
  constructor
  · have h3 : (K - 1) ^ 2 ≤ (1 + K) ^ 2 := by nlinarith only [hK]
    have h4 := mul_le_mul_of_nonneg_left h3 hC.le
    linarith only [h2, (hb K).1, (hb (K - 1)).2, h4]
  · have h5 := (hb (K + 1)).2
    rw [add_comm K 1] at h5
    rw [add_comm K 1] at h1
    linarith only [h1, h5, (hb K).1]

/-- `c_K ≥ c̲/2` for `K ∈ [Λ₀, Λ₁]` and a large truncation radius, with `c̲ = l₀/Λ₁`. -/
theorem exists_deriv_logMGF_ge (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) {Λ₀ Λ₁ : ℝ}
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ r₁ : ℕ, ∀ (ρ : ProbabilityMeasure (ShellField d)),
      IsModelZeroShellLaw cstar ρ → ∀ r : ℕ, r₁ ≤ r → ∀ K ∈ Set.Icc Λ₀ Λ₁,
        c ≤ deriv (cgf (truncatedStrain (d := d) cstar r) ρ.toMeasure) K := by
  obtain ⟨C, hC, hprof⟩ := exists_profile_constants d cstar hcstar
  obtain ⟨D, hD, htr⟩ := truncatedStrain_logMGF d cstar hcstar
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hΛ₁ : 0 < Λ₁ := hΛ₀.trans_le hΛ
  set l₀ := Real.log (1 + Real.log 3 / (2 * (d + 2)) * Λ₀ ^ 2) with hl₀def
  have hl₀ : 0 < l₀ := Real.log_pos (by
    have : 0 < Real.log 3 / (2 * ((d : ℝ) + 2)) * Λ₀ ^ 2 := by positivity
    linarith only [this])
  obtain ⟨r₁, hr₁⟩ := exists_mul_rpow_neg_le (D * (1 + Λ₁) * Real.exp (D * Λ₁ ^ 2))
    (c := d / 2) (by positivity) (by positivity : 0 < l₀ / Λ₁ / 2)
  refine ⟨l₀ / Λ₁ / 2, by positivity, r₁, fun ρ hρ r hr K hK ↦ ?_⟩
  have hK0 : 0 < K := hΛ₀.trans_le hK.1
  obtain ⟨-, -, -, hlow, -⟩ := hprof ρ hρ Λ₀ Λ₁ hΛ₀ K hK
  obtain ⟨-, -, -, -, -, -, -, herr⟩ := htr ρ hρ r
  have h1 := herr K hK0.le
  have h2 : D * (1 + K) * Real.exp (D * K ^ 2) * (3 : ℝ) ^ (-((d : ℝ) * r / 2)) ≤ l₀ / Λ₁ / 2 := by
    refine le_trans ?_ (hr₁ r (by exact_mod_cast hr))
    rw [show -((d : ℝ) * r / 2) = -(d / 2 * (r : ℝ)) by ring]
    have := hK.2
    gcongr
  have h3 := abs_nonneg (cgf (truncatedStrain (d := d) cstar r) ρ.toMeasure K -
    Real.log 3 * strainProfile cstar ρ hρ K)
  have h4 := (abs_le.1 ((le_add_of_nonneg_left h3).trans (h1.trans h2))).1
  linarith only [h4, hlow]

end QuenchedIntermittency.OrderLowerBlock
