module

public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Comparisons.Skew.TwoPoint
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.exists_isJointVersion_sepChaos
import MatrixChaos.Frozen.exists_isSepNoise
import MatrixChaos.Frozen.exists_satisfiesK2
import MatrixChaos.Frozen.identDistrib_compE_brownianSL
import MatrixChaos.Frozen.identDistrib_leftBrownian_brownianSL
import MatrixChaos.Frozen.sepChaos_eq_leftBrownian

/-! # One-point moments of `J : E_1(y)` for the composition chaos

`sections/11-pf-comparisons.tex:46`: `E_1(y)` has the law of `𝐅_γ`, which is the law of the value at
a point of the separable chaos with covariance `Ĉ` and coupling `γ^{1/2}`; hence `E|J : E_1(y)| < ∞`
uniformly in `y`, and `E[(J : E_1(0))²] = ½(d+2)/d |J|² g(γ) > 0` for skew `J ≠ 0`
(`(e.pf.cmp.twopt)`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- `J : E_1(y)` has a first moment bounded uniformly in `y`, and `E[(J : E_1(0))²] > 0`. -/
theorem exists_integral_abs_compE_skew_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ)
    {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (hJ0 : J ≠ 0) :
    (∃ C : ℝ, ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => ∑ i, ∑ j, J i j * compE φ 0 1 ω y i j) P ∧
        ∫ ω, |∑ i, ∑ j, J i j * compE φ 0 1 ω y i j| ∂P ≤ C) ∧
      0 < ∫ ω, (∑ i, ∑ j, J i j * compE φ 0 1 ω 0 i j) ^ 2 ∂P := by
  obtain ⟨k₀, φ₀, hk₀, -⟩ := exists_satisfiesK2 hd one_pos
  have hk1 := hk₀.satisfiesK1 hd
  have hk01 : k₀ 0 = 1 := hk₀.apply_zero hd
  have hS : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hne : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ≠ (0, 0) := by norm_num
  obtain ⟨Ω₁, m₁, P₁, X, hP₁, hX⟩ := exists_isSepNoise hd hS hS hk₀
  have := hP₁
  set β := Real.sqrt γ with hβ
  obtain ⟨hG, hEq⟩ := sepChaos_eq_leftBrownian hd hS hS hne hk1 hk01 hX β 0
  obtain ⟨E', -, hE'⟩ := exists_isJointVersion_sepChaos hd hS hS hne hk1 hk01 hX β
  have hβ2 : β ^ 2 = γ := Real.sq_sqrt hγ.le
  set Φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A => ∑ i, ∑ j, J i j * A i j with hΦdef
  have hΦ : Measurable Φ := by
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    exact (show Measurable fun A : Matrix (Fin d) (Fin d) ℝ => A i j by fun_prop).const_mul _
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have h5 := (identDistrib_leftBrownian_brownianSL hd hG β hG).2 1
  rw [hβ2] at h5
  have h7 : IdentDistrib (fun ω => E' 1 ω 0) (fun ω => sepChaos hX β 1 0 ω) P₁ P₁ :=
    IdentDistrib.of_ae_eq (hE'.1 1 |>.comp measurable_prodMk_right |>.aemeasurable) (hE'.2 1 0)
  have h6 : IdentDistrib (fun ω => sepChaos hX β 1 0 ω) (fun ω => leftBrownian hG β 1 ω) P₁ P₁ := by
    rw [hEq 1]
    exact IdentDistrib.refl (AEEqFun.aemeasurable _)
  have hid : ∀ y, IdentDistrib (fun ω => Φ (compE φ 0 1 ω y)) (fun ω => Φ (E' 1 ω 0)) P P₁ :=
    fun y => ((identDistrib_compE_brownianSL hd hQ hW hγ hφ hG 1 y).trans
      (h5.symm.trans (h6.symm.trans h7.symm))).comp hΦ
  have hL2 : MemLp (fun ω => Φ (E' 1 ω 0)) 2 P₁ := Comparisons.memLp_skew_entrySum hE' J 1 0
  refine ⟨⟨∫ ω, |Φ (E' 1 ω 0)| ∂P₁, fun y => ⟨(hid y).integrable_iff.2 (hL2.integrable one_le_two), ?_⟩⟩, ?_⟩
  · exact (((hid y).comp (by fun_prop : Measurable fun r : ℝ => |r|)).integral_eq).le
  · have h1 : ∫ ω, (∑ i, ∑ j, J i j * compE φ 0 1 ω 0 i j) ^ 2 ∂P = ∫ ω, Φ (E' 1 ω 0) ^ 2 ∂P₁ :=
      ((hid 0).comp (by fun_prop : Measurable fun r : ℝ => r ^ 2)).integral_eq
    rw [h1]
    simp only [pow_two]
    have h2 := Comparisons.integral_skew_entrySum_mul hd hS hS hne hk1 hk01 hE' hJ 1 0 0
    have hK : kernelK k₀ 1 0 0 = 1 := by simp [kernelK, hk01]
    rw [hK] at h2
    change 0 < ∫ ω, (∑ i, ∑ j, J i j * E' 1 ω 0 i j) * ∑ k, ∑ l, J k l * E' 1 ω 0 k l ∂P₁
    rw [h2, hβ2, mul_one]
    refine mul_pos ?_ (Comparisons.skewProfile_pos hd hS hS hne hγ)
    obtain ⟨i, j, hij⟩ : ∃ i j, J i j ≠ 0 := by
      by_contra hcon
      exact hJ0 (by ext i j; by_contra h; exact hcon ⟨i, j, h⟩)
    exact lt_of_lt_of_le (pow_pos (abs_pos.2 hij) 2 |>.trans_eq (sq_abs _))
      (le_trans (Finset.single_le_sum (f := fun j => J i j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)) (Finset.single_le_sum (f := fun i => ∑ j, J i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

end MatrixChaos
