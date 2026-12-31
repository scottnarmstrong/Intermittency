module

public import SpontaneousStochasticity.Compare.BlockDifference
public import SpontaneousStochasticity.Compare.DifferenceEquation
import SpontaneousStochasticity.Blocks.DerivativeMoments
import SpontaneousStochasticity.Blocks.CenterTails

/-! # The uniform L⁶⁴ estimate on the coefficient difference quotient -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open Grad MeasureTheory Filter
open scoped ENNReal NNReal Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem ae_comparison_coefficientDifference (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hh : h0 < h) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (y : Vec d) (δ : ℝ) :
    let κ := clippedUpperBlock P hP nu m h h0 hd psi
    let K := clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
    (⇑(comparisonDifferenceQuotient hP y δ K) :
      ShellSequence d → HilbertVec d →L[ℝ] HilbertVec d) =ᵐ[P.toMeasure]
      fun j => matToHilbertOperator d (δ⁻¹ • (κ j y - κ j 0)) := by
  intro κ K
  let U := comparisonPullback hP y K
  have he := ae_clippedUpperBlockOperator hP nu m h h0 hd hcont hpsi hzero
  have ht := (clippedUpperBlock_isStationarySkewField hP nu m h h0 hh hd hcont hpsi hzero 1).2.2.2.1
  have ht' (j : ShellSequence d) : κ (ShellField.translateSequence y j) 0 = κ j y := by
    simpa only [one_smul, zero_add] using ht y j 0
  filter_upwards [Lp.coeFn_smul δ⁻¹ (U - K), Lp.coeFn_sub U K, ae_comparisonPullback hP y K, he,
    (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp he] with j h₁ h₂ h₃ h₄ h₅
  change (δ⁻¹ • (U - K) : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) j = _
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Function.comp_apply,
    show K j = shellSkewOperator κ j from h₄,
    show K (ShellField.translateSequence y j) = shellSkewOperator κ (ShellField.translateSequence y j)
      from h₅]
  simp only [shellSkewOperator, ht']
  change δ⁻¹ • (matToHilbertOperatorLinear d (κ j y) - matToHilbertOperatorLinear d (κ j 0)) =
    matToHilbertOperatorLinear d (δ⁻¹ • (κ j y - κ j 0))
  rw [map_smul, map_sub]

private theorem comparison_coefficientDifference_norm_le (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h0 ell : ℤ) (hh : h0 < h) (hd : 2 ≤ d) {psi : ℝ → ℝ}
    {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0)
    (i : Fin d) {δ : ℝ} (hδ : δ ≠ 0) (hδs : |δ| < (3 : ℝ) ^ ell / 2) :
    let K := clippedUpperBlockOperator hP nu m h h0 hd hL.continuous hpsi hzero
    let D := comparisonDifferenceQuotient hP (δ • basisVec i) δ K
    ∀ᵐ j ∂P.toMeasure, ‖D j‖ ≤ (1 + (L : ℝ)) * ((d : ℝ) ^ 2 * ((3 : ℝ) ^ ell)⁻¹) *
      Blocks.blockDerivativeSize ell 0 (Blocks.normalizedUpperBlock P hP nu m h h0 j) := by
  intro K D
  let κ := clippedUpperBlock P hP nu m h h0 hd psi
  filter_upwards [ae_comparison_coefficientDifference hP nu m h h0 hh hd hL.continuous hpsi hzero
    (δ • basisVec i) δ] with j hj
  change D j = matToHilbertOperator d (δ⁻¹ • (κ j (δ • basisVec i) - κ j 0)) at hj
  rw [hj]
  change matrixOperatorNorm (δ⁻¹ • (κ j (δ • basisVec i) - κ j 0)) ≤ _
  change ‖matToHilbertOperatorLinear d (δ⁻¹ • (κ j (δ • basisVec i) - κ j 0))‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv]
  change |δ|⁻¹ * matrixOperatorNorm (κ j (δ • basisVec i) - κ j 0) ≤ _
  refine (mul_le_mul_of_nonneg_left (matrixOperatorNorm_le_matrixFrobeniusNorm _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (clippedUpperBlock_difference_le hP nu m h h0 ell hd
    hL hpsi hzero j i hδs) (by positivity)).trans_eq ?_
  have hδabs : |δ| ≠ 0 := abs_ne_zero.mpr hδ
  field_simp [hδabs]

/-- Every short coordinate difference quotient of the clipped upper block
has the L⁶⁴ bound of order √γ 3^(-m-h₀). -/
theorem clippedUpperBlock_difference_eLpNorm_le (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    {psi : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L psi)
    (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, psi t = 0) :
    ∃ gamma0 C : ℝ, 0 < gamma0 ∧ gamma0 ≤ 1 / 32 ∧ 0 < C ∧
      ∀ (gamma : ℝ), 0 < gamma → gamma ≤ gamma0 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
          (nu : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
          ∀ (h0 : ℤ), 1 ≤ h0 →
            let h := Blocks.blockWidth c1 gamma
            4 ≤ h → (h0 : ℝ) ≤ (h : ℝ) / 4 →
            ∀ (hd : 2 ≤ d) (i : Fin d) (δ : ℝ), δ ≠ 0 → |δ| < (3 : ℝ) ^ (m + h0) / 2 →
              let K := clippedUpperBlockOperator hP nu m h h0 hd hL.continuous hpsi hzero
              let D := comparisonDifferenceQuotient hP (δ • basisVec i) δ K
              eLpNorm (⇑D) 64 P.toMeasure ≤
                ENNReal.ofReal (C * Real.sqrt gamma * (3 : ℝ) ^ (-(m + h0))) := by
  obtain ⟨g0, C0, hg0, hg032, hC0, hb⟩ :=
    Blocks.normalized_upperBlock_derivative_moment d cstar hcstar
  let C := (1 + (L : ℝ)) * ((d : ℝ) ^ 2 + 1) * (8 * C0)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨g0, C, hg0, hg032, hC, ?_⟩
  intro gamma hgamma hsmall P hP nu m c1 _ hc1 h0 hh0 h hh hquarter hd i δ hδ hδs K D
  let ell := m + h0
  let W (j : ShellSequence d) := Blocks.blockDerivativeSize ell 0
    (Blocks.normalizedUpperBlock P hP nu m h h0 j)
  let A := (1 + (L : ℝ)) * ((d : ℝ) ^ 2 * ((3 : ℝ) ^ ell)⁻¹)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hh0h : h0 < h := by
    exact Int.cast_lt.mp (hquarter.trans_lt (by linarith [show (4 : ℝ) ≤ h by exact_mod_cast hh]))
  have hwidth : (h : ℝ) ≤ gamma⁻¹ :=
    (Blocks.blockWidth_scale_bounds hgamma (hsmall.trans (hg032.trans (by norm_num))) hc1 h0 hh0).1
  have hW : eLpNorm W 64 P.toMeasure ≤ ENNReal.ofReal (C0 * (8 * Real.sqrt gamma)) := by
    have H := hb gamma hgamma hsmall P hP nu m h0 h ell (by omega) hh0h hwidth
      (by dsimp [ell]; omega) 0 64 (by norm_num)
    have hpow : ell - m - h0 = 0 := by dsimp [ell]; omega
    rw [hpow, zpow_zero, mul_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
      show Real.sqrt 64 = 8 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]; norm_num,
      ENNReal.ofReal_ofNat] at H
    exact H
  have hD := comparison_coefficientDifference_norm_le hP nu m h h0 ell hh0h hd hL hpsi hzero i hδ hδs
  have H := eLpNorm_mono_ae_real (p := 64) (g := fun j => A * W j) (Lp.aestronglyMeasurable D) hD
  have hmul : eLpNorm (fun j => A * W j) 64 P.toMeasure =
      ENNReal.ofReal A * eLpNorm W 64 P.toMeasure := by
    change eLpNorm (A • W) 64 P.toMeasure = _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hA]
  have hW' : ENNReal.ofReal A * eLpNorm W 64 P.toMeasure ≤
      ENNReal.ofReal A * ENNReal.ofReal (C0 * (8 * Real.sqrt gamma)) := by gcongr
  refine H.trans (hmul.le.trans (hW'.trans ?_))
  rw [← ENNReal.ofReal_mul hA]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [A, C, ell]
  rw [zpow_neg]
  have hmono : (1 + (L : ℝ)) * (d : ℝ) ^ 2 ≤ (1 + (L : ℝ)) * ((d : ℝ) ^ 2 + 1) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
  calc
    _ = ((1 + (L : ℝ)) * (d : ℝ) ^ 2) * (8 * C0 * Real.sqrt gamma * (3 ^ (m + h0))⁻¹) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right hmono
        (by positivity : 0 ≤ 8 * C0 * Real.sqrt gamma * (3 ^ (m + h0))⁻¹) using 1
      ring

end SpontaneousStochasticity.Compare
