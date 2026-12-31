module

public import SpontaneousStochasticity.Compare.Corrector
public import SpontaneousStochasticity.Contract.ComparisonLimit
public import SpontaneousStochasticity.Diffstat.Gradients
import SpontaneousStochasticity.Compare.ClassAdmission
import SpontaneousStochasticity.Compare.Radius

/-! # Mean flux of the comparison gradient in the normalization of the box equation -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Compare Grad Diffstat
open scoped ENNReal Matrix.Norms.Elementwise

/-- The probability-space mean of the comparison flux appearing in
the box identity is the annealed conductivity divided by the cutoff
diffusivity, times the imposed slope. -/
theorem omission_comparison_normalized_mean_flux {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h₀ : ℤ)
    (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hcont : Continuous ψ)
    (hψ : ∀ t ≥ 0, ψ t ∈ Set.Icc (0 : ℝ) 1) (hzero : ∀ t ≥ 1, ψ t = 0)
    (e : Vec d) {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ}
    (hκ : Blocks.IsStationarySkewField P κ ρ)
    (hEq : ∀ ω x, κ ω x = (effectiveDiffusivity P hP m ν : ℝ) •
      clippedUpperBlock P hP ν m h h₀ hd ψ ω x) :
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let K := clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero
    let Ft := comparisonCorrector hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
    let αt := stationaryFullGradient P e Ft
    let Φt := αt + shellBoundedCoefficientOperator K αt
    (∫ ω, Φt ω ∂P.toMeasure) =
      (σ⁻¹ * shellEffectiveConductivity (shellSkewCoeffLaw P σ hκ)) • HilbertVec.ofVec e := by
  intro σ K Ft αt Φt
  let Bt := clippedUpperBlock P hP ν m h h₀ hd ψ
  let op := shellBoundedCoefficientOperator K
  let G := fun ω => HilbertVec.ofVec e + Ft ω
  let Φ := shellSkewFlux σ κ G
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hA : (fun ω => σ • (1 : Mat d) + κ ω 0) =
      fun ω => σ • (1 : Mat d) + (σ * 1) • Bt ω 0 := by
    funext ω
    rw [hEq, mul_one]
  have hF : IsShellStationaryGradient P (fun ω => σ • (1 : Mat d) + κ ω 0) e Ft := by
    rw [hA]
    exact comparisonCorrector_isShellStationaryGradient hP ν m h h₀ hd hcont hψ hzero 1 (by simp) e
  have hbound (ω : ShellSequence d) (x : Vec d) : ‖κ ω x‖ ≤ σ * comparisonRadius hd := by
    rw [hEq, norm_smul, Real.norm_of_nonneg hσ.le]
    apply mul_le_mul_of_nonneg_left _ hσ.le
    have hc := clippedUpperBlock_frobenius_le hP ν m h h₀ hd hψ hzero ω x
    apply (Matrix.norm_le_iff (comparisonRadius_pos_of_dimension hd).le).2
    intro i j
    rw [Real.norm_eq_abs]
    exact (abs_entry_le_matrixOperatorNorm (Bt ω x) i j).trans
      ((matrixOperatorNorm_le_matrixFrobeniusNorm _).trans hc)
  have he : (Φt : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun ω => σ⁻¹ • Φ ω := by
    filter_upwards [Lp.coeFn_add αt (op αt), ae_shellBoundedCoefficientOperator_apply K αt,
      ae_clippedUpperBlockOperator hP ν m h h₀ hd hcont hψ hzero,
      ae_stationaryFullGradient_apply e Ft] with ω h₁ h₂ h₃ h₄
    change (αt + op αt : ShellGradientL2 P) ω = _
    rw [h₁, Pi.add_apply, h₂, h₃, h₄]
    have hop : shellSkewOperator κ ω = σ • shellSkewOperator Bt ω := by
      unfold shellSkewOperator
      rw [hEq]
      exact (matToHilbertOperator d).map_smul σ _
    change G ω + shellSkewOperator Bt ω (G ω) =
      σ⁻¹ • (σ • G ω + shellSkewOperator κ ω (G ω))
    rw [hop, smul_apply, ← smul_add, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  rw [integral_congr_ae he, integral_smul]
  change σ⁻¹ • shellStationaryMeanFlux P σ κ e Ft = _
  rw [Contract.contraction_comparison_meanFlux_eq hd hP hκ hσ hbound e Ft hF, smul_smul]

end SpontaneousStochasticity.Omit
