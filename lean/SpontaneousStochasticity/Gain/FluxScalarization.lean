module

public import SpontaneousStochasticity.Gain.FluxCovariance
import Homogenization.Probability.OriginCubeSymmetry
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith

/-! # Scalarization of the stationary mean-flux map -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
  {B : ShellSequence d → Vec d → Mat d} {ρ : ℝ}

/-- The linear map from a loading vector to its constant random vector. -/
private noncomputable def comparison_loading_map (P : ProbabilityMeasure (ShellSequence d)) :
    Vec d →L[ℝ] ComparisonL2 P :=
  (Lp.constL 2 P.toMeasure ℝ).comp (HilbertVec.ofVecL d)

private noncomputable def comparison_correction_map
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (t : ℝ) :
    Vec d →L[ℝ] ComparisonL2 P :=
  -((comparisonPot P).subtypeL.comp ((comparisonResolvent (comparisonCompression M) t).comp
    ((comparisonPot P).orthogonalProjectionOnto.comp (M.comp (comparison_loading_map P)))))

private theorem comparison_correction_map_apply
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (t : ℝ) (e : Vec d) :
    comparison_correction_map M t e =
      ((-comparisonResolvent (comparisonCompression M) t (comparisonForcing M e) :
        comparisonPot P) : ComparisonL2 P) := by
  rfl

private noncomputable def comparison_flux_l2_map
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (s σ : ℝ) :
    Vec d →L[ℝ] ComparisonL2 P :=
  let G := comparison_loading_map P + comparison_correction_map M (s / σ)
  s • G + σ • M.comp G

private noncomputable def comparison_flux_map
    (M : ComparisonL2 P →L[ℝ] ComparisonL2 P) (s σ : ℝ) :
    Vec d →ₗ[ℝ] HilbertVec d where
  toFun e := ∫ ω, comparison_flux_l2_map M s σ e ω ∂P.toMeasure
  map_add' e f := by
    let J := comparison_flux_l2_map M s σ
    change (∫ ω, J (e + f) ω ∂P.toMeasure) =
      (∫ ω, J e ω ∂P.toMeasure) + ∫ ω, J f ω ∂P.toMeasure
    rw [map_add, integral_congr_ae (Lp.coeFn_add (J e) (J f))]
    exact integral_add ((Lp.memLp (J e)).integrable (by norm_num))
      ((Lp.memLp (J f)).integrable (by norm_num))
  map_smul' a e := by
    let J := comparison_flux_l2_map M s σ
    change (∫ ω, J (a • e) ω ∂P.toMeasure) = a • ∫ ω, J e ω ∂P.toMeasure
    rw [map_smul, integral_congr_ae (Lp.coeFn_smul a (J e))]
    exact integral_smul a _

private theorem comparison_flux_map_apply (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) (e : Vec d) (F : ComparisonL2 P)
    (hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F) :
    comparison_flux_map (comparisonMultiplication (P := P) hB hρ hbound) s σ e =
      Grad.shellStationaryMeanFlux P s (fun ω x => σ • B ω x) e F := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  have he : F = comparison_correction_map M (s / σ) e := by
    rw [comparison_correction_map_apply]
    exact (comparison_stationary_resolvent hP hB hρ hbound hskew hs hσ e F).mp hF
  rw [he]
  exact integral_congr_ae (comparison_flux_ae hB hρ hbound s σ e
    (comparison_correction_map M (s / σ) e))

private theorem comparison_linear_signed_scalar (hd : 0 < d)
    (L : Vec d →ₗ[ℝ] HilbertVec d)
    (hL : ∀ R : Mat d, IsSignedPermutationMatrix R →
      ∀ e : Vec d, L (matVecMul R e) = matToHilbertOperator d R (L e)) :
    ∃ a : ℝ, ∀ e : Vec d, L e = a • HilbertVec.ofVec e := by
  let i₀ : Fin d := ⟨0, hd⟩
  let a := L (basisVec i₀) i₀
  have hzero (i j : Fin d) (hij : i ≠ j) : L (basisVec i) j = 0 := by
    have hr : matVecMul (signFlipMatrix j) (basisVec i) = basisVec i := by
      ext k
      rw [matVecMul_signFlipMatrix_apply]
      by_cases h : k = j
      · subst k
        simp [basisVec, hij.symm]
      · simp [h]
    have he := hL (signFlipMatrix j) (isSignedPermutationMatrix_signFlipMatrix j) (basisVec i)
    rw [hr] at he
    have he' := congrArg (fun x : HilbertVec d => x j) he
    change L (basisVec i) j = matVecMul (signFlipMatrix j) (L (basisVec i)).toVec j at he'
    rw [matVecMul_signFlipMatrix_apply, ite_eq_left rfl, neg_one_mul] at he'
    change L (basisVec i) j = -(L (basisVec i) j) at he'
    linarith only [he']
  have hdiag (i : Fin d) : L (basisVec i) i = a := by
    have hr : matVecMul (Matrix.swap ℝ i₀ i) (basisVec i₀) = basisVec i := by
      rw [matVecMul_swap_eq_comp]
      ext k
      have hk : Equiv.swap i₀ i k = i₀ ↔ k = i := by
        rw [← Equiv.apply_eq_iff_eq (Equiv.swap i₀ i), Equiv.swap_apply_self,
          Equiv.swap_apply_left]
      simp only [Function.comp_apply, basisVec, Pi.single_apply, hk]
    have he := hL (Matrix.swap ℝ i₀ i) (isSignedPermutationMatrix_swap i₀ i) (basisVec i₀)
    rw [hr] at he
    have he' := congrArg (fun x : HilbertVec d => x i) he
    change L (basisVec i) i = matVecMul (Matrix.swap ℝ i₀ i) (L (basisVec i₀)).toVec i at he'
    rw [matVecMul_swap_eq_comp, Function.comp_apply, Equiv.swap_apply_right] at he'
    exact he'
  have hb (i : Fin d) : L (basisVec i) = a • HilbertVec.ofVec (basisVec i) := by
    apply HilbertVec.ext
    intro j
    by_cases h : i = j
    · subst j
      simpa [basisVec, Pi.single_apply] using hdiag i
    · rw [hzero i j h]
      have hji : j ≠ i := Ne.symm h
      simp [basisVec, hji]
  refine ⟨a, fun e => ?_⟩
  have he : ∑ i, e i • basisVec i = e := by
    ext j
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  rw [← he, map_sum]
  change ∑ i, L (e i • basisVec i) = a • (HilbertVec.ofVecL d) (∑ i, e i • basisVec i)
  simp_rw [map_sum, map_smul, hb, Finset.smul_sum, smul_comm a]
  rfl

/-- Every stationary gradient of the signed-permutation-equivariant
coefficient has scalar mean flux. -/
theorem comparison_stationary_flux_scalar (hP : ShellLaw d gamma cstar P)
    (hB : StronglyMeasurable (Grad.shellSkewOperator B)) (hρ : 0 ≤ ρ)
    (hbound : ∀ ω, ‖Grad.shellSkewOperator B ω‖ ≤ ρ)
    (hskew : ∀ ω x, (B ω x).transpose = -B ω x)
    (hrot : ∀ (R : Mat d) (hR : IsSignedPermutationMatrix R) ω,
      B (comparisonRotateSample R hR ω) 0 = R.transpose * B ω 0 * R)
    {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    ∃ a : ℝ, ∀ (e : Vec d) (F : ComparisonL2 P),
      Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F →
      Grad.shellStationaryMeanFlux P s (fun ω x => σ • B ω x) e F =
        a • HilbertVec.ofVec e := by
  let M := comparisonMultiplication (P := P) hB hρ hbound
  let L := comparison_flux_map M s σ
  have hd : 0 < d := by
    obtain ⟨h, _, _, _, _, _⟩ := hP
    exact zero_lt_two.trans_le h.dimension
  have heq : ∀ (R : Mat d), IsSignedPermutationMatrix R →
      ∀ e : Vec d, L (matVecMul R e) = matToHilbertOperator d R (L e) := by
    intro R hR e
    let F := comparison_correction_map M (s / σ) e
    have hF : Grad.IsShellStationaryGradient P (fun ω => s • (1 : Mat d) + σ • B ω 0) e F :=
      (comparison_stationary_resolvent hP hB hρ hbound hskew hs hσ e F).mpr
        (comparison_correction_map_apply M (s / σ) e)
    obtain ⟨hF', hflux⟩ := comparison_stationary_flux_rotate hP hB hρ hbound R hR
      (hrot R hR) s σ e F hF
    exact (comparison_flux_map_apply hP hB hρ hbound hskew hs hσ _ _ hF').trans
      (hflux.trans (congrArg (matToHilbertOperator d R)
        (comparison_flux_map_apply hP hB hρ hbound hskew hs hσ e F hF).symm))
  obtain ⟨a, ha⟩ := comparison_linear_signed_scalar hd L heq
  exact ⟨a, fun e F hF =>
    (comparison_flux_map_apply hP hB hρ hbound hskew hs hσ e F hF).symm.trans (ha e)⟩

end SpontaneousStochasticity.Gain
