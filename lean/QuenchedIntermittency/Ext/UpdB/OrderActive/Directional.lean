module

public import QuenchedIntermittency.Frozen.Defs.strainProfile
public import AnomalousScaling.Fresh.Shell.Laws
import AnomalousScaling.Prelim.Shared.OrthogonalReflection
import QuenchedIntermittency.Ext.UpdB.Strain.Profile
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Basic

/-! # Directional exponential moments of the active matrix

Independence factors the exponential moment. Translation, scaling and
conjugation reduce each marginal to the zero-shell axial strain.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh
open scoped ENNReal

namespace QuenchedIntermittency.OrderActive

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem continuous_quadratic (u : Vec d) :
    Continuous (fun A : Mat d ↦ vecDot u (matVecMul A u)) := by
  change Continuous (fun A : Mat d ↦ u ⬝ᵥ (A *ᵥ u))
  simp only [dotProduct, mulVec]
  fun_prop

private theorem identDistrib_shell_quadratic (M : ABKModel d) (γ cstar : ℝ)
    (hc : 0 < cstar) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (x : Vec d) (k : ℤ) (u : Vec d) (hu : vecNorm u = 1) :
    IdentDistrib (fun ω : ℤ → ShellField d ↦ vecDot u (matVecMul (oneShellStationary x (ω k)) u))
      (fun j ↦ (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) * axialStrain cstar hc j)
      M.P.toMeasure (ShellField.zeroShellLaw M.P).toMeasure := by
  let e : Vec d := Pi.single 0 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hu' : u ⬝ᵥ u = 1 := by
    change vecNormSq u = _
    rw [← vecNorm_sq_eq_vecNormSq, hu, one_pow]
  obtain ⟨R, hR⟩ := exists_orthogonalGroup_mulVec_eq e u (he.trans hu'.symm)
  let μ := M.P.toMeasure
  let A (ω : ℤ → ShellField d) := oneShellStationary 0 (ω k)
  let B (ω : ℤ → ShellField d) := (3 : ℝ) ^ (γ * (k : ℝ)) • oneShellStationary 0 (ω 0)
  have hA : Measurable A := measurable_oneShellStationary_eval 0 k
  have hB : Measurable B := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    exact ((measurable_oneShellStationary_apply 0 i j).comp (measurable_pi_apply 0)).const_mul _
  have hor : (R.1)ᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := orthogonal_transpose_mem R.2
  have hconj : Measurable (fun ω ↦ R.1ᵀ * A ω * R.1) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable.comp hA
  have htrans : IdentDistrib (fun ω ↦ oneShellStationary x (ω k)) A μ μ :=
    ⟨(measurable_oneShellStationary_eval x k).aemeasurable, hA.aemeasurable,
      map_oneShellStationary_translate M hRot k x⟩
  have hrot : IdentDistrib A (fun ω ↦ R.1ᵀ * A ω * R.1) μ μ :=
    ⟨hA.aemeasurable, hconj.aemeasurable, by
      simpa only [matTranspose, transpose_transpose] using
        map_oneShellStationary_conj M γ cstar hM hRot k hor⟩
  have hscale : IdentDistrib A B μ μ :=
    ⟨hA.aemeasurable, hB.aemeasurable, map_oneShellStationary_scale M γ cstar hM k⟩
  have heq (C : Mat d) : e ⬝ᵥ ((R.1ᵀ * C * R.1) *ᵥ e) = u ⬝ᵥ (C *ᵥ u) := by
    rw [← mulVec_mulVec, hR, ← mulVec_mulVec, dotProduct_transpose_mulVec, hR, dotProduct_comm]
  have hm := (hrot.comp (continuous_quadratic e).measurable).symm
  have hm' : IdentDistrib (fun ω ↦ vecDot u (matVecMul (A ω) u))
      (fun ω ↦ vecDot e (matVecMul (A ω) e)) μ μ := by
    convert hm using 1
    · exact funext fun ω ↦ (heq (A ω)).symm
    · rfl
  have hc' : Real.sqrt cstar * cstar ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc]
    norm_num
  have hlast (ω : ℤ → ShellField d) : vecDot e (matVecMul (B ω) e) =
      (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) * axialStrain cstar hc (ω 0) := by
    change e ⬝ᵥ ((B ω) *ᵥ e) = _
    simp only [e, single_dotProduct, one_mul, mulVec_single_one, col_apply, B, Matrix.smul_apply,
      smul_eq_mul, axialStrain]
    calc
      _ = (Real.sqrt cstar * cstar ^ (-(1 / 2 : ℝ))) *
          ((3 : ℝ) ^ (γ * (k : ℝ)) * oneShellStationary 0 (ω 0) 0 0) := by rw [hc', one_mul]
      _ = _ := by ring
  refine (htrans.comp (continuous_quadratic u).measurable).trans (hm'.trans
    ((hscale.comp (continuous_quadratic e).measurable).trans ?_))
  rw [show (fun A : Mat d ↦ vecDot e (matVecMul A e)) ∘ B = _ from funext hlast]
  let g (j : ShellField d) := (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))) * axialStrain cstar hc j
  have hg : Measurable g := (measurable_axialStrain cstar hc).const_mul _
  refine ⟨(hg.comp (measurable_pi_apply 0)).aemeasurable, hg.aemeasurable, ?_⟩
  exact (Measure.map_map hg (measurable_pi_apply 0)).symm

/-- The directional exponential moment of a weighted block is the product
of the profile factors at the corresponding shell amplitudes. -/
theorem lintegral_exp_activeMatrix_quadratic (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    (hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P))
    (I : Finset ℤ) (a : ℤ → ℝ) (x u : Vec d) (hu : vecNorm u = 1) (t : ℝ) :
    (∫⁻ ω : ℤ → ShellField d, ENNReal.ofReal (Real.exp (t *
      vecDot u (matVecMul (∑ k ∈ I, a k • oneShellStationary x (ω k)) u))) ∂M.P.toMeasure) =
      ∏ k ∈ I, ENNReal.ofReal ((3 : ℝ) ^
        strainProfile cstar _ hρ (t * a k * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ))))) := by
  classical
  let μ := M.P.toMeasure
  let ρ := ShellField.zeroShellLaw M.P
  let g (k : ℤ) (j : ShellField d) := ENNReal.ofReal (Real.exp
    (t * a k * vecDot u (matVecMul (oneShellStationary x j) u)))
  have hg (k : ℤ) : Measurable (g k) := by
    have hm : Measurable (oneShellStationary x) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_oneShellStationary_apply x i j
    exact ((((continuous_quadratic u).measurable.comp hm).const_mul _).exp).ennreal_ofReal
  let X (k : ℤ) (ω : ℤ → ShellField d) := g k (ω k)
  have hX (k : ℤ) : Measurable (X k) := (hg k).comp (measurable_pi_apply k)
  have hind : iIndepFun X μ := M.shellPrefix.independent.comp g hg
  have hpt (ω : ℤ → ShellField d) :
      t * vecDot u (matVecMul (∑ k ∈ I, a k • oneShellStationary x (ω k)) u) =
        ∑ k ∈ I, t * a k * vecDot u (matVecMul (oneShellStationary x (ω k)) u) := by
    change t * (u ⬝ᵥ ((∑ k ∈ I, a k • oneShellStationary x (ω k)) *ᵥ u)) = _
    simp only [sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
    rfl
  simp_rw [hpt, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  rw [show (fun ω ↦ ∏ k ∈ I, ENNReal.ofReal (Real.exp
    (t * a k * vecDot u (matVecMul (oneShellStationary x (ω k)) u)))) =
    (fun ω ↦ ∏ k ∈ I, X k ω) from rfl, lintegral_prod_eq_prod_lintegral_of_indepFun I X hind hX]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  let z := t * a k * (Real.sqrt cstar * (3 : ℝ) ^ (γ * (k : ℝ)))
  have idist := (identDistrib_shell_quadratic M γ cstar hρ.1.1 hM hRot x k u hu).comp
    ((measurable_id.const_mul (t * a k)).exp.ennreal_ofReal)
  have hint := axialStrain_exp_integrable cstar ρ hρ z
  have hpos : 0 < ∫ j, Real.exp (z * axialStrain cstar hρ.1.1 j) ∂ρ.toMeasure :=
    ProbabilityTheory.mgf_pos hint
  change (∫⁻ ω, X k ω ∂μ) = ENNReal.ofReal ((3 : ℝ) ^ strainProfile cstar ρ hρ z)
  rw [show (∫⁻ ω, X k ω ∂μ) = ∫⁻ j, ENNReal.ofReal
      (Real.exp (z * axialStrain cstar hρ.1.1 j)) ∂ρ.toMeasure by
    simpa only [X, g, z, Function.comp_apply, id_eq, mul_assoc] using idist.lintegral_eq]
  rw [strainProfile, Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num) hpos,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]

end QuenchedIntermittency.OrderActive
