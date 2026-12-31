module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.PathMoments.Occupation.Weight
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Inviscid.Bridge.Cutoff
import IntermittentField.Inviscid.Cell.Cover
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Process.Quadratic.SquareMartingale

/-!
# The reversed occupation time (`sections/08-two.tex:7–21`)

For `ω ∈ Ω_♮` and `f = 2ν |∇u_m[ξ]|²`:

* `e.two.duality`: `∫_V 𝔼^x_ω[A_t] dx = ∫_{□_m} f(x) 𝔼^x_{−ω}[∫_0^{t∧T} 1_V(X_s) ds] dx`;
* `S^L_2(m,n;ξ,ω) = D^L_2(m,n;ξ,ω)`, and both are equal to
  `(τ_n / |□_{m−2}|) ∫_{□_m} f w` with `w ∈ [0,1]` (`e.two.occupation`);
* hence `S^L_2(m,n;ξ) = D^L_2(m,n;ξ)`.

None of these uses `m ≥ n + 2` or `|ξ| = 1`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity
  AnomalousScaling DivergenceFormProcess.Form Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

/-- The dissipation density `f = 2ν |∇u_m[ξ]|²` of 08:7, with AZ's `solutionGrad` as the
representative of the gradient. -/
@[expose] noncomputable def ljtwo_density (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (x : Vec d) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ENNReal.ofReal (2 * M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m)
    (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
    ξ 0 x))

/-- The density `f` is Borel in the space variable. -/
theorem measurable_ljtwo_density (M : ABKModel d) (m : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : Measurable (ljtwo_density M m ξ ω) := by
  have := neZero_of_model M
  have hg : Measurable (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) :=
    measurable_const.add (Lp.stronglyMeasurable _).measurable
  unfold ljtwo_density vecNormSq vecDot
  fun_prop

/-- **The reversed occupation time** (`e.two.duality`): for `ω ∈ Ω_♮`, a Borel `V ⊆ □_m` and
`t ≥ 0`, the integral over `V` of the mean dissipation `𝔼^x_ω[A_t]` is the integral over `□_m` of
`f(x)` times the expected time which the particle of the reversed field started at `x` spends in
`V` before `t ∧ T(□_m)`. -/
theorem ljtwo_duality (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d) (m : ℤ)
    (ξ : Vec d) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {V : Set (Vec d)}
    (hV : MeasurableSet V) (hVm : V ⊆ cube 0 m) (t : ℝ≥0) :
    haveI : NeZero d := ⟨by omega⟩
    ∫⁻ x in V, ∫⁻ p, pathDissipation (cube 0 m) M.nu (solutionGrad (cube 0 m) (cube_isDomain 0 m)
          (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0) t p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure =
      ∫⁻ x in cube 0 m, ljtwo_density M m ξ ω x *
        ∫⁻ p, (∫⁻ s in Ico (0 : ℝ) (stoppedTime (cube 0 m) t p), V.indicator 1 (p s.toNNReal))
          ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure := by
  have : NeZero d := ⟨by omega⟩
  have hQ : cube (0 : Vec d) m = openCube 0 ((3 : ℝ) ^ m) :=
    IntermittentField.ivcell_cube_eq_openCube 0 m
  have h := Process.ljdual_occupation hd hγ M m hω 0 (show (0 : ℝ) < 3 ^ m by positivity)
    (ljtwo_density M m ξ ω) (V.indicator 1) (measurable_ljtwo_density M m ξ ω)
    (measurable_one.indicator hV) t
  simp only [← hQ] at h
  refine Eq.trans ?_ h
  have hrestr : (volume.restrict (cube (0 : Vec d) m)).restrict V = volume.restrict V := by
    rw [Measure.restrict_restrict hV, inter_eq_left.2 hVm]
  rw [← hrestr, ← lintegral_indicator hV]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ V
  · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, one_mul]
    rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

/-- **`S^L_2(m,n;ξ,ω) = D^L_2(m,n;ξ,ω)`** for every `ω ∈ Ω_♮` (08:15). -/
theorem ljtwo_quenched_eq (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (m n : ℤ) (ξ : Vec d) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    quenchedLagStructureFn M hd hγ 2 m n ξ ω = quenchedLagDissipationFn M hd hγ 2 m n ξ ω := by
  have : NeZero d := ⟨by omega⟩
  unfold quenchedLagStructureFn quenchedLagDissipationFn startAverage
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (compare_cube_mono 0 (show m - 2 ≤ m by omega))
    (Process.ljmartB_square_martingale hd hγ M m hω ξ)] with x hx
  simpa only [Real.rpow_two, sq_abs, div_self (two_ne_zero' ℝ), ENNReal.rpow_one]
    using hx.2.2 (diffusiveTime M n).toNNReal

/-- **The occupation formula** (`e.two.occupation`): for `ω ∈ Ω_♮`,
`D^L_2(m,n;ξ,ω) = (τ_n / |□_{m−2}|) ∫_{□_m} f w`, where `w` is the normalized occupation time of
`□_{m−2}` before `τ_n ∧ T(□_m)` for the reversed field (`ljtwo_weight_le_one`: `w ∈ [0,1]`). -/
theorem ljtwo_quenched_eq_occupation (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) (ξ : Vec d) {ω : ℤ → ShellField d}
    (hω : ω ∈ OmegaReg d γ) :
    quenchedLagDissipationFn M hd hγ 2 m n ξ ω =
      ENNReal.ofReal (diffusiveTime M n) / volume (cube (0 : Vec d) (m - 2)) *
        ∫⁻ x in cube 0 m, ljtwo_density M m ξ ω x *
          ljtwo_weight
            (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω))
            (cube 0 m) (cube 0 (m - 2)) (diffusiveTime M n).toNNReal x := by
  have : NeZero d := ⟨by omega⟩
  have ht : (diffusiveTime M n).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (div_pos (zpow_pos three_pos _) (Annealed.sigmaBar M n).2)).ne'
  unfold quenchedLagDissipationFn startAverage
  simp only [div_self (two_ne_zero' ℝ), ENNReal.rpow_one]
  rw [ljtwo_duality hd hγ M m ξ hω (V := cube 0 (m - 2)) (AnomalousScaling.measurableSet_cube _ _)
    (compare_cube_mono 0 (by omega)), ENNReal.div_eq_inv_mul, mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [mul_left_comm, ← ljtwo_mul_weight _ _ _ ht]
  rfl

/-- **`S^L_2(m,n;ξ) = D^L_2(m,n;ξ)`** (08:21), since `P[Ω_♮] = 1`. -/
theorem ljtwo_lagStructureFn_eq (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (hc : 0 < cstar) (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) (ξ : Vec d) :
    lagStructureFn M hd hγ 2 m n ξ = lagDissipationFn M hd hγ 2 m n ξ := by
  have h := IntermittentField.ivbridge_regEvent_properties M hM hc
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ OmegaReg d γ := by
    rw [← hM.1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  exact lintegral_congr_ae (hae.mono fun ω hω ↦ ljtwo_quenched_eq M hd hγ m n ξ hω)

end LagrangianIntermittency.PathMoments
