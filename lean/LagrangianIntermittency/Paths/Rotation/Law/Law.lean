module

public import LagrangianIntermittency.Paths.Rotation.Law.Fdd
public import LagrangianIntermittency.Paths.Rotation.Sandwich.Limit
public import LagrangianIntermittency.Paths.Rotation.Stream
public import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import SpontaneousStochasticity.Viscous.Tests.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The path law of the rotated diffusion (*Lagrangian intermittency*, Lemma 7.2, 07:13–21)

Two strong Markov path families whose one-time Laplace functionals agree up to `Rᵗ` have equal
laws up to `Rᵗ` (`lirotB2_eq_map_of_pathTest`): the finite-dimensional distributions agree
(`Fdd.lean`), hence all path tests with positive integer discounts, which separate laws (SS).
Bound to the cutoff diffusion, this is the conclusion of Lemma 7.2: `Rᵗ ∘ X` under `𝖯^x_ω` has the law
`𝖯^{Rᵗ x}_{ω^R}` (`cutoffDiffusion_rotation`, for every `ω`).

Adapted from the SpontaneousStochasticity library: `Pathtest/Laplace.lean` (`pathTest_integral_prod`).
-/

public section

open MeasureTheory Homogenization MarkovProcess MarkovProcess.Semigroup SpontaneousStochasticity
  SpontaneousStochasticity.Viscous Pathtest Set AnomalousScaling Algsuperdiff.Frozen.Assumptions
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Paths

variable {d : ℕ}

/-- A path test is the Laplace transform in the gaps of the expected product of observations. -/
theorem lirotB2_pathTest_integral_prod (Q : PathLaw d) {k : ℕ}
    (lam : Fin k → ℝ) (hlam : ∀ i, 0 < lam i) (f : Fin k → Vec d →ᵇ ℝ) :
    (∫ w, pathTest lam f w ∂Q.toMeasure) =
      ∫ s in Ici 0, pathTestWeight lam s * ∫ w, pathTestProduct f w s ∂Q.toMeasure := by
  let μ : Measure (Fin k → ℝ) := volume.restrict (Ici 0)
  let W := pathTestWeight lam
  let M := ∏ i, ‖f i‖
  let F (p : ContinuousPath (Vec d) × (Fin k → ℝ)) := W p.2 * pathTestProduct f p.1 p.2
  have hW : Integrable W μ := integrableOn_pathTestWeight lam hlam
  have hF : Integrable F (Q.toMeasure.prod μ) := by
    refine ((integrable_const (μ := Q.toMeasure) M).mul_prod hW).mono'
      (((continuous_pathTestWeight lam).comp continuous_snd).mul
        (continuous_pathTestProduct f)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      change ‖W p.2 * pathTestProduct f p.1 p.2‖ ≤ M * W p.2
      have hw : 0 ≤ W p.2 := (Real.exp_pos _).le
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw, mul_comm M]
      exact mul_le_mul_of_nonneg_left (norm_pathTestProduct_le f p.1 p.2) hw
  change (∫ w, (∫ s, F (w, s) ∂μ) ∂Q.toMeasure) = _
  rw [← integral_prod F hF, integral_prod_symm F hF]
  simp_rw [F, integral_const_mul]
  rfl

/-- **B2.1.** Two strong Markov path families whose one-time Laplace functionals agree up to the
rotation `Rᵗ` of the data (`hres`, the output of B1.4) are related by `L' y = (L (R y)).map (Rᵗ ∘ ·)`. -/
theorem lirotB2_eq_map_of_pathTest {L L' : Vec d → PathLaw d} {K K' : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (hM' : IsStrongMarkovPathFamily L' K')
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hres : ∀ (lam : PositiveShift) (g : Vec d →ᵇ ℝ) (y : Vec d),
      ∫ w, pathTest ![(lam : ℝ)] ![g] w ∂(L' y).toMeasure =
        ∫ w, pathTest ![(lam : ℝ)] ![g.compContinuous (rotVecMap R)] w
          ∂(L (matVecMul R y)).toMeasure)
    (y : Vec d) :
    L' y = (L (matVecMul R y)).map (rotPath R) := by
  refine pathLaw_ext_of_positiveIntegralDiscountTests fun k n f => ?_
  simp only [viscousPathTest_univ]
  have hpos (i : Fin k) : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
  rw [lirotB2_pathTest_integral_prod _ _ hpos, lirotB2_pathTest_integral_prod _ _ hpos]
  refine setIntegral_congr_fun measurableSet_Ici fun s hs => ?_
  congr 1
  have hc : Continuous (fun w : ContinuousPath (Vec d) => pathTestProduct f w s) :=
    (continuous_pathTestProduct f).comp (continuous_id.prodMk continuous_const)
  rw [lirotB2_fdd hR hM hM' (fun y t => lirotB2_marginal hres y t) k f s hs y,
    ProbabilityMeasure.toMeasure_map, integral_map (measurable_rotPath R).aemeasurable
      hc.aestronglyMeasurable]
  rfl

/-- Rotating the sample twice, by `R` and then by `Rᵗ`, gives the sample back. -/
theorem lirotB2_envPull_zero_envPull_zero {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) : envPull (matTranspose R) 0 (envPull R 0 ω) = ω := by
  funext n
  refine ShellField.ext fun x => ?_
  have hR' : matTranspose (matTranspose R) = R := Matrix.transpose_transpose R
  rw [envPull_zero_apply, envPull_zero_apply, hR', matVecMul_matVecMul_transpose hR]
  calc _ = (R * matTranspose R) * ω n x * (R * matTranspose R) := by
        simp only [Matrix.mul_assoc]
    _ = ω n x := by rw [orthogonal_mul_transpose hR, Matrix.one_mul, Matrix.mul_one]

/-- **Lemma 7.2 (07:13–21): the path law of the rotated diffusion, for every sample.** The law of `Rᵗ ∘ X`
under `𝖯^x_ω` (cutoff `m`, viscosity `ν`) is `𝖯^{Rᵗ x}_{ω^R}`, `ω^R = envPull R 0 ω`. -/
theorem cutoffDiffusion_rotation (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (ω : ℤ → ShellField d) (x : Vec d) :
    (cutoffDiffusion hd hγ ν m ω x).map (rotPath R) =
      cutoffDiffusion hd hγ ν m (envPull R 0 ω) (matVecMul (matTranspose R) x) := by
  have : NeZero d := ⟨by omega⟩
  by_cases hω : ω ∈ OmegaReg d γ
  · have hω' := envPull_zero_mem_omegaReg hω hR
    obtain ⟨hL, -⟩ := (cutoffDiffusion_spec hd hγ ν m ω).1 hω
    obtain ⟨hL', -⟩ := (cutoffDiffusion_spec hd hγ ν m (envPull R 0 ω)).1 hω'
    obtain ⟨K, hK⟩ := hL.1
    obtain ⟨K', hK'⟩ := hL'.1
    have h := lirotB2_eq_map_of_pathTest hK hK' hR
      (fun lam g y => lirotB1_pathTest_rotation hd hγ ν hR
        (anchoredStream_truncateShells_envPull_zero hγ m hω hR) hL hL' lam g y)
      (matVecMul (matTranspose R) x)
    rw [matVecMul_matVecMul_transpose hR] at h
    exact h.symm
  · have hω' : envPull R 0 ω ∉ OmegaReg d γ := fun h => hω (by
      simpa only [lirotB2_envPull_zero_envPull_zero hR] using
        envPull_zero_mem_omegaReg h (orthogonal_transpose_mem hR))
    rw [((cutoffDiffusion_spec hd hγ ν m ω).2 hω x), ((cutoffDiffusion_spec hd hγ ν m _).2 hω' _)]
    refine Subtype.ext ?_
    change Measure.map (rotPath R) (Measure.dirac _) = Measure.dirac _
    rw [Measure.map_dirac' (measurable_rotPath R)]
    rfl

end LagrangianIntermittency.Paths
