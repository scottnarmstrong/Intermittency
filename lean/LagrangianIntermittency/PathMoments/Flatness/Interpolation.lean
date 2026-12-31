module

public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import AnomalousScaling.Frozen.Defs.IsShellModel

import IntermittentField.Exponents.Dimension.Sphere
import LagrangianIntermittency.PathMoments.LowerCell.Theta
import LagrangianIntermittency.Paths.Measurable.Observables
import LagrangianIntermittency.Paths.Measurable.Path
import LagrangianIntermittency.Paths.Measurable.Solution

/-! # Interpolation of the moments along the path

Hölder's inequality for the probability measure under which the shells, the slope, the starting
point and the path are drawn: `p ↦ S^L_p(m,n)` is log-convex (`sections/09-path.tex:176-178`). It
gives both the Jensen step `F^L_p ≥ 1` and the interpolation in `e.E.near2`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathMoments

variable {d : ℕ}

private theorem ljflat_lintegral_interp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {f g k : Ω → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hk : AEMeasurable k μ) (h : ∀ ω, f ω ≤ g ω ^ (1 - θ) * k ω ^ θ) :
    ∫⁻ ω, f ω ∂μ ≤ (∫⁻ ω, g ω ∂μ) ^ (1 - θ) * (∫⁻ ω, k ω ∂μ) ^ θ :=
  (lintegral_mono h).trans
    (ENNReal.lintegral_mul_norm_pow_le hg hk (sub_nonneg.2 h1) h0 (sub_add_cancel 1 θ))

private theorem ljflat_ofReal_rpow_interp {x a b θ : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ENNReal.ofReal (x ^ ((1 - θ) * a + θ * b)) =
      ENNReal.ofReal (x ^ a) ^ (1 - θ) * ENNReal.ofReal (x ^ b) ^ θ := by
  have h1' : 0 ≤ 1 - θ := sub_nonneg.2 h1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) h1',
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hx _) h0,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hx _) _), ← Real.rpow_mul hx,
    ← Real.rpow_mul hx, mul_comm a, mul_comm b,
    Real.rpow_add_of_nonneg hx (mul_nonneg h1' ha) (mul_nonneg h0 hb)]

/-- `S^L_0(m,n) = 1`: the underlying measure is a probability measure. -/
theorem ljflat_lagStructureFnAvg_zero (M : ABKModel d) (hd : 2 ≤ d) {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (m n : ℤ) : lagStructureFnAvg M hd hγ 0 m n = 1 := by
  have : IsProbabilityMeasure (sphereProb d) :=
    Dimension.isProbabilityMeasure_sphereProb (by omega)
  have := ljlowA_isProbabilityMeasure_cube (0 : Vec d) (m - 2)
  have h : ∀ ξ ω, quenchedLagStructureFn M hd hγ 0 m n ξ ω = 1 := fun ξ ω ↦ by
    simp only [quenchedLagStructureFn, startAverage, Real.rpow_zero, ENNReal.ofReal_one,
      lintegral_one, measure_univ]
    exact measure_univ (μ := (volume (cube (0 : Vec d) (m - 2)))⁻¹ •
      volume.restrict (cube (0 : Vec d) (m - 2)))
  simp only [lagStructureFnAvg, lagStructureFn, h, lintegral_one, measure_univ]

/-- The path increment is a measurable function of the path. -/
private theorem ljflat_measurable_increment [NeZero d] (M : ABKModel d) (m n : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) (q : ℝ) :
    Measurable fun w : ContinuousPath (Vec d) ↦ ENNReal.ofReal
      (|pathIncrement (cube 0 m) (continuousSolution M m ξ ω) (diffusiveTime M n).toNNReal w| ^
        q) := by
  have hu := (Paths.isContinuousRep_continuousSolution M m ξ ω).1
  have hP : Measurable (pathIncrement (cube 0 m) (continuousSolution M m ξ ω)
      (diffusiveTime M n).toNNReal) :=
    (hu.measurable.comp (Paths.measurable_eval_stoppedTime (cube_isDomain (0 : Vec d) m).1
      _)).sub (hu.measurable.comp (ContinuousPath.measurable_coordinateProcess 0))
  exact ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hP).pow_const q)

/-- The interpolation in one environment and at one slope. -/
private theorem ljflat_quenched_interp (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ)
    (e : Vec d) (ω : ℤ → ShellField d) {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    quenchedLagStructureFn M hd hγ ((1 - θ) * a + θ * b) m n e ω ≤
      quenchedLagStructureFn M hd hγ a m n e ω ^ (1 - θ) *
        quenchedLagStructureFn M hd hγ b m n e ω ^ θ := by
  have : NeZero d := ⟨by omega⟩
  set μ : Measure (Vec d) := (volume (cube (0 : Vec d) (m - 2)))⁻¹ •
    volume.restrict (cube (0 : Vec d) (m - 2)) with hμ
  set F : ℝ → Vec d → ℝ≥0∞ := fun q x ↦ ∫⁻ w, ENNReal.ofReal
      (|pathIncrement (cube 0 m) (continuousSolution M m e ω) (diffusiveTime M n).toNNReal w| ^ q)
      ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure with hF
  have hq : ∀ q : ℝ, quenchedLagStructureFn M hd hγ q m n e ω = ∫⁻ x, F q x ∂μ := fun q ↦ by
    rw [hμ, lintegral_smul_measure]
    rfl
  have hX : ∀ q : ℝ, Measurable (F q) := fun q ↦
    (Paths.measurable_lintegral_pathIncrement M hM hc hd hγ ⟨M.nu, M.nu_pos⟩ m
      (diffusiveTime M n).toNNReal q).comp (f := fun x : Vec d ↦ (ω, e, x))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  rw [hq, hq, hq]
  refine ljflat_lintegral_interp h0 h1 (hX a).aemeasurable (hX b).aemeasurable fun x ↦ ?_
  exact ljflat_lintegral_interp h0 h1 (ljflat_measurable_increment M m n e ω a).aemeasurable
    (ljflat_measurable_increment M m n e ω b).aemeasurable
    fun w ↦ (ljflat_ofReal_rpow_interp (abs_nonneg _) ha hb h0 h1).le

/-- Hölder interpolation: `S^L_{(1−θ)a+θb} ≤ (S^L_a)^{1−θ} (S^L_b)^θ`. -/
theorem ljflat_lagStructureFnAvg_interp (M : ABKModel d) (hd : 2 ≤ d) {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ 1 / 32) (hM : IsShellModel M γ cstar) (hc : 0 < cstar) (m n : ℤ)
    {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    lagStructureFnAvg M hd hγ ((1 - θ) * a + θ * b) m n ≤
      lagStructureFnAvg M hd hγ a m n ^ (1 - θ) * lagStructureFnAvg M hd hγ b m n ^ θ := by
  have : NeZero d := ⟨by omega⟩
  have := ljlowA_isProbabilityMeasure_cube (0 : Vec d) (m - 2)
  have hem : Measurable fun ξ : Dimension.USphere d ↦
      (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)) : Vec d) :=
    (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp measurable_subtype_coe
  have hS : ∀ q : ℝ, Measurable fun ξ : Dimension.USphere d ↦
      lagStructureFn M hd hγ q m n (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) := fun q ↦
    (Paths.measurable_lagStructureFn M hM hc hd hγ q m n).comp hem
  unfold lagStructureFnAvg
  refine ljflat_lintegral_interp h0 h1 (hS a).aemeasurable (hS b).aemeasurable fun ξ ↦ ?_
  generalize (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)) : Vec d) = e
  have hQ : ∀ q : ℝ, Measurable fun ω ↦ quenchedLagStructureFn M hd hγ q m n e ω := fun q ↦
    (Paths.measurable_quenchedLagStructureFn M hM hc hd hγ q m n).comp
      (f := fun ω : ℤ → ShellField d ↦ (ω, e)) (measurable_id.prodMk measurable_const)
  unfold lagStructureFn
  exact ljflat_lintegral_interp h0 h1 (hQ a).aemeasurable (hQ b).aemeasurable fun ω ↦
    ljflat_quenched_interp M hd hγ hM hc m n e ω ha hb h0 h1

end LagrangianIntermittency.PathMoments
