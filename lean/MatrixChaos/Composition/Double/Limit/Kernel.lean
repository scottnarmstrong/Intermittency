module

public import MatrixChaos.Composition.NvJacobian.Gaussian
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.Kernel
import MatrixChaos.Composition.Law.Jacobian.Cov
import MatrixChaos.Frozen.IsIsotropicDivFreeCov_neg_fderiv_fderiv_apply_zero
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.MetricSpace.Bounded

/-! # The kernel of the transposed Jacobians at two points

For `IsCompNoise P W Q`, the entries `∂_k W_l(x)` and `∂_{k'} W_{l'}(y)` of the noise Jacobians at two
points have the covariance `∫₀^{u ∧ u'} K_{kl k'l'}(e^r (x - y)) dr` with the kernel
`K_{kl k'l'}(z) = -∂_{k'} ∂_k Q_{ll'}(z)`, `K(0) = Ĉ` (`sections/07-pf-composition.tex:71`,
`mathsf K`). It is continuous, bounded and tends to `0` at infinity, as `Q` has compact support.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The kernel `K_{kl k'l'}(z) = -∂_{k'} ∂_k Q_{ll'}(z)` of the Jacobian covariance. -/
@[expose] noncomputable def nvKer (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (k l k' l' : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -iteratedFDeriv ℝ 1 (fun z => iteratedFDeriv ℝ 1 (fun z' => Q z' l l') z
    (fun _ => EuclideanSpace.single k 1)) z (fun _ => EuclideanSpace.single k' 1)


theorem IsIsotropicDivFreeCov.nvKer_zero (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (k l k' l' : Fin d) : nvKer Q k l k' l' 0 = chat d k l k' l' :=
  nvCov_eq_chat hQ (IsIsotropicDivFreeCov.neg_fderiv_fderiv_apply_zero hd hQ) k l k' l'

private theorem nvKer_entry (hQ : IsIsotropicDivFreeCov Q) (l l' : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z l l') ∧ HasCompactSupport (fun z => Q z l l') :=
  ⟨contDiff_pi.mp (contDiff_pi.mp hQ.contDiff l) l',
    hQ.hasCompactSupport.comp_left (g := fun M : Matrix (Fin d) (Fin d) ℝ => M l l') rfl⟩

theorem IsIsotropicDivFreeCov.continuous_nvKer (hQ : IsIsotropicDivFreeCov Q) (k l k' l' : Fin d) :
    Continuous (nvKer Q k l k' l') := by
  obtain ⟨h1, -⟩ := nvKer_entry hQ l l'
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun z => iteratedFDeriv ℝ 1 (fun z' => Q z' l l') z) :=
    h1.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)
  let A (v : Fin 1 → EuclideanSpace ℝ (Fin d)) := ContinuousMultilinearMap.apply ℝ
    (fun _ : Fin 1 => EuclideanSpace ℝ (Fin d)) ℝ v
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun z => iteratedFDeriv ℝ 1 (fun z' => Q z' l l') z
      (fun _ => EuclideanSpace.single k 1)) :=
    (A (fun _ => EuclideanSpace.single k 1)).contDiff.comp h2
  exact ((A (fun _ => EuclideanSpace.single k' 1)).continuous.comp
    (h3.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).continuous).neg

private theorem hasCompactSupport_nvKer (hQ : IsIsotropicDivFreeCov Q) (k l k' l' : Fin d) :
    HasCompactSupport (nvKer Q k l k' l') := by
  obtain ⟨-, h2⟩ := nvKer_entry hQ l l'
  have h3 : HasCompactSupport (fun z => iteratedFDeriv ℝ 1 (fun z' => Q z' l l') z
      (fun _ => EuclideanSpace.single k 1)) :=
    (h2.iteratedFDeriv 1).comp_left (g := fun L : ContinuousMultilinearMap ℝ
      (fun _ : Fin 1 => EuclideanSpace ℝ (Fin d)) ℝ => L (fun _ => EuclideanSpace.single k 1)) rfl
  exact (h3.iteratedFDeriv 1).comp_left (g := fun L : ContinuousMultilinearMap ℝ
    (fun _ : Fin 1 => EuclideanSpace ℝ (Fin d)) ℝ => -L (fun _ => EuclideanSpace.single k' 1))
    (by simp)

theorem IsIsotropicDivFreeCov.tendsto_nvKer (hQ : IsIsotropicDivFreeCov Q) (k l k' l' : Fin d) :
    Tendsto (nvKer Q k l k' l') (Bornology.cobounded _) (𝓝 0) := by
  rw [Metric.cobounded_eq_cocompact]
  exact (hasCompactSupport_nvKer hQ k l k' l').is_zero_at_infty

theorem IsIsotropicDivFreeCov.bound_nvKer (hQ : IsIsotropicDivFreeCov Q) (k l k' l' : Fin d) :
    ∃ C, ∀ z, |nvKer Q k l k' l' z| ≤ C := by
  obtain ⟨C, hC⟩ := ((hQ.continuous_nvKer k l k' l').abs.bddAbove_range_of_hasCompactSupport
    ((hasCompactSupport_nvKer hQ k l k' l').comp_left (g := fun a : ℝ => |a|) abs_zero))
  exact ⟨C, fun z => hC ⟨z, rfl⟩⟩

/-- The covariance of the entries of the transposed Jacobians at two points. -/
theorem IsCompNoise.integral_nvJac_mul_cross (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) (x y : EuclideanSpace ℝ (Fin d)) (u u' : ℝ≥0)
    (k l k' l' : Fin d) :
    ∫ ω, nvJac W x u ω k l * nvJac W y u' ω k' l' ∂P =
      ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), nvKer Q k l k' l' (Real.exp r • (x - y)) := by
  simp_rw [hW.nvJac_apply']
  rw [hW.integral_iteratedFDeriv_mul hQ u u' 1 1 l l' x y (fun _ => EuclideanSpace.single k 1)
    (fun _ => EuclideanSpace.single k' 1)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have h : Real.exp (-2 * r) * Real.exp r ^ 1 * (-Real.exp r) ^ 1 = -1 := by
    rw [pow_one, pow_one, mul_neg, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  simp only [nvKer, h]
  ring

end MatrixChaos
