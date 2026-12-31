module

public import MatrixChaos.Composition.NvJacobian.Entry
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Composition.Driver.Measurable
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.GaussianSpatial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The transposed Jacobian of the composition noise is a Brownian motion on matrices

For `IsCompNoise P W Q`, the entries `∂_k (W_u)_l (x)` form a centred Gaussian process with
covariance `(u ∧ u') c_{klk'l'}`, where `c = -∂_{k'}∂_k Q_{ll'} (0)`: differentiate (e.comp.noise) in
`x` and `y` (`sections/01-statements.tex:217-221`, `07-pf-composition.tex:1`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The covariance density `-∂_{k'}∂_k Q_{ll'}(0)` of the entries `∂_k W_l`, `∂_{k'} W_{l'}`. -/
@[expose] noncomputable def nvCov (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (k l k' l' : Fin d) : ℝ :=
  -iteratedFDeriv ℝ 1 (fun z => iteratedFDeriv ℝ 1 (fun z' => Q z' l l') z
    (fun _ => EuclideanSpace.single k 1)) 0 (fun _ => EuclideanSpace.single k' 1)

theorem IsCompNoise.nvJac_apply' (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0) (ω : Ω) (k l : Fin d) :
    nvJac W x u ω k l =
      iteratedFDeriv ℝ 1 (fun z => W u ω z l) x (fun _ => EuclideanSpace.single k 1) :=
  nvJac_apply ((hW.smooth u ω).differentiable (by simp)) x k l

/-- Each entry of the transposed Jacobian is a random variable. -/
theorem IsCompNoise.measurable_nvJac (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0) : Measurable (nvJac W x u) := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun l => ?_
  simp_rw [hW.nvJac_apply']
  have hf (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun z => W u ω z l) :=
    (contDiff_piLp 2).mp (hW.smooth u ω) l
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin d)) ℝ
    (fun _ => EuclideanSpace.single k 1)).continuous.comp_stronglyMeasurable
    (measurable_jet_comp hf (fun z => ((EuclideanSpace.proj l).continuous.measurable.comp
      (hW.measurable u z)).stronglyMeasurable) (by simp) measurable_const)).measurable

private theorem nv_coord (hW : IsCompNoise P W Q) :
    IsGaussianProcess (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) =>
      fun ω => W p.1.1 ω p.2 p.1.2) P :=
  (hW.gaussian.comp_right (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) => (p.1.1, p.2))).comp_left
    (fun p : (ℝ≥0 × Fin d) × EuclideanSpace ℝ (Fin d) => PiLp.proj 2 (fun _ : Fin d => ℝ) p.1.2)

/-- The entries of the transposed Jacobians at all times form a Gaussian process. -/
theorem IsCompNoise.gaussian_nvJac_entries (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d)) :
    IsGaussianProcess (fun (q : ℝ≥0 × Fin d × Fin d) ω => nvJac W x q.1 ω q.2.1 q.2.2) P ∧
      ∀ q : ℝ≥0 × Fin d × Fin d, ∫ ω, nvJac W x q.1 ω q.2.1 q.2.2 ∂P = 0 := by
  let := hW.gaussian.isProbabilityMeasure
  have hm (p : ℝ≥0 × Fin d) (z : EuclideanSpace ℝ (Fin d)) : ∫ ω, W p.1 ω z p.2 ∂P = 0 := by
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) p.2
    change ∫ ω, L (W p.1 ω z) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hW.gaussian.hasGaussianLaw_eval (p.1, z)).integrable,
      hW.centred, map_zero]
  have hs (p : ℝ≥0 × Fin d) (ω : Ω) : ContDiff ℝ (⊤ : ℕ∞) (fun z => W p.1 ω z p.2) :=
    (contDiff_piLp 2).mp (hW.smooth p.1 ω) p.2
  obtain ⟨hg, hc⟩ := compGaussian_iteratedFDeriv (nv_coord hW) hm hs 1
  refine ⟨((hg.comp_right (fun q : ℝ≥0 × Fin d × Fin d =>
    (((q.1, q.2.2), fun _ : Fin 1 => EuclideanSpace.single q.2.1 (1 : ℝ)), x))).congr fun q =>
    .of_forall fun ω => ?_), fun q => ?_⟩
  · exact (hW.nvJac_apply' x _ ω _ _).symm
  · simp_rw [hW.nvJac_apply']
    exact hc (q.1, q.2.2) x _

/-- The transposed Jacobians form a Gaussian process with values in matrices. -/
theorem IsCompNoise.gaussian_nvJac (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d)) :
    IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun u ω => nvJac W x u ω) P := by
  classical
  refine (hW.gaussian_nvJac_entries x).1.of_isGaussianProcess fun u => ?_
  let I : Finset (ℝ≥0 × Fin d × Fin d) := Finset.univ.image fun q : Fin d × Fin d => (u, q.1, q.2)
  let L : (I → ℝ) →ₗ[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun v k l => v ⟨(u, k, l), by simp [I]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨I, LinearMap.toContinuousLinearMap L, fun ω => rfl⟩

/-- Entries of the transposed Jacobians are square integrable. -/
theorem IsCompNoise.memLp_nvJac (hW : IsCompNoise P W Q) (x : EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0) (k l : Fin d) : MemLp (fun ω => nvJac W x u ω k l) 2 P :=
  ((hW.gaussian_nvJac_entries x).1.hasGaussianLaw_eval (u, k, l)).memLp_two

/-- The covariance of the transposed Jacobians: a Brownian motion with density `nvCov`. -/
theorem IsCompNoise.integral_nvJac_mul (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (x : EuclideanSpace ℝ (Fin d)) (u u' : ℝ≥0) (k l k' l' : Fin d) :
    ∫ ω, nvJac W x u ω k l * nvJac W x u' ω k' l' ∂P =
      ((min u u' : ℝ≥0) : ℝ) * nvCov Q k l k' l' := by
  simp_rw [hW.nvJac_apply']
  rw [hW.integral_iteratedFDeriv_mul hQ u u' 1 1 l l' x x (fun _ => EuclideanSpace.single k 1)
    (fun _ => EuclideanSpace.single k' 1)]
  simp only [sub_self, smul_zero, nvCov]
  have h (r : ℝ) : Real.exp (-2 * r) * Real.exp r ^ 1 * (-Real.exp r) ^ 1 = -1 := by
    rw [pow_one, pow_one, mul_neg, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
    simp
  simp_rw [h, neg_one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

end MatrixChaos
