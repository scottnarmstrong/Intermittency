module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Composition.NvJacobian.Indep
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Composition.NvJacobian.Moment
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # A continuous version of the transposed Jacobian is an Euler driver

By the fourth moment bound of `IsCompNoise.nvJac_moment` and Kolmogorov (`p = 4`, `q = 2`), the
process `u ↦ (D W_u(x))ᵗ` has a continuous modification. Its multiple by `β` is an `IsEulerDriver`
with constant covariance density `β² c` (`sections/01-statements.tex:296`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- `β` times the transposed Jacobian has a continuous modification which is an Euler driver on
`[0, Λ]`. -/
theorem IsCompNoise.exists_isEulerDriver_nvJac (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (Λ : ℝ≥0) :
    ∃ (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (C₀ : ℝ),
      (∀ u, G u =ᵐ[P] β • nvJac W x u) ∧
      IsEulerDriver P Λ C₀ G (fun _ k l k' l' => β ^ 2 * nvCov Q k l k' l') := by
  have := hW.gaussian.isProbabilityMeasure
  have hXm (u : ℝ≥0) : Measurable (nvJacE W x u) := hW.measurable_nvJac x u
  obtain ⟨Y, hYm, hYc, hYa⟩ := Kolmogorov.exists_continuous_modification_nnreal
    (X := nvJacE W x) hXm (p := 4) (q := 2) (by norm_num)
    (by norm_num) (fun T => hW.nvJac_moment hQ x T)
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range fun p : Fin d × Fin d × Fin d × Fin d =>
    |β ^ 2 * nvCov Q p.1 p.2.1 p.2.2.1 p.2.2.2|).bddAbove
  have hae (u : ℝ≥0) : (fun ω => β • (Y u ω : Matrix (Fin d) (Fin d) ℝ)) =ᵐ[P] β • nvJac W x u := by
    filter_upwards [hYa u] with ω h
    simp only [Pi.smul_apply]
    exact congrArg (β • ·) h
  have hz : ∀ᵐ ω ∂P, nvJac W x 0 ω = 0 := by
    have h (k l : Fin d) : ∀ᵐ ω ∂P, nvJac W x 0 ω k l = 0 := by
      have hi := (hW.memLp_nvJac x 0 k l).integrable_sq
      have h0 := hW.integral_nvJac_mul hQ x 0 0 k l k l
      simp only [min_self, NNReal.coe_zero, zero_mul] at h0
      have := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1
        (by simpa only [sq] using h0)
      filter_upwards [this] with ω hω
      exact pow_eq_zero_iff (two_ne_zero) |>.1 hω
    filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (h k)] with ω hω
    ext k l
    exact hω k l
  refine ⟨fun u ω => β • (Y u ω : Matrix (Fin d) (Fin d) ℝ), C₀, hae,
    { measurable := fun u => (hYm u).const_smul β
      continuousOn := fun ω => ((hYc ω).const_smul β).continuousOn
      zero := ?_
      gaussian := ?_
      indepIncrements := ?_
      centred := fun τ _ k l => ?_
      sig_measurable := fun _ _ _ _ => measurable_const
      sig_bound := fun _ _ k l k' l' => hC₀ ⟨(k, l, k', l'), rfl⟩
      cov := fun τ _ k l k' l' => ?_ }⟩
  · filter_upwards [hae 0, hz] with ω h h0
    simp only [Pi.smul_apply] at h
    rw [h, h0, smul_zero]
  · have g : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun u ω => β • nvJac W x u ω) P :=
      (hW.gaussian_nvJac x).smul fun _ => β
    exact (g.congr fun u => (hae u).symm).restrict (Set.Iic Λ)
  · intro n t ht
    have h := (hW.hasIndepIncrements_nvJac hQ x).smul β n (fun i => (t i : ℝ≥0)) (fun a b hab => ht hab)
    refine (iIndepFun_congr fun i => ?_).1 h
    filter_upwards [hae (t i.succ), hae (t i.castSucc)] with ω h1 h2
    simp only [Pi.smul_apply] at h1 h2
    simp only [← h1, ← h2]
  · rw [integral_congr_ae (g := fun ω => β * nvJac W x τ ω k l) ?_]
    · simp only [integral_const_mul, (hW.gaussian_nvJac_entries x).2 (τ, k, l), mul_zero]
    · filter_upwards [hae τ] with ω h
      simp only [Pi.smul_apply] at h
      simp only [h, Matrix.smul_apply, smul_eq_mul]
  · rw [integral_congr_ae (g := fun ω => β ^ 2 * (nvJac W x τ ω k l * nvJac W x τ ω k' l')) ?_]
    · simp only [integral_const_mul, hW.integral_nvJac_mul hQ x τ τ k l k' l', min_self,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    · filter_upwards [hae τ] with ω h
      simp only [Pi.smul_apply] at h
      simp only [h, Matrix.smul_apply, smul_eq_mul]
      ring

end MatrixChaos
