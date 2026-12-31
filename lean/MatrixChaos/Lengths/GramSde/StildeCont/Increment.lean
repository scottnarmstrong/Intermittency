module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Brownian.Api.Basic
import MatrixChaos.Common.EulerInhom.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Fourth moments of the increments of a Brownian motion on `sl(d)`

`E ‖G_{s+u} - G_s‖⁴ ≤ K u²` with `K` depending on the covariance only: the input of Kolmogorov's
continuity criterion for the integral process `S̃` (`sections/06-pf-brownian.tex:47`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The fourth moment of an increment is at most `K u²`, the same `K` for all start times. -/
theorem gram_integral_increment_le (hG : IsSlBrownian P G σS2 σΩ2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s u : ℝ≥0,
      Integrable (fun ω => frobNorm (G (s + u) ω - G s ω) ^ (4 : ℝ)) P ∧
        ∫ ω, frobNorm (G (s + u) ω - G s ω) ^ (4 : ℝ) ∂P ≤ K * (u : ℝ) ^ 2 := by
  obtain ⟨C, hC, hmom⟩ := exists_integral_frobNorm_rpow_le_of_gaussian (d := d) (q := 4) (by norm_num)
  set c : ℝ := ∑ i, ∑ j, |isoTensor d σS2 σΩ2 i j i j|
  have hc : 0 ≤ c := by positivity
  refine ⟨C * c ^ 2, by positivity, fun s u => ?_⟩
  have hsh := hG.shift s
  have hg : IsGaussianProcess (E := Fin d → Fin d → ℝ) G P := hG.gaussian
  have hgl : HasGaussianLaw (fun ω => G (s + u) ω - G s ω) P := hg.hasGaussianLaw_fun_sub
  obtain ⟨hi, hI⟩ := hmom hgl (fun i j => ((hsh.cov u).1 i j).2) (v := u * c) fun i j => by
    have h := congrFun (congrFun (congrFun (congrFun (hsh.cov u).2 i) j) i) j
    simp only [covTensor] at h
    simp only [pow_two]
    refine h.trans_le (mul_le_mul_of_nonneg_left ?_ u.coe_nonneg)
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |isoTensor d σS2 σΩ2 i j i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |isoTensor d σS2 σΩ2 i j i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  refine ⟨hi, hI.trans_eq ?_⟩
  rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  ring

end MatrixChaos
