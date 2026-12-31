module

public import QuenchedIntermittency.Separation.DirField.Limit
public import AnomalousScaling.Fresh.Shell.Stationary
import AnomalousScaling.Fresh.Cov.Covariance
import AnomalousScaling.Fresh.Cov.Moments
import AnomalousScaling.Fresh.Fresh.SecondMoments
public import QuenchedIntermittency.Frozen.Defs.Separation_qidirB_strain

/-! # The strain of the stationary one-shell matrix (`08-separation.tex:42-46`)

AZ Lemma 6.2 (`integral_oneShellStationary_mul_eq_freshC`) with `(c, e) = (1, 1)` gives
`E[Ψ(0) Ψ(0)_{11}] = λ_G D_str` with `λ_G = (c_G log 3/(d+2))^{1/2}` and
`D_str = λ_G diag(1, -1/(d-1), …, -1/(d-1))` (`e.sep.strain`), and `E[Ψ(0)_{11}²] = λ_G²`.
AZ Lemma 6.1(c) bounds `E[Ψ(0)²]` and `E[(X_{r₀} - Ψ(0)_{11})²] ≤ C 3^{-d r₀}`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- **The strain identity** (AZ Lemma 6.2 with `(c, e) = (1, 1)`):
`E[Ψ(0)_{ab} Ψ(0)_{11}] = λ_G (D_str)_{ab}`. -/
theorem qidirB_strain_identity (Mg : ABKModel d) {γ cG : ℝ} (hcG : 0 < cG)
    (hM : IsShellModel Mg γ cG) (hI : IsRotationInvariant Mg) (a b : Fin d) :
    ∫ ω : ℤ → ShellField d, oneShellStationary 0 (ω 0) a b * oneShellStationary 0 (ω 0) 0 0
        ∂Mg.P.toMeasure = qidirB_lambdaG d cG * qidirB_strain d cG a b := by
  have hd : 2 ≤ d := Mg.shellPrefix.dimension
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hlam : qidirB_lambdaG d cG ^ 2 = cG * Real.log 3 / ((d : ℝ) + 2) := by
    refine Real.sq_sqrt (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity)
  rw [integral_oneShellStationary_mul_eq_freshC Mg γ cG hM hI 0 a b 0 0]
  have hL2 : qidirB_lambdaG d cG * qidirB_lambdaG d cG * ((d : ℝ) + 2) = cG * Real.log 3 := by
    rw [← sq, hlam]
    field_simp
  simp only [qidirB_strain, Matrix.diagonal_apply, freshC, Int.cast_zero, mul_zero, Real.rpow_zero,
    mul_one, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      simp only [ite_true]
      field_simp
      linear_combination (-((d : ℝ) - 1)) * hL2
    · simp only [ha, ite_true, ite_false]
      field_simp
      linear_combination hL2
  · by_cases ha : a = 0
    · subst ha
      have hb : ¬ b = 0 := fun h ↦ hab h.symm
      simp [hab, hb]
    · by_cases hb : b = 0
      · subst hb
        simp [hab]
      · simp [hab, ha, hb]

end QuenchedIntermittency.Separation
