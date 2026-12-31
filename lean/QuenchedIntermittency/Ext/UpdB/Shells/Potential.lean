module

public import QuenchedIntermittency.Frozen.Defs.IsDivFormShell
public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# From a Laplacian potential to a divergence potential

The final implication of Step A1 in `sections/13-bshells.tex`, with the same bound on the potential.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace QuenchedIntermittency

/-- The first derivative of the Laplacian potential is a divergence-form potential
with the same bound. -/
theorem isDivFormShell_of_isLaplacianShell {d : ℕ} {j : ShellField d} {M : ℝ}
    (hj : IsLaplacianShell j M) : IsDivFormShell j M := by
  obtain ⟨hb, m, hm, hΔ, g, -, -, hsize⟩ := hj
  let T (x : Vec d) (a b c : Fin d) : ℝ :=
    fderiv ℝ (fun y ↦ m y a b) x (Pi.single c 1)
  have hc (a b c : Fin d) : Continuous (fun x ↦ T x a b c) :=
    ((hm a b).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hnorm : Continuous fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2) :=
    Continuous.sqrt (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      continuous_finsetSum _ fun c _ ↦ (hc a b c).pow 2)
  refine ⟨hb, T, (continuous_pi fun a ↦ continuous_pi fun b ↦
    continuous_pi fun c ↦ hc a b c).aestronglyMeasurable, ?_, ?_⟩
  · rw [eLpNorm_exponent_top hnorm.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    apply Filter.Eventually.of_forall
    intro x
    have hM : 0 ≤ M := (add_nonneg
      (add_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _) (ShellField.matrixDerivativeNorm_nonneg _))
      (ShellField.matrixSecondDerivativeNorm_nonneg _)).trans (hb x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_le_ofReal_iff hM]
    refine le_trans ?_ hsize
    dsimp only
    refine le_trans ?_ ((le_add_of_nonneg_left bot_le).trans
      ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))
    refine le_iSup_of_le x (le_of_eq ?_)
    congr 2
    let F (c a b : Fin d) : ℝ := T x a b c ^ 2
    calc
      (∑ a, ∑ b, ∑ c, F c a b) = ∑ c, ∑ a, ∑ b, F c a b := by
        calc
          _ = ∑ a, ∑ c, ∑ b, F c a b :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = ∑ ι : Fin 1 → Fin d, ∑ a, ∑ b,
          (iteratedFDeriv ℝ 1 (fun y ↦ m y a b) x fun l ↦ (Pi.single (ι l) 1 : Vec d)) ^ 2 := by
        apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm
        intro c
        simp [F, T, Equiv.funUnique, Equiv.piUnique]
  · intro φ hφ hφc a b
    have hTd (c : Fin d) : ContDiff ℝ 1 (fun x ↦ T x a b c) :=
      ((hm a b).fderiv_right (by norm_num)).clm_apply contDiff_const
    have hderiv (x : Vec d) (c : Fin d) :
        iteratedFDeriv ℝ 2 (fun y ↦ m y a b) x ![(Pi.single c 1 : Vec d), Pi.single c 1] =
          fderiv ℝ (fun y ↦ T y a b c) x (Pi.single c 1) := by
      have hd := (hm a b).differentiable_iteratedFDeriv (m := 1) (by norm_num) x
      rw [hd.iteratedFDeriv_succ_apply_left']
      simp only [iteratedFDeriv_one_apply]
      rfl
    simp_rw [hΔ, hderiv, Finset.sum_mul]
    have h₁ (c : Fin d) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ T y a b c) x
        (Pi.single c 1) * φ x) :=
      Continuous.integrable_of_hasCompactSupport
        ((((hTd c).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul hφ.continuous)
        hφc.mul_left
    rw [integral_finsetSum _ fun c _ ↦ h₁ c, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h₂ : Integrable (fun x ↦ T x a b c * fderiv ℝ φ x (Pi.single c 1)) :=
      Continuous.integrable_of_hasCompactSupport
        ((hc a b c).mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
        (hφc.fderiv_apply ℝ _).mul_left
    have h₃ : Integrable (fun x ↦ T x a b c * φ x) :=
      ((hc a b c).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h₁ c) h₂ h₃
      (fun x _ ↦ (hTd c).differentiable (by norm_num) x)
      (fun x _ ↦ hφ.differentiable (by simp) x)
    simpa only [neg_neg] using (congrArg Neg.neg he).symm

end QuenchedIntermittency
