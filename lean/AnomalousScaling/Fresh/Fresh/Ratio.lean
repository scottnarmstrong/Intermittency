module

public import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Fresh.OneShellAverage
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-!
# Normalization of one-shell terms

The ratio estimate (6-fresh.tex:169–171) is uniform in the averaging set and
in the molecular diffusivity. We record the two bounds separately.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Fresh

open AnomalousScaling.SubGaussian

/-- The two bounds of (e.fr.ratio), for blocks with `γg ≤ B`. -/
theorem exists_freshMatrix_shell_ratio (d : ℕ) [NeZero d] {cstar B : ℝ} (hcstar : 0 < cstar) :
    ∃ C₀ γ₀ : ℝ, 1 ≤ C₀ ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (l : ℤ) (g : ℕ), γ * g ≤ B →
      ∀ k ∈ Finset.Ioc (l - (g : ℤ)) l,
        (3 : ℝ) ^ (γ * (k : ℝ)) ≤ sigmaBar M (l - g) * (C₀ * Real.sqrt γ) ∧
        ∀ (x : Vec d) (D : Set (Vec d)), MeasurableSet D → D ⊆ cube x l → 0 < volume D →
          psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm
            (volumeAverageMat D (oneShellMatrix (cube_isDomain x l) (ω k)))) M.P.toMeasure ≤
          ENNReal.ofReal (sigmaBar M (l - g) * (C₀ * Real.sqrt γ)) := by
  obtain ⟨K, hK, havg⟩ := exists_psi2Norm_oneShellAverage_le d
  obtain ⟨_, _, hdiff⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hdiff⟩ := hdiff cstar hcstar
  let A := (3 : ℝ) ^ B * (3 / 2 * cstar ^ (-(1 / 2 : ℝ)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C₀ := 1 + A + K * A
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; nlinarith only [hA, mul_nonneg hK.le hA]
  refine ⟨C₀, γ₀, hC₀, hγ₀.1, fun γ hγ hsm M hM l g hg k hk ↦ ?_⟩
  let L : ℤ := l - g
  let σ := sigmaBar M L
  have hσ : 0 < σ := (Annealed.sigmaBar M L).2
  have hratio : σ⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ)) ≤
      3 / 2 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ :=
    ((hdiff γ M hM).2 hsm L L le_rfl).2.2
  have hkle : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Finset.mem_Ioc.1 hk).2
  have hΔ : γ * ((k : ℝ) - L) ≤ B := by
    refine (mul_le_mul_of_nonneg_left ?_ hγ.le).trans hg
    dsimp [L]
    push_cast
    linarith only [hkle]
  have hpower : (3 : ℝ) ^ (γ * (k : ℝ)) ≤ (3 : ℝ) ^ B * (3 : ℝ) ^ (γ * (L : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hΔ]
  have hx : (3 : ℝ) ^ (γ * (k : ℝ)) ≤ σ * (A * Real.sqrt γ) := by
    have hz := (mul_le_mul_of_nonneg_left hpower (inv_nonneg.mpr hσ.le)).trans
      ((mul_left_comm _ _ _).le.trans
        (mul_le_mul_of_nonneg_left hratio (Real.rpow_nonneg (by norm_num) _)))
    rw [← div_eq_inv_mul, div_le_iff₀ hσ] at hz
    simpa only [A, mul_assoc, mul_comm σ] using hz
  have hAC : A ≤ C₀ := by dsimp [C₀]; nlinarith only [mul_nonneg hK.le hA]
  have hKC : K * A ≤ C₀ := by dsimp [C₀]; linarith only [hA]
  refine ⟨hx.trans ?_, fun x D hD hDV hD0 ↦ (havg M γ cstar hM k l x D hD hDV hD0).trans ?_⟩
  · gcongr
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ K * (σ * (A * Real.sqrt γ)) := mul_le_mul_of_nonneg_left hx hK.le
      _ = σ * ((K * A) * Real.sqrt γ) := by ring
      _ ≤ _ := by gcongr

end AnomalousScaling.Fresh
