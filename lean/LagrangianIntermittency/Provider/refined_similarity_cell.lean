module

public import IntermittentField.Frozen.Defs.chainOscillation
public import IntermittentField.Frozen.Defs.cubeMatrix
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.dissipation
import IntermittentField.Frozen.cubeError_moment_le
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import IntermittentField.Exponents.Oscillation.Sum.Sum
import LagrangianIntermittency.Similarity.Ratios.First
import LagrangianIntermittency.Similarity.Ratios.Second
import LagrangianIntermittency.Similarity.Ratios.Third
import LagrangianIntermittency.Similarity.Ratios.Measurable
import LagrangianIntermittency.Similarity.Ratios.Moment

/-! Proof of `LagrangianIntermittency.refined_similarity_cell` (Proposition 3.10,
`01-statements.tex:230–238`): the three ratios are bounded pointwise by `C (1 + ℰ_{1/32}(P))²`, `P = Q` or
`Q̂` (`First`, `Second`, `Third`), and `ℰ` has the `L^{2r}` moments of *The intermittent field*'s
`cubeError_moment_le` (`Moment`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem refined_similarity_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ c →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → ∀ y ∈ cellIndex d n (m - 2), ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      haveI : NeZero d := ⟨by omega⟩
      let Q := cube (latticePt n y) n
      let TD : (ℤ → ShellField d) → ℝ := fun ω ↦ diffusiveTime M n * dissipation M m Q ξ ω
      let r₁ : (ℤ → ShellField d) → ℝ := fun ω ↦
        (3 : ℝ) ^ n * Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 Q ω) ξ) /
          Real.sqrt (TD ω)
      let r₂ : (ℤ → ShellField d) → ℝ := fun ω ↦
        (3 : ℝ) ^ n * chainOscillation M m ξ n y n ω / Real.sqrt (TD ω)
      let r₃ : (ℤ → ShellField d) → ℝ := fun ω ↦
        Real.sqrt (TD ω) / ((3 : ℝ) ^ (n + 2) * chainOscillation M m ξ n y (n + 2) ω)
      ∀ r : ℝ, 1 ≤ r → r ≤ c / γ →
        AEMeasurable r₁ M.P.toMeasure ∧ AEMeasurable r₂ M.P.toMeasure ∧
        AEMeasurable r₃ M.P.toMeasure ∧
        eLpNorm r₁ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C ∧
        eLpNorm r₂ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C ∧
        eLpNorm r₃ (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨CE, cE, γE, hCE, hcE, hγE, HE⟩ := cubeError_moment_le d hd cstar hcstar κ hκ
  obtain ⟨C₂, hC₂, H₂⟩ := liratio_second d hd
  obtain ⟨C₃, γ₃, hC₃, hγ₃, H₃⟩ := liratio_third d hd cstar hcstar
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set K : ℝ := Real.sqrt 2 + C₂ + C₃ with hK
  set B : ℝ := CE * Real.sqrt 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max 1 (K * (1 + B) ^ 2), min (min 1 (cE / 2)) (min γE γ₃), le_max_left _ _,
    lt_min (lt_min one_pos (by positivity)) (lt_min hγE hγ₃), (min_le_left _ _).trans (min_le_left _ _),
    fun γ hγ hγc M hM hRot n m hnm y hy ξ hξ ↦ ?_⟩
  have hγ1 : γ ≤ 1 := hγc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγE' : γ ≤ γE := hγc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₃' : γ ≤ γ₃ := hγc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hne : NeZero d := ⟨by omega⟩
  intro Q TD r₁ r₂ r₃ r hr hrc
  have hQ : cube (latticePt n y) n ⊆ cube 0 m := liosc_cube_subset (by omega) hy
  have hQ' : cube (latticePt n y) (n + 2) ⊆ cube 0 m := liratio_hat_subset hnm hy
  have hrγ : r * γ ≤ min (min 1 (cE / 2)) (min γE γ₃) := by
    rwa [le_div_iff₀ hγ] at hrc
  have hcmin : min (min 1 (cE / 2)) (min γE γ₃) ≤ 1 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hcE2 : min (min 1 (cE / 2)) (min γE γ₃) ≤ cE / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  -- the moments of `ℰ_{1/32}` of `P = y + □_j`, `j ≤ m`
  have hEm : ∀ j : ℤ, j ≤ m →
      Measurable fun ω ↦ cubeError M m (latticePt n y) j (1 / 32) ω := fun j _ ↦
    Root.measurable_rootAdjustedError M.nu_pos (R := 1) (one_mem _) _ j m (by norm_num)
      (Annealed.sigmaBar M j).2
  have hEL : ∀ j : ℤ, j ≤ m → eLpNorm (fun ω ↦ cubeError M m (latticePt n y) j (1 / 32) ω)
      (ENNReal.ofReal (2 * r)) M.P.toMeasure ≤ ENNReal.ofReal B := by
    intro j hj
    refine (HE γ hγ hγE' M hM hRot m _ j hj (2 * r) (by linarith) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [le_div_iff₀ hγ]
      nlinarith only [hrγ, hcE2]
    · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith only [hrγ, hcmin]))
        (by linarith only [hCE])
  have hmain : ∀ (f : (ℤ → ShellField d) → ℝ) (j : ℤ), j ≤ m → AEMeasurable f M.P.toMeasure →
      (∀ ω, 0 ≤ f ω ∧ f ω ≤ K * (1 + cubeError M m (latticePt n y) j (1 / 32) ω) ^ 2) →
      eLpNorm f (ENNReal.ofReal r) M.P.toMeasure ≤ ENNReal.ofReal (max 1 (K * (1 + B) ^ 2)) := by
    intro f j hj hf hfK
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hE0 : ∀ ω, 0 ≤ cubeError M m (latticePt n y) j (1 / 32) ω := fun ω ↦
      homogErrorS_nonneg (by norm_num) ..
    refine (liratio_eLpNorm_le (hEm j hj).aestronglyMeasurable hE0 hK0 hB0 hr (hEL j hj)
      hf.aestronglyMeasurable fun ω ↦ ?_).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [Real.norm_of_nonneg (hfK ω).1]
    exact (hfK ω).2
  have hTD : Measurable TD := measurable_const.mul
    (liratio_measurable_dissipation M m n (latticePt n y) ξ hQ)
  have hch0 : ∀ (j : ℤ) ω, 0 ≤ chainOscillation M m ξ n y j ω := fun j ω ↦
    exosc_cubeOscillation_nonneg _ _ _
  have hr₁ : AEMeasurable r₁ M.P.toMeasure :=
    (aemeasurable_const.mul (liratio_aemeasurable_cubeMatrix_norm M m n _ ξ hQ)).div
      hTD.sqrt.aemeasurable
  have hr₂ : AEMeasurable r₂ M.P.toMeasure :=
    (aemeasurable_const.mul (liosc_aemeasurable_chainOscillation M m ξ (by omega) hy)).div
      hTD.sqrt.aemeasurable
  have hr₃ : AEMeasurable r₃ M.P.toMeasure :=
    hTD.sqrt.aemeasurable.div (aemeasurable_const.mul
      (liratio_aemeasurable_hatOscillation M m ξ hnm hy))
  refine ⟨hr₁, hr₂, hr₃, hmain r₁ n (by omega) hr₁ fun ω ↦ ?_, hmain r₂ n (by omega) hr₂ fun ω ↦ ?_,
    hmain r₃ (n + 2) hnm hr₃ fun ω ↦ ?_⟩
  · exact ⟨div_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Book.Ch02.vecNorm_nonneg _))
      (Real.sqrt_nonneg _), (liratio_first d hd cstar hcstar γ M hM hRot (by omega) hQ ξ ω).trans
      (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [hC₂, hC₃]) (sq_nonneg _))⟩
  · exact ⟨div_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (hch0 _ _)) (Real.sqrt_nonneg _),
      (H₂ M hQ ξ ω).trans (mul_le_mul_of_nonneg_right (by rw [hK]; linarith only [hsq2, hC₃])
        (sq_nonneg _))⟩
  · exact ⟨div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (zpow_nonneg (by norm_num) _) (hch0 _ _)),
      (H₃ γ hγ hγ₃' M hM hRot hnm hQ' ξ ω).trans (mul_le_mul_of_nonneg_right
        (by rw [hK]; linarith only [hsq2, hC₂]) (sq_nonneg _))⟩

end

end LagrangianIntermittency.Provider
