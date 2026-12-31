module

public import AnomalousScaling.TwoLevel.B12.FitMeasure
public import AnomalousScaling.Common.SubGaussian.Moments
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Fresh.SpatialAverage
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Prelim.Shell.Increment
import AnomalousScaling.TwoLevel.Dipole.Representer
import Algsuperdiff.Section4.Provider.ExcessDecay.BoundaryGradH

/-!
# Sub-Gaussian bounds on upper-shell fits

Subtracting the gradient at the child centre removes the constant part of
the two spatial averages. Only the small increment of the shell gradient
across the child enters this estimate.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SubGaussian
open scoped ENNReal Real

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

private theorem twoLevel_shellModulus_cube {y p : Vec d} {L k : ℤ}
    (hp : p ∈ cube y L) (hk : L ≤ k) :
    (euclideanDist p y / (3 : ℝ) ^ k) *
      (1 + log⁺ ((3 : ℝ) ^ k / euclideanDist p y)) ≤
      2 * √(d : ℝ) * (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L)) := by
  let r := euclideanDist p y / (3 : ℝ) ^ k
  have hr : 0 ≤ r := div_nonneg (Real.sqrt_nonneg (vecNormSq (p - y))) (by positivity)
  have he : r⁻¹ = (3 : ℝ) ^ k / euclideanDist p y := inv_div ..
  rw [← he]
  refine Prelim.Shell.shellModulus_le_scaleGap d hk hr ?_
  have hpx : ‖p - y‖ ≤ (3 : ℝ) ^ L / 2 := by
    rw [show cube y L = Metric.ball y ((3 : ℝ) ^ L / 2) from azDipole_cube_eq_ball y L,
      Metric.mem_ball, dist_eq_norm] at hp
    exact hp.le
  have hnorm : euclideanDist p y ≤ √(d : ℝ) * (3 : ℝ) ^ L := by
    exact (Algsuperdiff.Section4.Provider.ExcessDecay.sqrt_vecNormSq_le_sqrt_dim_mul_norm (p - y)).trans
      (mul_le_mul_of_nonneg_left (hpx.trans (half_le_self (by positivity))) (by positivity))
  rw [show (3 : ℝ) ^ (L - k) = (3 : ℝ) ^ L / (3 : ℝ) ^ k from zpow_sub₀ (by norm_num) _ _, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hnorm (by positivity)

/-- The fresh-fit estimate for a single upper shell, expressed as a difference of two probability
averages supported in the child cube. -/
theorem exists_psi2Norm_oneShell_childAverage_sub_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (b y : Vec d) (m L k : ℤ), L ≤ k → cube y L ⊆ cube b m →
      ∀ (r s : Fin d) (μ ν : Measure (Vec d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ᵐ x ∂μ, x ∈ cube y L) → (∀ᵐ x ∂ν, x ∈ cube y L) →
        let G (j : ShellField d) (x : Vec d) := Fresh.oneShellMatrix (cube_isDomain b m) j x r s
        (∀ j, Integrable (G j) μ) → (∀ j, Integrable (G j) ν) →
        psi2Norm (fun ω : ℤ → ShellField d ↦ (∫ x, G (ω k) x ∂μ) - ∫ x, G (ω k) x ∂ν) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (1 + ((k - L : ℤ) : ℝ)) *
            (3 : ℝ) ^ (-(k - L))) := by
  obtain ⟨K, hK, hψ⟩ := Fresh.exists_psi2Norm_oneShellMatrix_sub_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨4 * √(d : ℝ) * K, by positivity, ?_⟩
  intro M γ cstar hM b y m L k hk hWU r s μ ν hμ hν hWμ hWν G hGμ hGν
  let hU := cube_isDomain b m
  have hy : y ∈ cube b m := hWU (by
    rw [show cube y L = Metric.ball y ((3 : ℝ) ^ L / 2) from azDipole_cube_eq_ball y L]
    exact Metric.mem_ball_self (by positivity))
  let F (p : (ℤ → ShellField d) × Vec d) := G (p.1 k) p.2 - G (p.1 k) y
  have hm : Measurable (fun p : (ℤ → ShellField d) × Vec d ↦ G (p.1 k) p.2) := by
    have ht : Measurable fun p : (ℤ → ShellField d) × Vec d ↦ (p.2, p.1 k) :=
      measurable_snd.prodMk ((ShellField.measurable_shellCoordinate k).comp measurable_fst)
    have h := (Fresh.measurable_uncurry_oneShellMatrix_apply hU r s).comp ht
    exact h
  have hF : StronglyMeasurable F :=
    (hm.sub (((Fresh.measurable_oneShellMatrix hU hy r s).comp
      (ShellField.measurable_shellCoordinate k)).comp measurable_fst)).stronglyMeasurable
  let B := 2 * √(d : ℝ) * K * (3 : ℝ) ^ (γ * (k : ℝ)) *
    (1 + ((k - L : ℤ) : ℝ)) * (3 : ℝ) ^ (-(k - L))
  have hB : 0 ≤ B := by
    have hgap : (0 : ℝ) ≤ ((k - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 hk
    dsimp only [B]
    positivity
  have hpt (p : Vec d) (hp : p ∈ cube y L) :
      psi2Norm (fun ω ↦ F (ω, p)) M.P.toMeasure ≤ ENNReal.ofReal B := by
    have h := hψ M γ cstar hM k m b p (hWU hp) y hy
    refine (psi2Norm_mono_ae (.of_forall fun ω ↦ ?_)).trans (h.trans ?_)
    · change ‖Fresh.oneShellMatrix hU (ω k) p r s - Fresh.oneShellMatrix hU (ω k) y r s‖ ≤
        ‖Book.Ch02.matrixOperatorNorm (Fresh.oneShellMatrix hU (ω k) p -
            Fresh.oneShellMatrix hU (ω k) y)‖
      rw [Real.norm_of_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _), Real.norm_eq_abs]
      exact Book.Ch02.abs_entry_le_matrixOperatorNorm
        (Fresh.oneShellMatrix hU (ω k) p - Fresh.oneShellMatrix hU (ω k) y) r s
    · have hmod := mul_le_mul_of_nonneg_left (twoLevel_shellModulus_cube hp hk)
          (show 0 ≤ K * (3 : ℝ) ^ (γ * (k : ℝ)) by positivity)
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]
      rw [mul_assoc (K * (3 : ℝ) ^ (γ * (k : ℝ)))]
      refine hmod.trans_eq ?_
      ring
  -- the pointwise bound holds on the child cube; extend it by zero
  let F' : (ℤ → ShellField d) × Vec d → ℝ := (Prod.snd ⁻¹' cube y L).indicator F
  have hav (ρ : Measure (Vec d)) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ cube y L)
      (hGρ : ∀ j, Integrable (G j) ρ) :
      psi2Norm (fun ω ↦ ∫ x, F (ω, x) ∂ρ) M.P.toMeasure ≤ ENNReal.ofReal B := by
    have hae (ω : ℤ → ShellField d) : (fun x ↦ F (ω, x)) =ᵐ[ρ] fun x ↦ F' (ω, x) :=
      hρ.mono fun x hx ↦
        (Set.indicator_of_mem (show (ω, x) ∈ Prod.snd ⁻¹' cube y L
          from hx) F).symm
    rw [show (fun ω ↦ ∫ x, F (ω, x) ∂ρ) = fun ω ↦ ∫ x, F' (ω, x) ∂ρ from
      funext fun ω ↦ integral_congr_ae (hae ω)]
    refine Fresh.psi2Norm_spatialAverage_le _ ρ
      (hF.measurable.indicator (measurable_snd (cube_isDomain y L).1.measurableSet))
      (fun ω ↦ ((hGρ (ω k)).sub (integrable_const (G (ω k) y))).congr (hae ω)) hB fun x ↦ ?_
    by_cases hx : x ∈ cube y L
    · have h' : (fun ω ↦ F' (ω, x)) = fun ω ↦ F (ω, x) := funext fun ω ↦ Set.indicator_of_mem
        (show (ω, x) ∈ Prod.snd ⁻¹' cube y L from hx) F
      exact h' ▸ hpt x hx
    · have h' : (fun ω ↦ F' (ω, x)) = fun _ ↦ (0 : ℝ) := funext fun ω ↦ Set.indicator_of_notMem
        (show (ω, x) ∉ Prod.snd ⁻¹' cube y L from hx) F
      rw [h', psi2Norm_zero]
      exact zero_le
  have hA := hav μ hWμ hGμ
  have hD := hav ν hWν hGν
  let A (ω : ℤ → ShellField d) := ∫ x, F (ω, x) ∂μ
  let D (ω : ℤ → ShellField d) := ∫ x, F (ω, x) ∂ν
  have he (ω : ℤ → ShellField d) :
      (∫ x, G (ω k) x ∂μ) - ∫ x, G (ω k) x ∂ν = A ω + -D ω := by
    dsimp only [A, D, F]
    rw [integral_sub (hGμ _) (integrable_const _), integral_sub (hGν _) (integrable_const _)]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  simp_rw [he]
  refine (psi2Norm_add_le (hF.integral_prod_right' (ν := μ)).aestronglyMeasurable).trans ?_
  have hn : psi2Norm (fun ω ↦ -D ω) M.P.toMeasure = psi2Norm D M.P.toMeasure :=
    psi2Norm_congr_norm_ae (.of_forall fun _ ↦ norm_neg _)
  rw [hn]
  refine (add_le_add hA hD).trans_eq ?_
  rw [← ENNReal.ofReal_add hB hB]
  congr 1
  dsimp only [B]
  ring

end AnomalousScaling.TwoLevel
