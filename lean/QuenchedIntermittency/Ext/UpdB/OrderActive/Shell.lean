module

public import AnomalousScaling.Fresh.Shell.Laws
public import AnomalousScaling.Common.SubGaussian.Basic
public import Mathlib.Probability.IdentDistrib
import AnomalousScaling.Fresh.Shell.Displays
import AnomalousScaling.Fresh.Fresh.Geometry
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Concentration of the stationary shell matrix

The finite-domain exponential-square estimate passes to the stationary matrix
by the cube approximation in (L^2) and Fatou's lemma.
-/

public section

open MeasureTheory ProbabilityTheory Filter Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace QuenchedIntermittency.OrderActive

variable {d : ℕ} [NeZero d]

/-- The sub-Gaussian scale of the stationary one-shell matrix is at most
a dimension-dependent constant times the amplitude of the shell. -/
theorem exists_stationaryShell_psi2Norm_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (x : Vec d),
        psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellStationary x (ω k)))
          M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ))) := by
  obtain ⟨C, hC, hcube⟩ := exists_psi2Norm_oneShellMatrix_le d
  obtain ⟨D, _, hbnd⟩ := exists_oneShellStationary_bounds d
  refine ⟨C, hC, fun M γ cstar hM k x ↦ ?_⟩
  let μ := M.P.toMeasure
  let b := C * (3 : ℝ) ^ (γ * (k : ℝ))
  have hb : 0 < b := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  let A (n : ℕ) (ω : ℤ → ShellField d) := oneShellMatrix (cube_isDomain x ((n : ℤ) + 1)) (ω k) x
  let S (ω : ℤ → ShellField d) := oneShellStationary x (ω k)
  let F (n : ℕ) (ω : ℤ → ShellField d) := matrixOperatorNorm (A n ω)
  let G (ω : ℤ → ShellField d) := matrixOperatorNorm (S ω)
  have hc (l : ℤ) : x ∈ cube x l :=
    mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  have hm (n : ℕ) : Measurable (F n) :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp <|
      Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        (measurable_oneShellMatrix _ (hc _) i j).comp (measurable_pi_apply k)
  have hin (n : ℕ) : euclideanBall x ((3 : ℝ) ^ n) ⊆ cube x ((n : ℤ) + 1) := by
    simpa only [add_sub_cancel_right, zpow_natCast] using
      (euclideanBall_subset_cube_of_mem_inner (hc ((n : ℤ) + 1 - 2)))
  have hL2 (n : ℕ) := (hbnd M γ cstar hM k x).2.2 _ (cube_isDomain x ((n : ℤ) + 1)) _
    (by positivity) (hin n)
  have hLip (n : ℕ) (ω : ℤ → ShellField d) :
      ‖F n ω - G ω‖ ≤ matrixOperatorNorm (A n ω - S ω) := by
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (A n ω) (S ω)
    have h₂ := matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (S ω) (A n ω)
    have he : matrixOperatorNorm (S ω - A n ω) = matrixOperatorNorm (A n ω - S ω) := by
      simp only [matrixOperatorNorm, map_sub, norm_sub_rev]
    rw [he] at h₂
    exact ⟨by dsimp only [F, G]; linarith only [h₂],
      by dsimp only [F, G]; linarith only [h₁]⟩
  have hq (n : ℕ) : eLpNorm (F n - G) 2 μ ≤ (ENNReal.ofReal
      (D * (3 : ℝ) ^ (2 * γ * (k : ℝ)) * ((3 : ℝ) ^ k / (3 : ℝ) ^ n) ^ d)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), ENNReal.toReal_ofNat,
      eLpNorm'_eq_lintegral_enorm]
    refine ENNReal.rpow_le_rpow ((lintegral_mono fun ω ↦ ?_).trans (hL2 n)) (by norm_num)
    · rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, ← Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hLip n ω) 2)
    · exact ((hm n).sub (ShellField.continuous_matrixOperatorNorm.measurable.comp
        (measurable_oneShellStationary_eval x k))).aestronglyMeasurable
  have ht : Tendsto (fun n : ℕ ↦ D * (3 : ℝ) ^ (2 * γ * (k : ℝ)) *
      ((3 : ℝ) ^ k / (3 : ℝ) ^ n) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (3 : ℝ) ^ k)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))
    simpa only [zero_pow (NeZero.ne d), mul_zero] using
      (h.pow d).const_mul (D * (3 : ℝ) ^ (2 * γ * (k : ℝ)))
  have hconv : Tendsto (fun n ↦ eLpNorm (F n - G) 2 μ) atTop (𝓝 0) := by
    have ht' := (ENNReal.tendsto_ofReal ht).ennrpow_const (1 / 2 : ℝ)
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
      (fun _ ↦ zero_le) hq
  obtain ⟨f, -, hf⟩ := (tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
    (by norm_num) (by norm_num) hconv).exists_seq_tendsto_ae
  let E (y : ℝ) := ENNReal.ofReal (Real.exp (‖y‖ ^ 2 / b ^ 2))
  have hE : Continuous E := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine psi2Norm_le_of_lintegral_le hb ?_
  have hlim : ∀ᵐ ω ∂μ, liminf (fun n ↦ E (F (f n) ω)) atTop = E (G ω) :=
    hf.mono fun ω hω ↦ ((hE.tendsto _).comp hω).liminf_eq
  rw [← lintegral_congr_ae hlim]
  refine (lintegral_liminf_le (fun n ↦ hE.measurable.comp (hm (f n)))).trans ?_
  exact liminf_le_of_frequently_le' <| Frequently.of_forall fun n ↦
    lintegral_exp_sq_le_two_of_le (hm (f n)).aestronglyMeasurable hb
      (hcube M γ cstar hM k _ x x (hc _))

/-- The sign symmetry of a stationary shell follows by applying sign reversal
to the complete matrix sequence. -/
theorem stationaryShell_identDistrib_neg (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (x : Vec d) (k : ℤ) :
    IdentDistrib (fun ω : ℤ → ShellField d ↦ oneShellStationary x (ω k))
      (fun ω ↦ -oneShellStationary x (ω k)) M.P.toMeasure M.P.toMeasure := by
  let μ := M.P.toMeasure
  let S (ω : ℤ → ShellField d) := oneShellStationary x (ω k)
  have hm : Measurable S := measurable_oneShellStationary_eval x k
  refine ⟨hm.aemeasurable, hm.neg.aemeasurable, ?_⟩
  have hae : (fun ω ↦ -S ω) =ᵐ[μ] S ∘ ShellField.negateSequence := by
    filter_upwards [ae_tendsto_oneShellStationary M γ cstar hM k x] with ω hω
    ext i j
    have he := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hω i) j).neg
    have ht : Tendsto (fun n ↦ oneShellBallSeq x (ShellField.negate (ω k)) n i j)
        atTop (𝓝 (-(S ω i j))) := he.congr fun n ↦ by
      simp only [oneShellBallSeq, oneShellMatrix_negate, Matrix.neg_apply]
    exact ht.limUnder_eq.symm
  rw [Measure.map_congr hae, ← Measure.map_map hm ShellField.measurable_negateSequence,
    show μ.map ShellField.negateSequence = μ from
      congrArg ProbabilityMeasure.toMeasure M.J3.negation]

end QuenchedIntermittency.OrderActive
