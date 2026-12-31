module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
public import Homogenization.CoarseGraining.Definitions
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Block.Defect12.Indicator
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Homogenization.Sobolev.Foundations.MeanZero
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderWeyl
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicGauge
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicInteriorGradient
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceGradient

/-!
# The slope of a harmonic function on the central child

AZ `sections/10-block.tex:108`: "the ball of radius `3^{L₀-2}` about each point of the cell lies
in `V_i`, so interior estimates for the harmonic function `H - (H)_{V_i}` give
`|(∇H)_{V_{L₀-2}}| ≤ C M(V_i;H)`". Here the cell is `y + □_n` and `V_i = y + □_{n+1}`.
-/

public section

open MeasureTheory Filter
open Homogenization hiding euclideanNorm
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open Algsuperdiff.Section4.Provider.ExcessDecay (abs_volumeAverage_le_normalizedL2On)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
  (isWeaklyHarmonicOn_integral_mul_euclideanCoordLaplacian_eq_zero)

namespace AnomalousScaling.Block

variable {d : ℕ}

private theorem blk_norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j ↦ v j * v j) (fun j _ ↦ mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem blk_closedBall_subset {x z : Vec d} {ρ σ : ℝ} (hρ : 0 ≤ ρ)
    (h : dist x z + ρ < σ) : euclideanClosedBall x ρ ⊆ Metric.ball z σ := by
  intro y hy
  have h1 : dist y x ≤ ρ := by
    rw [dist_eq_norm]
    exact (blk_norm_le_euclideanNorm _).trans
      ((mem_euclideanClosedBall_iff_euclideanNorm_le hρ).mp hy)
  rw [Metric.mem_ball]
  linarith only [dist_triangle y x z, h1, h]

private theorem blk_ball_subset {x z : Vec d} {ρ σ : ℝ} (hρ : 0 < ρ) (h : dist x z + ρ < σ) :
    euclideanBall x ρ ⊆ Metric.ball z σ :=
  (euclideanBall_subset_euclideanClosedBall_abs x ρ).trans
    (by rw [abs_of_pos hρ]; exact blk_closedBall_subset hρ.le h)

/-- Components of the Euclidean norm of a vector. -/
theorem blk_vecNorm_le_of_forall_abs_le {v : Vec d} {B : ℝ} (h : ∀ i, |v i| ≤ B) :
    vecNorm v ≤ d * B := by
  refine (AnomalousScaling.TwoLevel.chain_vecNorm_le_sum v).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Interior estimate** (`10:108`): a weakly harmonic function `H` on `y + □_{n+1}` has
`|(∇H)_{y+□_n}| ≤ C M(y+□_{n+1};H)`. -/
theorem blk_exists_harmonic_cell_slope (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (H : H1Function (cube y (n + 1))),
      Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn (cube y (n + 1)) H →
        vecNorm (volumeAverageVec (cube y n) H.grad) ≤
          C * cubeOscillation (cube y (n + 1)) (n + 1) H.toFun := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨C₀, hC₀, hgradient⟩ := exists_interior_gradient_bound (d := m + 1) (Nat.succ_pos m)
  set ω : ℝ := Book.Ch01.euclideanUnitBallVolume (m + 1) with hω
  have hω0 : 0 < ω := euclideanUnitBallVolume_pos (m + 1)
  set K : ℝ := 6 * C₀ * (6 ^ (m + 1) / ω) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨((m + 1 : ℕ) : ℝ) * K + 1, by positivity, fun y n ↦ ?_⟩
  set s : ℝ := (3 : ℝ) ^ n with hs
  have hs0 : 0 < s := zpow_pos three_pos _
  have hs3 : (3 : ℝ) ^ (n + 1) = 3 * s := by
    rw [zpow_add_one₀ (three_ne_zero' ℝ), mul_comm]
  set U := cube y (n + 1) with hUdef
  intro H hH
  have hU : U = Metric.ball y (3 * s / 2) := by rw [hUdef, blk_cube_eq_ball, hs3]
  have hQ : cube y n = Metric.ball y (s / 2) := blk_cube_eq_ball y n
  have hUopen : IsOpen U := hU ▸ Metric.isOpen_ball
  have hUfin : volume U ≠ ⊤ := (AnomalousScaling.compare_cube_domain y (n + 1)).2.2.1
  have hUvol : (volume U).toReal = (3 * s) ^ (m + 1) := by
    rw [hUdef, (AnomalousScaling.compare_cube_domain y (n + 1)).2.2.2, hs3]
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.mpr hUfin
  set V := Metric.ball y (6 * s / 5) with hVdef
  have hVU : V ⊆ U := hU ▸ Metric.ball_subset_ball (by linarith only [hs0])
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- subtract the mean
  set c : ℝ := volumeAverage U H.toFun with hc
  set h : H1Function U := H - H1Function.const (U := U) c with hh
  have hhfun : h.toFun = fun x ↦ H.toFun x - c := by
    funext x
    rw [hh, H1Function.sub_toFun]
    rfl
  have hhgrad : h.grad = H.grad := by
    rw [hh, H1Function.sub_grad]
    funext x i
    simp [H1Function.const]
  have hharm : Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn U h := by
    intro φ
    rw [hhgrad]
    exact hH φ
  have hw : IsWeaklyHarmonicOn U (U.indicator h.toFun) := by
    refine IsWeaklyHarmonicOn.congr_on (u := h.toFun) ?_ hUopen.measurableSet
      fun x hx ↦ Set.indicator_of_mem hx _
    intro ψ hψ hψc hψs
    exact isWeaklyHarmonicOn_integral_mul_euclideanCoordLaplacian_eq_zero hUopen hharm hψ hψc hψs
  have hloc : LocallyIntegrable (U.indicator h.toFun) volume :=
    (integrable_indicator_of_memL2On hUopen.measurableSet h.memL2).locallyIntegrable
  obtain ⟨w, hws, hwae, hwlap⟩ := exists_contDiff_ae_eq_of_isWeaklyHarmonicOn (V := V)
    Metric.isOpen_ball (r := s / 5) (by positivity)
    (fun x hx ↦ by
      rw [hU]
      exact blk_closedBall_subset (by positivity)
        (by rw [hVdef, Metric.mem_ball] at hx; linarith only [hx, hs0])) hloc hw
  have hwh : w =ᵐ[volume.restrict V] h.toFun := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hwae] with x hx hxV
    rw [hx hxV, Set.indicator_of_mem (hVU hxV)]
  have hgrad : euclideanGradient w =ᵐ[volume.restrict V] h.grad :=
    ae_eq_euclideanGradient_of_ae_eq_of_contDiff (U := U) Metric.isOpen_ball hVU h
      (hws.of_le (by simp)) hwh
  -- the pointwise bound on the cell
  set M : ℝ := cubeOscillation U (n + 1) H.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have hnorm : normalizedL2On U h.toFun = 3 * s * M := by
    rw [hM, cubeOscillation, ← hc, hhfun, ← mul_assoc, ← hs3, ← zpow_add₀ (three_ne_zero' ℝ),
      add_neg_cancel, zpow_zero, one_mul]
  have hL1 : ∫ x in U, |h.toFun x| ≤ (3 * s) ^ (m + 1) * (3 * s * M) := by
    have hpos : 0 < (volume U).toReal := by
      rw [hUvol]
      positivity
    have hjensen : (volumeAverage U fun x ↦ |h.toFun x|) ≤ normalizedL2On U h.toFun := by
      refine (le_abs_self _).trans ((abs_volumeAverage_le_normalizedL2On hUopen.measurableSet
        hpos (h.memL2.integrable (by norm_num)).abs
        (by simpa only [sq_abs, IntegrableOn, volumeMeasureOn] using
          h.memL2.integrable_sq)).trans_eq ?_)
      simp only [normalizedL2On, sq_abs]
    rw [hnorm, volumeAverage, inv_mul_le_iff₀ hpos, hUvol] at hjensen
    exact hjensen
  have hpoint : ∀ x ∈ cube y n, ∀ i, |euclideanGradient w x i| ≤ K * M := by
    intro x hx i
    rw [hQ, Metric.mem_ball] at hx
    set B := euclideanBall x (s / 2) with hB
    have hBV : B ⊆ V := blk_ball_subset (by positivity) (by linarith only [hx, hs0])
    have hgr := hgradient w hws (s / 2) (by positivity) x
      (fun z hz ↦ hwlap z (hBV hz)) i
    rw [volume_euclideanBall_toReal x (by positivity : 0 < s / 2), ← hω] at hgr
    have hint : ∫ z in B, |w z| ≤ (3 * s) ^ (m + 1) * (3 * s * M) := by
      have h1 : ∫ z in B, |w z| = ∫ z in B, |h.toFun z| :=
        integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hBV hwh).mono
          fun z hz ↦ by simp only [hz])
      rw [h1]
      refine le_trans (setIntegral_mono_set ((h.memL2.integrable (by norm_num)).abs)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall (hBV.trans hVU))) hL1
    refine le_trans hgr (le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hint
      (by positivity)) (div_nonneg hC₀ (by positivity))) (le_of_eq ?_))
    rw [hK, div_pow, show (6 : ℝ) ^ (m + 1) = 3 ^ (m + 1) * 2 ^ (m + 1) by
      rw [← mul_pow]; norm_num, mul_pow]
    field_simp
    ring
  -- the average over the cell
  have hQV : cube y n ⊆ V := hQ ▸ Metric.ball_subset_ball (by linarith only [hs0])
  have hQfin : volume (cube y n) ≠ ⊤ := (AnomalousScaling.compare_cube_domain y n).2.2.1
  have hQpos : 0 < (volume (cube y n)).toReal := by
    rw [(AnomalousScaling.compare_cube_domain y n).2.2.2]
    positivity
  have hcomp : ∀ i, |volumeAverageVec (cube y n) H.grad i| ≤ K * M := by
    intro i
    have hae : ∀ᵐ x ∂volume.restrict (cube y n), ‖H.grad x i‖ ≤ K * M := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQV hgrad,
        ae_restrict_mem (AnomalousScaling.compare_cube_domain y n).1.isOpen.measurableSet] with x hx hxQ
      rw [Real.norm_eq_abs, ← hhgrad, ← hx]
      exact hpoint x hxQ i
    have : IsFiniteMeasure (volume.restrict (cube y n)) := isFiniteMeasure_restrict.mpr hQfin
    have hb := norm_integral_le_of_norm_le_const hae
    rw [Real.norm_eq_abs, measureReal_restrict_apply_univ, measureReal_def] at hb
    change |(volume (cube y n)).toReal⁻¹ * ∫ x in cube y n, H.grad x i| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hQpos.le), inv_mul_le_iff₀ hQpos, mul_comm]
    exact hb
  refine (blk_vecNorm_le_of_forall_abs_le hcomp).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hM0

end AnomalousScaling.Block
