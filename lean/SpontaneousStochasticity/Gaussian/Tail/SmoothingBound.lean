module

public import SpontaneousStochasticity.Gaussian.Tail.Energy
public import SpontaneousStochasticity.Gaussian.Field.Construction
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # The sheet energy controls localized convolution

The convolution on the unit cube only uses the common tail box. Cauchy–Schwarz
controls its size by the box energy and the spatial (L²) norm of the kernel.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Set
open scoped ENNReal Pointwise

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial (L²) norm, also used for the derivative kernels. -/
@[expose] noncomputable def gaussianTailKernelNorm (p : Vec d → E) : ℝ :=
  (eLpNorm p 2 volume).toReal

private theorem norm_le_half_of_mem_openCube (x : ShellField.UnitOpenCubePoint d) :
    ‖x.1‖ ≤ (1 : ℝ) / 2 := by
  have hc : cubeCenter (originCube d 0) = 0 := by
    funext i
    simp [cubeCenter, originCube]
  have hr : cubeRadius (originCube d 0) = (1 : ℝ) / 2 :=
    cubeRadius_eq_half_of_scale_eq_zero rfl
  have hcube : openCubeSet (originCube d 0) = Metric.ball (0 : Vec d) (1 / 2) := by
    rw [← ball_cubeCenter_eq_openCubeSet, hc, hr]
  have hx : x.1 ∈ Metric.ball (0 : Vec d) (1 / 2) :=
    (Set.ext_iff.1 hcube x.1).1 x.2
  exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

omit [NormedSpace ℝ E] in
private theorem gaussianTail_support_box {p : Vec d → E} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (hp : tsupport p ⊆ tsupport psi) :
    -tsupport p + openCubeSet (originCube d 0) ⊆ gaussianSheetBox d (gaussianTailRadius d) := by
  rintro w ⟨y, hy, x, hx, rfl⟩
  have hy' : -y ∈ tsupport psi := hp (Set.mem_neg.1 hy)
  have hy'' : ‖y‖ ≤ Real.sqrt d / 2 := by
    rw [← norm_neg y]
    exact (ShellField.norm_vec_le_vecNorm (-y)).trans (hpsi.tsupport_subset hy').le
  have hd : Real.sqrt d ≤ (d : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith only [sq_nonneg (d : ℝ), Nat.cast_nonneg (α := ℝ) d]⟩
  have hx' := norm_le_half_of_mem_openCube (⟨x, hx⟩ : ShellField.UnitOpenCubePoint d)
  rw [gaussianSheetBox, Metric.mem_closedBall, dist_zero_right, gaussianTailRadius, Nat.cast_add,
    Nat.cast_one]
  exact (norm_add_le y x).trans (by linarith only [hy'', hx', hd, Nat.cast_nonneg (α := ℝ) d])

private theorem gaussianTail_norm_convolution {p : Vec d → E} {R : ℕ} {K : Set (Vec d)}
    {x : Vec d} (hcp : HasCompactSupport p) (hp : Continuous p)
    (hR : -tsupport p + K ⊆ gaussianSheetBox d R) (hx : x ∈ K) (F : GaussianSheetL2 d R) :
    ‖gaussianSheetSmooth p F x‖ ≤ gaussianTailKernelNorm p * ‖F‖ := by
  let B := gaussianSheetBox d R
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have he : gaussianSheetSmooth p F x = convolution (B.indicator F) p L volume x := by
    change gaussianSheetSmooth p F x = gaussianSheetSmooth p (B.indicator F) x
    rw [gaussianSheetSmooth_eq_box hR hx, gaussianSheetSmooth_eq_box hR hx]
    apply setIntegral_congr_fun (measurableSet_gaussianSheetBox d R)
    intro w hw
    change F w • p (x - w) = B.indicator F w • p (x - w)
    rw [indicator_of_mem (show w ∈ B from hw)]
  rw [he]
  have hpLp : MemLp p 2 volume := hp.memLp_of_hasCompactSupport hcp
  have hF : MemLp (B.indicator F) 2 (volume : Measure (Vec d)) :=
    (memLp_indicator_iff_restrict (measurableSet_gaussianSheetBox d R)).2 (Lp.memLp F)
  have h := ENNReal.toReal_mono (by finiteness)
    (enorm_convolution_le (p := 2) (q := 2) L
      hF.aestronglyMeasurable hpLp.aestronglyMeasurable x)
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_enorm,
    eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_gaussianSheetBox d R), ← Lp.norm_def] at h
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  apply h.trans
  rw [gaussianTailKernelNorm]
  calc
    ‖L‖ * ‖F‖ * (eLpNorm p 2 volume).toReal ≤
        1 * ‖F‖ * (eLpNorm p 2 volume).toReal := by gcongr
    _ = _ := by rw [one_mul, mul_comm]

private theorem gaussianTail_skewLp_norm {d : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (F G : GaussianSheetL2 d (gaussianTailRadius d)) {S : ℝ} (hF : ‖F‖ ≤ S) (hG : ‖G‖ ≤ S) :
    ‖(a / Real.sqrt 2) • (F - G)‖ ≤ 2 * a * S := by
  have hs : 1 ≤ Real.sqrt (2 : ℝ) := (Real.le_sqrt zero_le_one (by norm_num)).2 (by norm_num)
  have ha' : 0 ≤ a / Real.sqrt 2 := div_nonneg ha (Real.sqrt_nonneg _)
  have hdiv : a / Real.sqrt 2 ≤ a :=
    (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hs)).2 (le_mul_of_one_le_right ha hs)
  rw [norm_smul, Real.norm_of_nonneg ha']
  calc
    _ ≤ a * (‖F‖ + ‖G‖) :=
      mul_le_mul hdiv (norm_sub_le _ _) (norm_nonneg _) ha
    _ ≤ a * (S + S) := by gcongr
    _ = _ := by ring

/-- On the good set each skew-sheet convolution is bounded by the energy of the ordered entries. -/
theorem norm_gaussianSheetSmooth_skewSheetPath_le {p : Vec d → E} {psi : Vec d → ℝ}
    (hpsi : IsShellProfile d psi) (hp : Continuous p) (hcp : HasCompactSupport p)
    (hs : tsupport p ⊆ tsupport psi) {a : ℝ} (ha : 0 ≤ a)
    {ω : GaussianNoiseIndex d → ℝ} (hω : ω ∈ gaussianSheetGood d)
    (x : ShellField.UnitOpenCubePoint d) (i k : Fin d) :
    ‖gaussianSheetSmooth p (gaussianSkewSheetPath a i k ω) x.1‖ ≤
      gaussianTailKernelNorm p * (2 * a * Real.sqrt (gaussianSheetEnergy d ω)) := by
  let R := gaussianTailRadius d
  let F := gaussianSheetBoxLimit R i k ω
  let G := gaussianSheetBoxLimit R k i ω
  let L : GaussianSheetL2 d R := (a / Real.sqrt 2) • (F - G)
  have hbox := gaussianTail_support_box hpsi hs
  have he : gaussianSheetSmooth p (gaussianSkewSheetPath a i k ω) x.1 =
      gaussianSheetSmooth p L x.1 := by
    rw [gaussianSheetSmooth_eq_box hbox x.2, gaussianSheetSmooth_eq_box hbox x.2]
    apply integral_congr_ae
    filter_upwards [gaussianSheetPath_ae hω R i k, gaussianSheetPath_ae hω R k i,
      Lp.coeFn_smul (a / Real.sqrt 2) (F - G), Lp.coeFn_sub F G] with w hi hk hm hd
    simp only [gaussianSkewSheetPath, hi, hk, L, hm, hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [he]
  exact (gaussianTail_norm_convolution hcp hp hbox x.2 L).trans
    (mul_le_mul_of_nonneg_left (gaussianTail_skewLp_norm a ha F G
      (norm_gaussianSheetBoxLimit_le_sqrt_energy i k ω)
      (norm_gaussianSheetBoxLimit_le_sqrt_energy k i ω)) ENNReal.toReal_nonneg)

end SpontaneousStochasticity.Gaussian
