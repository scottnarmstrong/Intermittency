module

public import AZCondensed.Fresh.Real.Interpolation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

/-! The cubic remainder for a perturbed unit vector, integrated in probability. -/

public section

open MeasureTheory
open scoped InnerProductSpace Interval

namespace AZCondensed.Fresh.Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem interpolation_factor_le_exp {p : ℝ} (hp : 2 ≤ p) {η : E}
    (hη : ‖η‖ = 1) (x : E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.exp (p * (1 - t) * ⟪η, x⟫_ℝ) * ‖η + t • x‖ ^ (p - 2) ≤
      Real.exp (p * ‖x‖) := by
  have ha := abs_real_inner_le_norm η x
  rw [hη, one_mul] at ha
  have hnorm := norm_add_le η (t • x)
  rw [hη, norm_smul, Real.norm_of_nonneg ht] at hnorm
  have hq : 0 ≤ p - 2 := by linarith
  calc
    _ ≤ Real.exp (p * (1 - t) * ‖x‖) * (1 + t * ‖x‖) ^ (p - 2) := by
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans ha) (by positivity)
      · exact Real.rpow_le_rpow (norm_nonneg _) hnorm hq
      · positivity
      · positivity
    _ ≤ Real.exp (p * (1 - t) * ‖x‖) * Real.exp (t * ‖x‖) ^ (p - 2) := by
      gcongr
      simpa only [add_comm] using Real.add_one_le_exp (t * ‖x‖)
    _ = Real.exp (p * (1 - t) * ‖x‖ + t * ‖x‖ * (p - 2)) := by
      rw [← Real.exp_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg ht (norm_nonneg x)]

/-- Pointwise cubic error corresponding to the interpolation identity. -/
private theorem abs_norm_add_rpow_sub_exp_sub_quadratic_le {p : ℝ} (hp : 2 ≤ p)
    {η : E} (hη : ‖η‖ = 1) (x : E) :
    |‖η + x‖ ^ p - Real.exp (p * ⟪η, x⟫_ℝ) -
        p / 2 * (‖x‖ ^ 2 - 2 * ⟪η, x⟫_ℝ ^ 2)| ≤
      2 * p ^ 2 * ‖x‖ ^ 3 * Real.exp (p * ‖x‖) := by
  let a := ⟪η, x⟫_ℝ
  let R := ‖x‖ ^ 2 - 2 * a ^ 2
  let F (t : ℝ) := Real.exp (p * (1 - t) * a) * ‖η + t • x‖ ^ (p - 2)
  have hc : Continuous F := by
    dsimp [F]
    have hn : Continuous (fun t : ℝ ↦ ‖η + t • x‖ ^ (p - 2)) :=
      (Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (by fun_prop)
    fun_prop
  have ha : |a| ≤ ‖x‖ := by
    simpa only [a, hη, one_mul] using abs_real_inner_le_norm η x
  have ha2 : a ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hR : |R| ≤ ‖x‖ ^ 2 := by
    dsimp [R]
    rw [abs_le]
    constructor <;> nlinarith only [ha2, sq_nonneg a]
  have hi : IntervalIntegrable (fun t : ℝ ↦ t * F t * (R - t * a * ‖x‖ ^ 2))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun t : ℝ ↦ t * R) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have heq : p / 2 * R = p * ∫ t in (0 : ℝ)..1, t * R := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
    ring
  have hidentity : ‖η + x‖ ^ p - Real.exp (p * a) =
      p * ∫ t in (0 : ℝ)..1, t * F t * (R - t * a * ‖x‖ ^ 2) := by
    simpa only [a, F, R, mul_assoc] using RealMoment.norm_add_rpow_sub_exp_eq_integral hp hη x
  change |‖η + x‖ ^ p - Real.exp (p * a) - p / 2 * R| ≤ _
  rw [hidentity]
  rw [heq, ← mul_sub, ← intervalIntegral.integral_sub hi hj, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ p)]
  have hbound : ‖∫ t in (0 : ℝ)..1, t * F t * (R - t * a * ‖x‖ ^ 2) - t * R‖ ≤
      2 * p * ‖x‖ ^ 3 * Real.exp (p * ‖x‖) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ t * F t * (R - t * a * ‖x‖ ^ 2) - t * R)
      (C := 2 * p * ‖x‖ ^ 3 * Real.exp (p * ‖x‖)) ?_
    · simpa only [sub_zero, abs_one, mul_one] using H
    intro t ht
    have ht' : t ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using ht
    have ht0 := ht'.1.le
    have ht1 := ht'.2
    have hF0 : 0 ≤ F t := by dsimp [F]; positivity
    have hF := interpolation_factor_le_exp hp hη x ht0 ht1
    have hdiff := RealMoment.abs_exp_mul_norm_rpow_sub_one_le hp hη x ht0 ht1
    change F t ≤ _ at hF
    change |F t - 1| ≤ _ at hdiff
    rw [Real.norm_eq_abs, show t * F t * (R - t * a * ‖x‖ ^ 2) - t * R =
      t * (F t - 1) * R - t ^ 2 * F t * a * ‖x‖ ^ 2 by ring]
    calc
      _ ≤ |t * (F t - 1) * R| + |t ^ 2 * F t * a * ‖x‖ ^ 2| := abs_sub _ _
      _ = t * |F t - 1| * |R| + t ^ 2 * F t * |a| * ‖x‖ ^ 2 := by
        simp only [abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg t),
          abs_of_nonneg hF0, abs_of_nonneg (sq_nonneg ‖x‖)]
      _ ≤ 1 * (p * ‖x‖ * Real.exp (p * ‖x‖)) * ‖x‖ ^ 2 +
          1 * Real.exp (p * ‖x‖) * ‖x‖ * ‖x‖ ^ 2 := by
        gcongr
        nlinarith only [ht0, ht1, mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      _ ≤ _ := by
        have h := mul_nonneg (show 0 ≤ p - 1 by linarith)
          (mul_nonneg (pow_nonneg (norm_nonneg x) 3) (Real.exp_nonneg (p * ‖x‖)))
        linarith only [h, show 1 * (p * ‖x‖ * Real.exp (p * ‖x‖)) * ‖x‖ ^ 2 +
          1 * Real.exp (p * ‖x‖) * ‖x‖ * ‖x‖ ^ 2 =
          (p + 1) * (‖x‖ ^ 3 * Real.exp (p * ‖x‖)) by ring]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ p * (2 * p * ‖x‖ ^ 3 * Real.exp (p * ‖x‖)) :=
      mul_le_mul_of_nonneg_left hbound (by linarith)
    _ = _ := by ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → E}

/-- The expectation of the cubic interpolation error is controlled by the
sixth norm moment and the exponential moment at twice the order. -/
theorem abs_integral_norm_add_rpow_sub_exp_sub_quadratic_le {p : ℝ} (hp : 2 ≤ p)
    {η : E} (hη : ‖η‖ = 1) (hX : AEStronglyMeasurable X μ)
    (h2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (h6 : Integrable (fun ω ↦ ‖X ω‖ ^ 6) μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ) :
    Integrable (fun ω ↦ ‖η + X ω‖ ^ p) μ ∧
    Integrable (fun ω ↦ Real.exp (p * ⟪η, X ω⟫_ℝ)) μ ∧
    |(∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) -
      p / 2 * (∫ ω, ‖X ω‖ ^ 2 - 2 * ⟪η, X ω⟫_ℝ ^ 2 ∂μ)| ≤
      2 * p ^ 2 * Real.sqrt (∫ ω, ‖X ω‖ ^ 6 ∂μ) *
        Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  let F (ω : Ω) := ‖X ω‖ ^ 3
  let G (ω : Ω) := Real.exp (p * ‖X ω‖)
  let a (ω : Ω) := ⟪η, X ω⟫_ℝ
  have hF : AEStronglyMeasurable F μ := (continuous_pow 3).comp_aestronglyMeasurable hX.norm
  have hG : AEStronglyMeasurable G μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.norm.const_mul p)
  have ha : AEStronglyMeasurable a μ := (innerSL ℝ η).continuous.comp_aestronglyMeasurable hX
  have hab (ω : Ω) : |a ω| ≤ ‖X ω‖ := by
    simpa only [a, hη, one_mul] using abs_real_inner_le_norm η (X ω)
  have hF2 : MemLp F 2 μ := (memLp_two_iff_integrable_sq hF).2 (by
    simpa only [F, ← pow_mul, Nat.reduceMul] using h6)
  have hGsq (ω : Ω) : G ω ^ 2 = Real.exp (2 * p * ‖X ω‖) := by
    change Real.exp (p * ‖X ω‖) ^ 2 = _
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hG2 : MemLp G 2 μ := (memLp_two_iff_integrable_sq hG).2 (by simpa only [hGsq] using he)
  have hdom : Integrable (fun ω ↦ F ω * G ω) μ := hF2.integrable_mul hG2
  have hCS : (∫ ω, F ω * G ω ∂μ) ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 6 ∂μ) * Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := F) (g := G) Real.HolderConjugate.two_two
      (.of_forall fun ω ↦ show 0 ≤ F ω by dsimp [F]; positivity)
      (.of_forall fun ω ↦ (Real.exp_pos (p * ‖X ω‖)).le)
      (by simpa using hF2) (by simpa using hG2)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hGsq, F, ← pow_mul, Nat.reduceMul] using h
  have hGi : Integrable G μ := hG2.integrable (by norm_num)
  have hnorm (ω : Ω) : ‖η + X ω‖ ^ p ≤ G ω := by
    calc
      _ ≤ (1 + ‖X ω‖) ^ p := Real.rpow_le_rpow (norm_nonneg _)
        (by simpa only [hη] using norm_add_le η (X ω)) hp0
      _ ≤ Real.exp ‖X ω‖ ^ p := Real.rpow_le_rpow (by positivity)
        (by simpa only [add_comm] using Real.add_one_le_exp ‖X ω‖) hp0
      _ = G ω := by rw [← Real.exp_mul]; dsimp [G]; ring_nf
  have hn : Integrable (fun ω ↦ ‖η + X ω‖ ^ p) μ := hGi.mono_nonneg
    ((Real.continuous_rpow_const hp0).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hX).norm) (.of_forall fun _ ↦ by positivity) (.of_forall hnorm)
  have hproj : Integrable (fun ω ↦ Real.exp (p * a ω)) μ := hGi.mono_nonneg
    (Real.continuous_exp.comp_aestronglyMeasurable (ha.const_mul p))
    (.of_forall fun _ ↦ Real.exp_nonneg _) (.of_forall fun ω ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hab ω)) hp0))
  have ha2 : Integrable (fun ω ↦ a ω ^ 2) μ := h2.mono_nonneg ((continuous_pow 2).comp_aestronglyMeasurable ha)
    (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun ω ↦ by
      rw [← sq_abs (a ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hab ω) 2)
  have hQ := h2.sub (ha2.const_mul 2)
  refine ⟨hn, hproj, ?_⟩
  change |(∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * a ω) ∂μ) -
    p / 2 * (∫ ω, ‖X ω‖ ^ 2 - 2 * a ω ^ 2 ∂μ)| ≤ _
  have hsub :
      (∫ ω, ‖η + X ω‖ ^ p - Real.exp (p * a ω) -
        p / 2 * (‖X ω‖ ^ 2 - 2 * a ω ^ 2) ∂μ) =
      (∫ ω, ‖η + X ω‖ ^ p ∂μ) - (∫ ω, Real.exp (p * a ω) ∂μ) -
        p / 2 * (∫ ω, ‖X ω‖ ^ 2 - 2 * a ω ^ 2 ∂μ) := by
    calc
      _ = (∫ ω, ‖η + X ω‖ ^ p - Real.exp (p * a ω) ∂μ) -
          (∫ ω, p / 2 * (‖X ω‖ ^ 2 - 2 * a ω ^ 2) ∂μ) :=
        integral_sub (hn.sub hproj) (hQ.const_mul (p / 2))
      _ = _ := by rw [integral_sub hn hproj, integral_const_mul]
  rw [← hsub]
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, 2 * p ^ 2 * (F ω * G ω) ∂μ := by
      apply norm_integral_le_of_norm_le (hdom.const_mul _)
      filter_upwards with ω
      rw [Real.norm_eq_abs]
      have h := abs_norm_add_rpow_sub_exp_sub_quadratic_le hp hη (X ω)
      simpa only [F, G, a, mul_assoc] using h
    _ = 2 * p ^ 2 * (∫ ω, F ω * G ω ∂μ) := integral_const_mul ..
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hCS (show 0 ≤ 2 * p ^ 2 by positivity)

end AZCondensed.Fresh.Multiplier
