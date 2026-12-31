module

public import MatrixChaos.Common.Euler.L2.Energy
import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Second moments of weighted Euler steps -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem crossStep_mul {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} (hab : a ≤ b)
    (hX : ∀ r, MemLp (X r) 2 P) (hY : ∀ r, MemLp (Y r) 2 P)
    (hXe : ∀ r, ∫ ω, X r ω ∂P = 0) (hYe : ∀ r, ∫ ω, Y r ω ∂P = 0)
    {K : ℝ → ℝ} (hK : Continuous K)
    (hXY : ∀ r s, ∫ ω, X r ω * Y s ω ∂P = ∫ u in (0 : ℝ)..(min r s : ℝ≥0), K u) :
    (∫ ω, (X b ω - X a ω) * (Y b ω - Y a ω) ∂P) = ∫ u in (a : ℝ)..(b : ℝ), K u := by
  have hc (r s : ℝ≥0) : cov[X r, Y s; P] =
      ∫ u in (0 : ℝ)..(min r s : ℝ≥0), K u := by
    rw [covariance_eq_sub (hX r) (hY s), hXe, hYe, zero_mul, sub_zero]
    exact hXY r s
  have hce : (∫ ω, X b ω - X a ω ∂P) = 0 := by
    rw [integral_sub ((hX b).integrable (by norm_num)) ((hX a).integrable (by norm_num)),
      hXe, hXe, sub_self]
  have he := covariance_eq_sub ((hX b).sub (hX a)) ((hY b).sub (hY a))
  rw [show ∫ ω, (X b - X a) ω ∂P = 0 from hce, zero_mul, sub_zero] at he
  change cov[X b - X a, Y b - Y a; P] =
    ∫ ω, (X b ω - X a ω) * (Y b ω - Y a ω) ∂P at he
  rw [← he, covariance_sub_sub (hX b) (hX a) (hY b) (hY a)]
  simp only [hc, min_self, min_eq_left hab, min_eq_right hab]
  rw [sub_add_cancel]
  exact intervalIntegral.integral_interval_sub_left (hK.intervalIntegrable _ _) (hK.intervalIntegrable _ _)

/-- The weighted step, its left-endpoint approximation, and their difference have the second
moments given by the three scalar covariance integrals. -/
theorem crossStep_integral_sq {X Y : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) (hX : ∀ r, MemLp (X r) 2 P) (hY : ∀ r, MemLp (Y r) 2 P)
    (hXe : ∀ r, ∫ ω, X r ω ∂P = 0) (hYe : ∀ r, ∫ ω, Y r ω ∂P = 0)
    {w : ℝ → ℝ} (hw : Continuous w) (K : ℝ) (c : ℝ)
    (hXX : ∀ r s, ∫ ω, X r ω * X s ω ∂P =
      ∫ u in (0 : ℝ)..(min r s : ℝ≥0), w u ^ 2 * K)
    (hYY : ∀ r s, ∫ ω, Y r ω * Y s ω ∂P =
      ∫ _u in (0 : ℝ)..(min r s : ℝ≥0), K)
    (hXY : ∀ r s, ∫ ω, X r ω * Y s ω ∂P =
      ∫ u in (0 : ℝ)..(min r s : ℝ≥0), w u * K) :
    ((∫ ω, (X b ω - X a ω) ^ 2 ∂P) = ∫ u in (a : ℝ)..(b : ℝ), w u ^ 2 * K) ∧
    ((∫ ω, (c * (Y b ω - Y a ω)) ^ 2 ∂P) = ∫ _u in (a : ℝ)..(b : ℝ), c ^ 2 * K) ∧
    ((∫ ω, (X b ω - X a ω - c * (Y b ω - Y a ω)) ^ 2 ∂P) =
      ∫ u in (a : ℝ)..(b : ℝ), (w u - c) ^ 2 * K) := by
  let U := fun ω => X b ω - X a ω
  let V := fun ω => Y b ω - Y a ω
  have hU : MemLp U 2 P := (hX b).sub (hX a)
  have hV : MemLp V 2 P := (hY b).sub (hY a)
  have hUU : (∫ ω, U ω ^ 2 ∂P) = ∫ u in (a : ℝ)..(b : ℝ), w u ^ 2 * K := by
    simpa only [U, pow_two] using crossStep_mul hab hX hX hXe hXe (show Continuous (fun u => w u ^ 2 * K) from (hw.pow 2).mul continuous_const) hXX
  have hVV : (∫ ω, V ω ^ 2 ∂P) = ∫ _u in (a : ℝ)..(b : ℝ), K := by
    simpa only [V, pow_two] using crossStep_mul hab hY hY hYe hYe continuous_const hYY
  have hUV : (∫ ω, U ω * V ω ∂P) = ∫ u in (a : ℝ)..(b : ℝ), w u * K :=
    crossStep_mul hab hX hY hXe hYe (hw.mul continuous_const) hXY
  refine ⟨hUU, ?_, ?_⟩
  · change (∫ ω, (c * V ω) ^ 2 ∂P) = _
    simp only [mul_pow, integral_const_mul, hVV, intervalIntegral.integral_const_mul]
  change (∫ ω, (U ω - c * V ω) ^ 2 ∂P) = _
  have h₁ : ∀ ω, (U ω - c * V ω) ^ 2 =
      U ω ^ 2 + c ^ 2 * V ω ^ 2 - (2 * c) * (U ω * V ω) := fun _ => by ring
  have h₂ : ∀ u, (w u - c) ^ 2 * K =
      w u ^ 2 * K + c ^ 2 * K - (2 * c) * (w u * K) := fun _ => by ring
  simp_rw [h₁, h₂]
  rw [integral_sub (f := fun ω => U ω ^ 2 + c ^ 2 * V ω ^ 2)
      (g := fun ω => (2 * c) * (U ω * V ω))
      (hU.integrable_sq.add (hV.integrable_sq.const_mul _))
      ((hU.integrable_mul hV).const_mul _),
    integral_add (f := fun ω => U ω ^ 2) (g := fun ω => c ^ 2 * V ω ^ 2)
      hU.integrable_sq (hV.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, hUU, hVV, hUV]
  rw [intervalIntegral.integral_sub (f := fun u => w u ^ 2 * K + c ^ 2 * K)
      (g := fun u => (2 * c) * (w u * K))
      ((((hw.pow 2).mul continuous_const).add continuous_const).intervalIntegrable _ _)
      ((continuous_const.mul (hw.mul continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun u => w u ^ 2 * K) (g := fun _ => c ^ 2 * K)
      (((hw.pow 2).mul continuous_const).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end MatrixChaos
