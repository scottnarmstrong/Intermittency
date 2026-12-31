module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MatrixChaos.Separable.Var.SpatialL2
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Common.Euler.L2.Limit

/-! Spatial convergence of Euler sums from square-integrable, centred local errors. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Noise

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S} [IsFiniteMeasure μ]

private theorem integral_sq_sum_of_condExp_zero
    (ℱ : Filtration ℕ mΩ) (e : ℕ → Ω → ℝ)
    (hm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (e j))
    (hL : ∀ j, MemLp (e j) 2 P)
    (hc : ∀ j, P[e j | ℱ j] =ᵐ[P] 0) (n : ℕ) :
    (∫ ω, (∑ j ∈ Finset.range n, e j ω) ^ 2 ∂P) =
      ∑ j ∈ Finset.range n, ∫ ω, e j ω ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T (ω : Ω) : ℝ := ∑ j ∈ Finset.range n, e j ω
    have hT : MemLp T 2 P := memLp_finsetSum _ (fun j _ => hL j)
    have hTm : StronglyMeasurable[ℱ n] T :=
      (Finset.range n).stronglyMeasurable_fun_sum fun j hj =>
        (hm j).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
    have hprod := hT.integrable_mul (hL n)
    have hcross : ∫ ω, T ω * e n ω ∂P = 0 := by
      rw [← integral_condExp (ℱ.le n)]
      exact (integral_congr_ae
        ((condExp_mul_of_stronglyMeasurable_left hTm hprod ((hL n).integrable one_le_two)).trans
          ((Filter.EventuallyEq.rfl (f := T)).mul (hc n)))).trans (by simp)
    rw [Finset.sum_range_succ]
    simp only [Finset.sum_range_succ]
    change (∫ ω, (T ω + e n ω) ^ 2 ∂P) = _
    simp_rw [add_sq]
    have hi : Integrable (fun ω => 2 * T ω * e n ω) P :=
      (hT.const_mul 2).integrable_mul (hL n)
    calc
      _ = (∫ ω, T ω ^ 2 ∂P) + (∫ ω, 2 * T ω * e n ω ∂P) + (∫ ω, e n ω ^ 2 ∂P) :=
        (integral_add (hT.integrable_sq.add hi) (hL n).integrable_sq).trans
          (congrArg (· + ∫ ω, e n ω ^ 2 ∂P) (integral_add hT.integrable_sq hi))
      _ = _ := by
        have htwice : (∫ ω, 2 * T ω * e n ω ∂P) = 0 := by
          simp only [mul_assoc, integral_const_mul, hcross, mul_zero]
        rw [htwice, add_zero, ih]

/-- On each grid the pairing error is a finite sum of adapted, centred local errors
at each spatial point. A uniform bound tending to zero for the sum of their
second moments gives convergence in measure of the spatial pairings. -/
theorem tendstoInMeasure_integral_of_grid_errors
    (N : ℕ → ℕ) (ℱ : ℕ → Filtration ℕ mΩ)
    (e : ℕ → ℕ → Ω → S → ℝ) (U : ℕ → Ω → ℝ) (J : Ω → ℝ)
    (hm : ∀ n j, Measurable (Function.uncurry (e n j)))
    (ha : ∀ n j x, StronglyMeasurable[ℱ n (j + 1)] (fun ω => e n j ω x))
    (hL : ∀ n j x, MemLp (fun ω => e n j ω x) 2 P)
    (hc : ∀ n j x, P[(fun ω => e n j ω x) | ℱ n j] =ᵐ[P] 0)
    (herror : ∀ n, (fun ω => U n ω - J ω) =ᵐ[P]
      fun ω => ∫ x, ∑ j ∈ Finset.range (N n), e n j ω x ∂μ)
    {B : ℕ → ℝ} (hB : ∀ n x,
      (∑ j ∈ Finset.range (N n), ∫ ω, e n j ω x ^ 2 ∂P) ≤ B n)
    (hlim : Tendsto B atTop (𝓝 0)) :
    TendstoInMeasure P U atTop J := by
  let F (n : ℕ) (ω : Ω) (x : S) := ∑ j ∈ Finset.range (N n), e n j ω x
  have hFm (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    Finset.measurable_fun_sum _ fun j _ => hm n j
  have hFB (n : ℕ) (x : S) : (∫ ω, F n ω x ^ 2 ∂P) ≤ B n :=
    (integral_sq_sum_of_condExp_zero (ℱ n) (fun j ω => e n j ω x)
      (fun j => ha n j x) (fun j => hL n j x) (fun j => hc n j x) _).le.trans (hB n x)
  have hFL (n : ℕ) : MemLp (Function.uncurry (F n)) 2 (P.prod μ) :=
    Separable.memLp_two_prod_of_integral_sq_le (hFm n)
      (fun x => memLp_finsetSum _ (fun j _ => hL n j x)) (hFB n)
  have hI (n : ℕ) := Energy.memLp_spatialIntegral (P := P) (μ := μ)
    (q := 2) (by norm_num) (hFm n) (by simpa using hFL n)
  have hb (n : ℕ) :
      (∫ ω, (∫ x, F n ω x ∂μ) ^ 2 ∂P) ≤ (μ.real Set.univ) ^ 2 * B n := by
    have hfi : Integrable (fun x => ∫ ω, F n ω x ^ 2 ∂P) μ :=
      ((hFL n).integrable_sq).integral_prod_right
    calc
      _ ≤ μ.real Set.univ * ∫ x, (∫ ω, F n ω x ^ 2 ∂P) ∂μ := by
        simpa [Real.rpow_two, sq_abs, show (2 : ℝ) - 1 = 1 by norm_num] using (hI n).2
      _ ≤ μ.real Set.univ * ∫ _ : S, B n ∂μ :=
        mul_le_mul_of_nonneg_left (integral_mono hfi (integrable_const _) (hFB n))
          (by positivity)
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
  have hLp (n : ℕ) : MemLp (fun ω => U n ω - J ω) 2 P :=
    (show MemLp (fun ω => ∫ x, F n ω x ∂μ) 2 P by simpa using (hI n).1).ae_eq
      (herror n).symm
  apply EulerL2.tendsto_eLpNorm_two_zero (.of_forall hLp)
  simp_rw [EulerL2.lpNorm_two_eq_sqrt_integral_sq (hLp _)]
  rw [← Real.sqrt_zero]
  apply Real.continuous_sqrt.continuousAt.tendsto.comp
  apply squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg (U n ω - J ω)) _
    (by simpa using (tendsto_const_nhds (x := (μ.real Set.univ) ^ 2)).mul hlim)
  intro n
  exact (integral_congr_ae ((herror n).mono fun _ h => congrArg (· ^ (2 : ℕ)) h)).le.trans (hb n)

end MatrixChaos.Noise
