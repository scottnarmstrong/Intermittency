module

public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! # Square-integrable real martingale convergence -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝒢 : Filtration ℕ mΩ} {u : ℕ → Ω → ℝ}

private theorem martingale_sq_sub [IsProbabilityMeasure P] {n m : ℕ} (hmn : n ≤ m) (hu : Martingale u 𝒢 P)
    (hLp : ∀ n, MemLp (u n) 2 P) :
    (∫ ω, (u m ω - u n ω) ^ 2 ∂P) =
      (∫ ω, u m ω ^ 2 ∂P) - ∫ ω, u n ω ^ 2 ∂P := by
  have hint : Integrable (fun ω => u n ω * u m ω) P := (hLp n).integrable_mul (hLp m)
  have heq : (∫ ω, u n ω * u m ω ∂P) = ∫ ω, u n ω * u n ω ∂P := by
    calc
      _ = ∫ ω, P[u n * u m | 𝒢 n] ω ∂P := (integral_condExp (𝒢.le n)).symm
      _ = ∫ ω, u n ω * u n ω ∂P := by
        apply integral_congr_ae
        exact (condExp_mul_of_stronglyMeasurable_left (hu.stronglyMeasurable n) hint
          (hu.integrable m)).trans
            ((hu.condExp_ae_eq hmn).mono fun ω hω => congrArg (u n ω * ·) hω)
  have hs (k : ℕ) : Integrable (fun ω => u k ω ^ 2) P := by
    simp only [pow_two]
    exact (hLp k).integrable_mul (hLp k)
  simp_rw [show ∀ ω, (u m ω - u n ω) ^ 2 =
    (u m ω ^ 2 + u n ω ^ 2) - 2 * (u n ω * u m ω) from fun ω => by ring]
  have hsub := integral_sub ((hs m).add (hs n)) (hint.const_mul 2)
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add (hs m) (hs n), integral_const_mul, heq]
  simp only [← pow_two]
  ring

private theorem eLpNorm_two_eq_ofReal_sqrt {v : Ω → ℝ} (hv : MemLp v 2 P) :
    eLpNorm v 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, v ω ^ 2 ∂P)) := by
  rw [hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, Real.rpow_natCast, sq_abs]

/-- A real martingale with uniformly bounded second moments converges in L² and almost surely. -/
theorem martingale_tendsto_two [IsProbabilityMeasure P] (hu : Martingale u 𝒢 P)
    (hLp : ∀ n, MemLp (u n) 2 P) {C : ℝ} (hC : ∀ n, ∫ ω, u n ω ^ 2 ∂P ≤ C) :
    MemLp (𝒢.limitProcess u P) 2 P ∧
      Tendsto (fun n => eLpNorm (u n - 𝒢.limitProcess u P) 2 P) atTop (𝓝 0) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => u n ω) atTop (𝓝 (𝒢.limitProcess u P ω)) := by
  let a := fun n => ∫ ω, u n ω ^ 2 ∂P
  have ha : Monotone a := fun n m hnm => by
    apply sub_nonneg.mp
    rw [← martingale_sq_sub hnm hu hLp]
    exact integral_nonneg fun ω => sq_nonneg _
  have habdd : BddAbove (Set.range a) := ⟨C, Set.forall_mem_range.mpr hC⟩
  have hbound n : eLpNorm (u n) 2 P ≤ ENNReal.ofReal (Real.sqrt C) := by
    rw [eLpNorm_two_eq_ofReal_sqrt (hLp n)]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hC n))
  have hL := hu.submartingale.memLp_limitProcess hbound
  have hae := hu.submartingale.ae_tendsto_limitProcess
    (fun n => (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (hbound n))
  refine ⟨hL, ?_, hae⟩
  have htail n : eLpNorm (u n - 𝒢.limitProcess u P) 2 P ≤
      ENNReal.ofReal (Real.sqrt ((⨆ k, a k) - a n)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := fun m => u n - u m)
      (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
      (fun m => ((hLp n).sub (hLp m)).aestronglyMeasurable)
      ((hLp n).sub hL).aestronglyMeasurable ?_
    · rw [eLpNorm_two_eq_ofReal_sqrt ((hLp n).sub (hLp m))]
      apply ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
      simp only [Pi.sub_apply]
      simp_rw [show ∀ ω, (u n ω - u m ω) ^ 2 = (u m ω - u n ω) ^ 2 from fun ω => by ring]
      rw [martingale_sq_sub hm hu hLp]
      exact sub_le_sub_right (le_ciSup habdd m) _
    · filter_upwards [hae] with ω hω
      exact tendsto_const_nhds.sub hω
  have hh : Tendsto (fun n => (⨆ k, a k) - a n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ⨆ k, a k)).sub (tendsto_atTop_ciSup ha habdd)
  have hlim : Tendsto (fun n => ENNReal.ofReal (Real.sqrt ((⨆ k, a k) - a n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp hh)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) htail

end MatrixChaos.Triadic
