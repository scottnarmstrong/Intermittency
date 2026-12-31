module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Pathwise integration against a continuous matrix path

The weighted integral is defined by ordinary integration by parts. The right-endpoint
samples of the path in that identity approximate its integral against the derivative of
the weight, uniformly on the cells of the partition.
-/

public section

open MeasureTheory Filter Topology Set
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The pathwise weighted integral, defined entrywise by integration by parts. -/
@[expose] noncomputable def wIntegral (w : ℝ → ℝ)
    (J : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) (r : ℝ≥0) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l => w r * J r k l - w 0 * J 0 k l -
    ∫ s in (0 : ℝ)..(r : ℝ), deriv w s * J s.toNNReal k l

private theorem wIntegral_grid_last (r : ℝ) {N : ℕ} (hN : 0 < N) :
    (N : ℝ) * r / N = r := by
  field_simp

private theorem wIntegral_grid_mesh (r : ℝ) :
    Tendsto (fun n : ℕ => r / (2 ^ n : ℕ)) atTop (𝓝 0) := by
  push_cast
  simpa only [← inv_pow, div_eq_mul_inv, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul r

private theorem wIntegral_sum_right {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 ^ n),
      (∫ s in ((j : ℝ) * r / (2 ^ n : ℕ))..(((j + 1 : ℕ) : ℝ) * r / (2 ^ n : ℕ)), f s) *
        g (((j + 1 : ℕ) : ℝ) * r / (2 ^ n : ℕ)))
      atTop (𝓝 (∫ s in (0 : ℝ)..r, f s * g s)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hf.norm).bddAbove
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans
    (hC ⟨0, ⟨le_rfl, hr⟩, rfl⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / ((C + 1) * (r + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 r) hg.continuousOn) η hη
  filter_upwards [(wIntegral_grid_mesh r).eventually_lt_const hδ] with n hn
  let N := 2 ^ n
  let t (j : ℕ) := (j : ℝ) * r / N
  have hN : 0 < N := by dsimp [N]; positivity
  have ht : Monotone t := fun i j hij =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hr) (by positivity)
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = r := wIntegral_grid_last r hN
  have hlen (j : ℕ) : t (j + 1) - t j = r / N := by
    dsimp [t]
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_mul, add_sub_cancel_left, one_mul]
  change dist (∑ j ∈ Finset.range N, (∫ s in t j..t (j + 1), f s) * g (t (j + 1))) _ < ε
  have hsum : (∑ j ∈ Finset.range N, ∫ s in t j..t (j + 1), f s * g s) =
      ∫ s in (0 : ℝ)..r, f s * g s := by
    rw [← ht0, ← htN]
    exact intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ => (hf.mul hg).intervalIntegrable (t j) (t (j + 1)))
  rw [dist_eq_norm, ← hsum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range N,
        ‖(∫ s in t j..t (j + 1), f s) * g (t (j + 1)) -
          ∫ s in t j..t (j + 1), f s * g s‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range N, (C * η) * (t (j + 1) - t j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j + 1 ≤ N := Finset.mem_range.mp hj
      have hle := ht (Nat.le_succ j)
      have hright : t (j + 1) ∈ Icc 0 r :=
        ⟨ht0 ▸ ht (Nat.zero_le _), htN ▸ ht hj'⟩
      have hleft : IntervalIntegrable (fun s => f s * g (t (j + 1))) volume (t j) (t (j + 1)) :=
        (hf.mul continuous_const).intervalIntegrable _ _
      have hrightInt : IntervalIntegrable (fun s => f s * g s) volume (t j) (t (j + 1)) :=
        (hf.mul hg).intervalIntegrable _ _
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hleft hrightInt]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hle)])
      intro s hs
      rw [uIoc_of_le hle] at hs
      have hs' : s ∈ Icc 0 r :=
        ⟨(ht0 ▸ ht (Nat.zero_le j)).trans hs.1.le, hs.2.trans hright.2⟩
      have hdist : dist (t (j + 1)) s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        exact (sub_le_sub_left hs.1.le _).trans_lt ((hlen j).symm ▸ hn)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hC ⟨s, hs', rfl⟩)
        (by simpa only [dist_eq_norm] using (hU _ hright _ hs' hdist).le)
        (norm_nonneg _) hC0
    _ = C * η * r := by
      simp only [hlen, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hN' : (N : ℝ) ≠ 0 := by positivity
      field_simp
    _ < ε := by
      dsimp [η]
      have hden : 0 < (C + 1) * (r + 1) := by positivity
      have hlt : C * r < (C + 1) * (r + 1) := by nlinarith only [hC0, hr]
      rw [show C * (ε / ((C + 1) * (r + 1))) * r =
        C * r / ((C + 1) * (r + 1)) * ε by ring]
      exact (mul_lt_mul_of_pos_right ((div_lt_one hden).2 hlt) hε).trans_eq (one_mul ε)

/-- Left-endpoint Riemann–Stieltjes sums converge to the pathwise weighted integral. -/
theorem tendsto_sum_smul_sub_wIntegral {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    {J : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ} (hJ : Continuous J) (r : ℝ≥0) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (2 ^ n),
        w ((j : ℝ≥0) * r / (2 ^ n : ℕ) : ℝ≥0) • (J (((j + 1 : ℕ) : ℝ≥0) * r / (2 ^ n : ℕ)) -
          J ((j : ℝ≥0) * r / (2 ^ n : ℕ))))
      atTop (𝓝 (wIntegral w J r)) := by
  refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun l => ?_
  let g (s : ℝ) := J s.toNNReal k l
  have hg : Continuous g :=
    ((continuous_apply l).comp ((continuous_apply k).comp hJ)).comp continuous_real_toNNReal
  have hw' : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hv := wIntegral_sum_right hw' hg r.coe_nonneg
  have h := (tendsto_const_nhds (x := w r * J r k l - w 0 * J 0 k l)).sub hv
  refine h.congr fun n => ?_
  let N := 2 ^ n
  let t (j : ℕ) := (j : ℝ≥0) * r / N
  have hN : 0 < N := by dsimp [N]; positivity
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t N = r := by
    apply NNReal.coe_injective
    exact wIntegral_grid_last r hN
  have hft (j : ℕ) : (∫ s in (t j : ℝ)..(t (j + 1) : ℝ), deriv w s) =
      w (t (j + 1)) - w (t j) :=
    intervalIntegral.integral_deriv_eq_sub
      (fun s _ => hw.differentiable (by decide) s) (hw'.intervalIntegrable _ _)
  change w r * J r k l - w 0 * J 0 k l -
      (∑ j ∈ Finset.range N, (∫ s in ((j : ℝ) * r / N)..(((j + 1 : ℕ) : ℝ) * r / N),
        deriv w s) * g (((j + 1 : ℕ) : ℝ) * r / N)) =
      (∑ j ∈ Finset.range N, w (t j) • (J (t (j + 1)) - J (t j))) k l
  have hcoe (j : ℕ) : (t j : ℝ) = (j : ℝ) * r / N := by simp [t]
  simp only [← hcoe, hft, g, Real.toNNReal_coe, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  have hs (M : ℕ) :
      (∑ j ∈ Finset.range M, w (t j) * (J (t (j + 1)) k l - J (t j) k l)) +
      (∑ j ∈ Finset.range M, (w (t (j + 1)) - w (t j)) * J (t (j + 1)) k l) =
      w (t M) * J (t M) k l - w (t 0) * J (t 0) k l := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith only [ih, show
        w (t M) * (J (t (M + 1)) k l - J (t M) k l) +
        (w (t (M + 1)) - w (t M)) * J (t (M + 1)) k l =
        w (t (M + 1)) * J (t (M + 1)) k l - w (t M) * J (t M) k l by ring]
  exact sub_eq_of_eq_add (by simpa only [htN, ht0, NNReal.coe_zero] using (hs N).symm)

end MatrixChaos
