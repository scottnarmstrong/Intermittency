module

public import MatrixChaos.Spectra.TiltAssembly.FrameLog
public import MatrixChaos.Frozen.Defs.closedCube
import MatrixChaos.Spectra.TiltAssembly.Cells
import MatrixChaos.Frozen.lintegral_iSup_opNorm_sepChaos_le
import MatrixChaos.Energy.Pair.Near
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Linear growth in time of the QR log-lengths, uniformly over a cube (`12-spectra.tex:161`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set TopologicalSpace Filter
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

open Addresses

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ₀ : Matrix (Fin d) (Fin d) ℝ}

/-- Cells `d` triadic generations finer than `n` lie in the balls of radius `e^{-n}` about their
centres. -/
private theorem triadicCell_subset_ball (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) (k : TriadicIndex d (n + d)) :
    triadicCell a hr (n + d) k ⊆ Metric.ball (triadicCenter a r (n + d) k)
      (Real.exp (-(n : ℝ))) := by
  intro x hx
  refine Metric.mem_ball.2 ((dist_le_triadicCell_side_diagonal hx
    (triadicCenter_mem_cell a hr _ k)).trans_lt ?_)
  have h₁ : Real.sqrt d < 3 ^ d := by
    refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩).trans_lt
      (show (d : ℝ) < 3 ^ d by exact_mod_cast Nat.lt_pow_self (by norm_num))
    exact le_self_pow₀ (by exact_mod_cast hd) two_ne_zero
  have h₂ : Real.exp n ≤ 3 ^ n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le n
  rw [Real.exp_neg, pow_add]
  calc
    Real.sqrt d * (r / (3 ^ n * 3 ^ d)) ≤ Real.sqrt d * (1 / (3 ^ n * 3 ^ d)) := by gcongr
    _ < 3 ^ d * (1 / (3 ^ n * 3 ^ d)) := by gcongr
    _ = (3 ^ n)⁻¹ := by field_simp
    _ ≤ (Real.exp n)⁻¹ := by gcongr

private theorem tsum_exp_neg_ne_top (K : ℝ≥0∞) (hK : K ≠ ⊤) :
    (∑' n : ℕ, K * ENNReal.ofReal (Real.exp (-(n : ℝ)))) ≠ ⊤ := by
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
    Real.summable_exp_neg_nat]
  exact ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top

/-- Almost surely the operator norm of the smooth version grows at most exponentially on a cube of
side at most one. The union bound is over the triadic cells at depth `n + d`. -/
private theorem ae_eventually_opNorm_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hE' : IsSmoothContVersion hX β E') (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedCube a r hr,
      matrixOpNorm (E' n ω x) ≤ Real.exp (lam * n) := by
  obtain ⟨C, hC⟩ := lintegral_iSup_opNorm_sepChaos_le hd hS hΩ hβ k₀ (le_refl (1 : ℝ))
  have hc (t : ℝ≥0) (ω : Ω) : Continuous (E' t ω) :=
    continuous_matrix fun i j => (hE'.2.1 t ω i j).continuous
  let b := β ^ 2 * tensorAExp d σS2 σΩ2 1
  let lam := |b| + d * Real.log 3 + 1
  have hlam : 0 ≤ lam := by positivity
  let z := denseSeq (EuclideanSpace ℝ (Fin d))
  let F (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (matrixOpNorm (E' n ω x))
  let c (n : ℕ) (k : TriadicIndex d (n + d)) := triadicCenter a r (n + d) k
  let ρ (n : ℕ) := Real.exp (-(n : ℝ))
  let S (n : ℕ) (ω : Ω) := ∑ k, ⨆ i, (Metric.ball (c n k) (ρ n)).indicator (F n ω) (z i)
  have hopc : Continuous (matrixOpNorm : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
    Energy.continuous_energyPair_matrixOpNorm
  have hSm (n : ℕ) : Measurable (S n) := by
    refine Finset.measurable_fun_sum _ fun k _ => Measurable.iSup fun i => ?_
    by_cases hi : z i ∈ Metric.ball (c n k) (ρ n)
    · simp only [indicator_of_mem hi]
      exact (hopc.measurable.comp ((hE'.1.2.2.1 n).comp
        (measurable_id.prodMk measurable_const))).ennreal_ofReal
    · simp only [indicator_of_notMem hi]
      exact measurable_const
  have hSint (n : ℕ) : (∫⁻ ω, S n ω ∂P) ≤
      (3 ^ (n + d)) ^ d * ENNReal.ofReal (C * Real.exp (b * n)) := by
    have hterm (k : TriadicIndex d (n + d)) :
        (∫⁻ ω, ⨆ i, (Metric.ball (c n k) (ρ n)).indicator (F n ω) (z i) ∂P) ≤
          ENNReal.ofReal (C * Real.exp (b * n)) := by
      refine (lintegral_mono fun ω => ?_).trans
        (hC φ hk₀ P X hX E' hE'.1.2.2 hc n (c n k) 1 one_pos le_rfl).1
      refine iSup_le fun i => ?_
      by_cases hi : z i ∈ Metric.ball (c n k) (ρ n)
      · rw [indicator_of_mem hi]
        simp only [Real.rpow_one, one_mul]
        exact le_iSup₂ (f := fun y (_ : y ∈ Metric.ball (c n k) (ρ n)) => F n ω y) (z i) hi
      · rw [indicator_of_notMem hi]
        exact zero_le
    have hm (k : TriadicIndex d (n + d)) : Measurable fun ω =>
        ⨆ i, (Metric.ball (c n k) (ρ n)).indicator (F n ω) (z i) := by
      refine Measurable.iSup fun i => ?_
      by_cases hi : z i ∈ Metric.ball (c n k) (ρ n)
      · simp only [indicator_of_mem hi]
        exact (hopc.measurable.comp ((hE'.1.2.2.1 n).comp
          (measurable_id.prodMk measurable_const))).ennreal_ofReal
      · simp only [indicator_of_notMem hi]
        exact measurable_const
    change (∫⁻ ω, ∑ k, _ ∂P) ≤ _
    rw [lintegral_finsetSum _ fun k _ => hm k]
    refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
    simp
  let K : ℝ≥0∞ := ENNReal.ofReal ((3 ^ d) ^ d * |C|)
  have hprob (n : ℕ) : P {ω | ENNReal.ofReal (Real.exp (lam * n)) ≤ S n ω} ≤
      K * ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
    refine (meas_ge_le_lintegral_div (hSm n).aemeasurable
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
    refine (hSint n).trans ?_
    rw [show ((3 : ℝ≥0∞) ^ (n + d)) ^ d = ENNReal.ofReal ((3 ^ (n + d)) ^ d) by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat], ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ((3 : ℝ) ^ n) ^ d = Real.exp (d * Real.log 3 * n) := by
      rw [← pow_mul, ← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_nat_mul,
        Real.log_exp]
      push_cast
      congr 1
      ring
    calc
      ((3 : ℝ) ^ (n + d)) ^ d * (C * Real.exp (b * n)) ≤
          ((3 : ℝ) ^ (n + d)) ^ d * (|C| * Real.exp (|b| * n)) := by
        gcongr
        · exact le_abs_self C
        · exact le_abs_self b
      _ = _ := by
        rw [pow_add, mul_pow, h3]
        rw [show lam * (n : ℝ) = |b| * n + d * Real.log 3 * n + n by dsimp only [lam]; ring,
          Real.exp_add, Real.exp_add, Real.exp_neg]
        field_simp
  refine ⟨lam, hlam, ?_⟩
  have hsum := ne_top_of_le_ne_top (tsum_exp_neg_ne_top K ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum hprob)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn x hx
  obtain ⟨k, hk⟩ := exists_mem_triadicCell a hr hx (n + d)
  have hxb := triadicCell_subset_ball (by omega) a hr hr1 n k hk
  have hclosed : IsClosed {y | matrixOpNorm (E' n ω y) ≤ Real.exp (lam * n)} :=
    isClosed_le (hopc.comp (hc n ω)) continuous_const
  refine closure_minimal ?_ hclosed
    ((denseRange_denseSeq (EuclideanSpace ℝ (Fin d))).open_subset_closure_inter
      Metric.isOpen_ball hxb)
  rintro _ ⟨hy, i, rfl⟩
  have h₁ : F n ω (z i) ≤ S n ω := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
      ⨆ i, (Metric.ball (c n k) (ρ n)).indicator (F n ω) (z i)) (fun _ _ => zero_le)
      (Finset.mem_univ k))
    refine le_trans ?_ (le_iSup _ i)
    rw [indicator_of_mem hy]
  have h₂ : F n ω (z i) ≤ ENNReal.ofReal (Real.exp (lam * n)) := h₁.trans (not_le.1 hn).le
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).1 h₂

/-- Almost surely the QR log-lengths grow at most linearly, uniformly on a cube of side at most
one: this is the bound `sup |L(n)| ≤ C n` of `12-spectra.tex:161`. -/
theorem ae_frameLog_growth (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2) (hβ : β ≠ 0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hE' : IsSmoothContVersion hX β E') (hΞ₀ : Ξ₀ ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ x ∈ closedCube a r hr,
      ‖frameLog hE' hΞ₀ n ω x‖ ≤ C * n := by
  obtain ⟨lam, hlam, H⟩ := ae_eventually_opNorm_le hd hS hΩ hβ hk₀ hE' a hr hr1
  let h := |β ^ 2 * tensorH σS2 σΩ2 / 2|
  have hd' : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨((d : ℝ) - 1) * (lam + h), by positivity, ?_⟩
  filter_upwards [H, ae_forall_frameLog_le hd hS hΩ hk₀ hE' hΞ₀] with ω hω hL
  filter_upwards [hω] with n hn x hx
  refine (hL n x).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd'
  have hsmul : matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x) =
      Real.exp (β ^ 2 * tensorH σS2 σΩ2 * (n : ℝ≥0) / 2) * matrixOpNorm (E' n ω x) := by
    rw [detOneFlow, matrixOpNorm, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rfl
  have hle : matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x) ≤ Real.exp ((lam + h) * n) := by
    rw [hsmul, show (lam + h) * (n : ℝ) = h * n + lam * n by ring, Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hn x hx) (norm_nonneg _) (Real.exp_nonneg _)
    rw [NNReal.coe_natCast, show β ^ 2 * tensorH σS2 σΩ2 * (n : ℝ) / 2 =
      β ^ 2 * tensorH σS2 σΩ2 / 2 * n by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg n)
  rcases (norm_nonneg _ : 0 ≤ matrixOpNorm (detOneFlow σS2 σΩ2 β E' n ω x)).eq_or_lt with h0 | h0
  · rw [show matrixOpNorm _ = 0 from h0.symm, Real.log_zero]
    positivity
  · exact (Real.log_le_iff_le_exp h0).2 hle

end MatrixChaos.Spectra
