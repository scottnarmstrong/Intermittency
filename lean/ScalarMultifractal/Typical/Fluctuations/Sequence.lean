module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import ScalarMultifractal.Typical.Fluctuations.ScalarTest
public import ScalarMultifractal.Typical.Height.Inviscid
public import ScalarMultifractal.Typical.Height.Trace
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Propagation.Law.BlockLen
import IntermittentField.Variance.Main.Cells
import Mathlib.Analysis.Calculus.MeanValue
import ScalarMultifractal.Typical.Fluctuations.EnergyMoments
import ScalarMultifractal.Typical.Fluctuations.Rates
import ScalarMultifractal.Typical.Fluctuations.Smooth
import ScalarMultifractal.Typical.Height.Limits
import ScalarMultifractal.Typical.Height.Mean

/-! # The inputs of the limit along a sequence of laws (Proposition 10.11, Steps 2 to 4)

Source: `sections/10b-heights.tex:135-145`. Along a sequence of laws with `γ → 0`, `H → ∞` and
`H = o(log h)`: the averages of `Y f(z_H(Y))` for smooth compactly supported `f`, first for the
energy of a direction and then for the trace, the total mass, and the exponential moments of
`z_H(Y)` under the weight `Y`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
  AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- **Smooth tests of the energy of a direction** along a sequence of laws. -/
theorem tendsto_direction_test (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ}
    (hκ : 2 / 3 < κ ∧ κ < 1) {γs : ℕ → ℝ} {Ms : ℕ → ABKModel d} {Ns : ℕ → ℕ}
    {μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar)
    (hrot : ∀ n, IsRotationInvariant (Ms n)) (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n))
    (hγ0 : Tendsto γs atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3) atTop atTop)
    (hlog : Tendsto (fun n ↦ (((Ns n : ℝ) - 2) * γs n * Real.log 3) /
      Real.log (blockLength κ (γs n))) atTop (𝓝 0))
    (ξ : {ξ : Vec d // vecNorm ξ = 1}) {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) :
    let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
    let c : ℝ := 2 / ((d : ℝ) + 2)
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      logTest f (c * H n) (Real.sqrt (2 * c * H n))
        (Height.cellDensity (some ξ) (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) -
        ∫ x, f x ∂gaussianReal 0 1| ∂(Ms n).P.toMeasure) atTop (𝓝 0) := by
  intro H c
  obtain ⟨j, C, R, γ₀, hC, hR, hγ₀, T⟩ := exists_smooth_test d hd cstar hcstar κ hκ hf hfc
  have hc : 0 < c := by positivity
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_error hd hκ hγ hγ0 hH hlog hC)
  rw [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hγ0.eventually_le_const hγ₀, eventually_le_scales hκ hγ hγ0 hH j,
    hH.eventually_ge_atTop (1 / (2 * c)),
    hH.eventually_ge_atTop (2 * R ^ 2 / c)] with n n1 n2 n3 n4
  change 1 / (2 * c) ≤ H n at n3
  change 2 * R ^ 2 / c ≤ H n at n4
  have hHn : 0 < H n := (show 0 < 1 / (2 * c) by positivity).trans_le n3
  refine T (γs n) (hγ n) n1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) (Ns n) n2 hHn ?_ ?_ ξ
  · rw [Real.one_le_sqrt]
    rw [div_le_iff₀ (by positivity)] at n3
    change 1 ≤ 2 * c * H n
    linarith
  · change R * Real.sqrt (2 * c * H n) ≤ c * H n
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ hc] at n4
    have := mul_le_mul_of_nonneg_right n4 (show 0 ≤ c * H n by positivity)
    linarith

/-- The trace and the directions, in one realization. -/
private theorem trace_test_le {I : Set (Fin d → ℤ)} (hI : I.Finite) {A : I → Mat d} {f : ℝ → ℝ}
    {L m σ a : ℝ} (hL : 0 ≤ L) (hσ : 0 < σ)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|)
    (h0 : ∀ i b, 0 ≤ Height.cellDensity (some (Height.coordDirection b)) (A i)) :
    |(cellAvg I fun i ↦ logTest f m σ (d * Height.cellDensity none (A i))) - d * a| ≤
      ∑ b : Fin d, |(cellAvg I fun i ↦
        logTest f m σ (Height.cellDensity (some (Height.coordDirection b)) (A i))) - a| +
        L * d * σ⁻¹ * cellAvg I fun i ↦ d * Height.cellDensity none (A i) := by
  have := hI.fintype
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [crvar2_cellAvg_eq, logTest]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set Y : I → ℝ := fun i ↦ d * Height.cellDensity none (A i) with hY
  set y : I → Fin d → ℝ := fun i b ↦ Height.cellDensity (some (Height.coordDirection b))
    (A i) with hy
  have hs (i : I) : Y i = ∑ b, y i b := by
    simp only [hY, hy, Height.cellDensity_none]
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hle (i : I) (b : Fin d) : y i b ≤ Y i := by
    rw [hs]
    exact Finset.single_le_sum (f := y i) (fun b _ ↦ h0 i b) (Finset.mem_univ b)
  have hcell (i : I) : |logTest f m σ (Y i) - ∑ b, logTest f m σ (y i b)| ≤ L * d * σ⁻¹ * Y i := by
    have e : logTest f m σ (Y i) - ∑ b, logTest f m σ (y i b) =
        ∑ b, y i b * (f ((Real.log (Y i) - m) / σ) - f ((Real.log (y i b) - m) / σ)) := by
      simp only [logTest, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hs]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (L * σ⁻¹ * Y i) fun b _ ↦ ?_).trans_eq ?_)
    · rcases (h0 i b).eq_or_lt with h | h
      · have h' : y i b = 0 := h.symm
        have : 0 ≤ Y i := h'.symm.le.trans (hle i b)
        rw [h', zero_mul, abs_zero]
        positivity
      · change 0 < y i b at h
        have hYi := h.trans_le (hle i b)
        have h1 : |Real.log (Y i) - Real.log (y i b)| ≤ Y i / y i b := by
          rw [← Real.log_div hYi.ne' h.ne',
            abs_of_nonneg (Real.log_nonneg ((one_le_div h).2 (hle i b)))]
          exact Real.log_le_self (by positivity)
        rw [abs_mul, abs_of_pos h]
        calc _ ≤ y i b * (L * |(Real.log (Y i) - m) / σ - (Real.log (y i b) - m) / σ|) :=
               mul_le_mul_of_nonneg_left (hf _ _) h.le
          _ = y i b * (L * σ⁻¹) * |Real.log (Y i) - Real.log (y i b)| := by
              rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hσ]
              ring
          _ ≤ y i b * (L * σ⁻¹) * (Y i / y i b) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by field_simp
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  have h1 : |(cellAvg I fun i ↦ logTest f m σ (Y i)) - ∑ b, cellAvg I fun i ↦
    logTest f m σ (y i b)| ≤ L * d * σ⁻¹ * cellAvg I Y := by
    simp only [crvar2_cellAvg_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ by positivity),
      mul_left_comm, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hcell i)) (by positivity)
  have h2 : |(∑ b, cellAvg I fun i ↦ logTest f m σ (y i b)) - d * a| ≤
    ∑ b, |(cellAvg I fun i ↦ logTest f m σ (y i b)) - a| := by
    have : (d : ℝ) * a = ∑ _b : Fin d, a := by simp
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  linarith [abs_sub_le (cellAvg I fun i ↦ logTest f m σ (Y i)) (∑ b, cellAvg I fun i ↦
    logTest f m σ (y i b)) (d * a)]

/-- **The total mass** along a sequence of laws. -/
theorem tendsto_total_mass (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γs : ℕ → ℝ} {Ms : ℕ → ABKModel d} {Ns : ℕ → ℕ}
    {μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hN : ∀ n, 2 ≤ Ns n)
    (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar) (hrot : ∀ n, IsRotationInvariant (Ms n))
    (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n))
    (hγ0 : Tendsto γs atTop (𝓝 0)) (s : Option {ξ : Vec d // vecNorm ξ = 1}) {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) -
        k| ∂(Ms n).P.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C, γ₀, hC, hγ₀, T⟩ := Height.exists_inviscid_mean d hd cstar hcstar
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal k * ENNReal.ofReal (C * (2 * γs n ^ (1 / 8 : ℝ)))) atTop
    (𝓝 0) := by
    have h2 := (((hγ0.rpow_const (p := 1 / 8) (.inr (by norm_num))).const_mul 2).const_mul C)
    rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal k)
      ((ENNReal.continuous_ofReal.tendsto _).comp h2) (.inr ENNReal.ofReal_ne_top)
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hγ0.eventually_le_const hγ₀, hγ0.eventually_le_const one_pos] with n n1 n2
  have := (finite_cellIndex d (-(Ns n : ℤ)) (-2)).fintype
  have h4 := T (γs n) (hγ n) n1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s (-(Ns n : ℤ))
    (by have := hN n; omega)
  calc _ = ENNReal.ofReal k * ∫⁻ ω, ENNReal.ofReal
         |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
        Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) -
          1| ∂(Ms n).P.toMeasure := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul hk]
        congr 1
        rw [← abs_of_nonneg hk, ← abs_mul, abs_of_nonneg hk]
        simp only [crvar2_cellAvg_eq, ← Finset.mul_sum]
        congr 1
        ring
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (h4.trans (ENNReal.ofReal_le_ofReal ?_))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rate_le (hγ n) n2).2.2.2 hC.le

/-- **Smooth tests of the trace** along a sequence of laws. -/
theorem tendsto_trace_test (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {κ : ℝ}
    (hκ : 2 / 3 < κ ∧ κ < 1) {γs : ℕ → ℝ} {Ms : ℕ → ABKModel d} {Ns : ℕ → ℕ}
    {μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hN : ∀ n, 2 ≤ Ns n)
    (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar)
    (hrot : ∀ n, IsRotationInvariant (Ms n)) (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n))
    (hγ0 : Tendsto γs atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3) atTop atTop)
    (hlog : Tendsto (fun n ↦ (((Ns n : ℝ) - 2) * γs n * Real.log 3) /
      Real.log (blockLength κ (γs n))) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f) :
    let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
    let c : ℝ := 2 / ((d : ℝ) + 2)
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      logTest f (c * H n) (Real.sqrt (2 * c * H n))
        (d * Height.cellDensity none (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) -
        d * ∫ x, f x ∂gaussianReal 0 1| ∂(Ms n).P.toMeasure) atTop (𝓝 0) := by
  intro H c
  have hc : 0 < c := by positivity
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * |x - y| := by
    obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (by simp)
    exact ⟨L, L.2, fun x y ↦ by simpa [Real.dist_eq] using hL.dist_le_mul x y⟩
  obtain ⟨γ₀, hγ₀, T⟩ := Height.exists_inviscid_measurable_nonneg d hd cstar hcstar
  have hdir (b : Fin d) := tendsto_direction_test hd hcstar hκ hγ hM hrot hμ hγ0 hH hlog
    (Height.coordDirection b) hf hfc
  have hmass := tendsto_total_mass hd hcstar hN hγ hM hrot hμ hγ0 none (Nat.cast_nonneg (α := ℝ) d)
  have hsig : Tendsto (fun n ↦ L * d * (Real.sqrt (2 * c * H n))⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.sqrt (2 * c * H n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hH.const_mul_atTop (by positivity : 0 < 2 * c))
    simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (L * d)
  have hlim : Tendsto (fun n ↦
    ∑ b : Fin d, ∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      logTest f (c * H n) (Real.sqrt (2 * c * H n))
        (Height.cellDensity (some (Height.coordDirection b))
        (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) -
          ∫ x, f x ∂gaussianReal 0 1| ∂(Ms n).P.toMeasure +
      ENNReal.ofReal (L * d * (Real.sqrt (2 * c * H n))⁻¹) * (1 + ENNReal.ofReal d)) atTop
        (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun b _ ↦ hdir b
    have h2 := ENNReal.Tendsto.mul_const (b := 1 + ENNReal.ofReal d)
      ((ENNReal.continuous_ofReal.tendsto _).comp hsig)
      (.inr (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hγ0.eventually_le_const hγ₀, hH.eventually_gt_atTop 0,
    (ENNReal.tendsto_nhds_zero.1 hmass) 1 one_pos] with n n1 n2 n3
  change 0 < H n at n2
  have hσ : 0 < Real.sqrt (2 * c * H n) := Real.sqrt_pos.2 (by positivity)
  have hfin := finite_cellIndex d (-(Ns n : ℤ)) (-2)
  have := hfin.fintype
  have hT := T (γs n) (hγ n) n1 (Ms n) (hM n) (hrot n) (μs n) (hμ n)
  have hnn : ∀ᵐ ω ∂(Ms n).P.toMeasure, ∀ b : Fin d, ∀ y : cellIndex d (-(Ns n : ℤ)) (-2),
      0 ≤ Height.cellDensity (some (Height.coordDirection b))
        (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω) :=
    ae_all_iff.2 fun b ↦ (hT (some (Height.coordDirection b))).2.mono fun ω hω y ↦ hω _ y
  have mdir (b : Fin d) : Measurable fun ω ↦
    ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      logTest f (c * H n) (Real.sqrt (2 * c * H n))
        (Height.cellDensity (some (Height.coordDirection b))
        (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) - ∫ x, f x ∂gaussianReal 0 1| := by
    have m1 (y : cellIndex d (-(Ns n : ℤ)) (-2)) := (hT (some (Height.coordDirection b))).1
      (-(Ns n : ℤ)) y
    exact (continuous_abs.measurable.comp ((Height.measurable_cellAvg hfin fun y ↦
      (m1 y).mul (hf.continuous.measurable.comp
      (((Real.measurable_log.comp (m1 y)).sub_const _).div_const _))).sub_const _)).ennreal_ofReal
  set σ := Real.sqrt (2 * c * H n)
  have hK : 0 ≤ L * d * σ⁻¹ := by positivity
  calc _ ≤ ∫⁻ ω, (∑ b : Fin d, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
        logTest f (c * H n) σ (Height.cellDensity (some (Height.coordDirection b))
          (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω))) -
          ∫ x, f x ∂gaussianReal 0 1| + ENNReal.ofReal (L * d * σ⁻¹) *
            (ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
            d * Height.cellDensity none (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) - d| +
              ENNReal.ofReal d)) ∂(Ms n).P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hnn] with ω hω
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _,
          ← ENNReal.ofReal_add (abs_nonneg _) (Nat.cast_nonneg d),
          ← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((trace_test_le hfin hL0 hσ hL fun y b ↦ hω b y).trans
          (add_le_add le_rfl ?_))
        exact mul_le_mul_of_nonneg_left
          (by linarith [le_abs_self ((cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
          d * Height.cellDensity none (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) - d)]) hK
    _ = _ + ENNReal.ofReal (L * d * σ⁻¹) *
      (∫⁻ ω, ENNReal.ofReal |(cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
            d * Height.cellDensity none (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) -
              d| ∂(Ms n).P.toMeasure + ENNReal.ofReal d) := by
        rw [lintegral_add_left (Finset.measurable_fun_sum _ fun b _ ↦ mdir b),
          lintegral_finsetSum _ fun b _ ↦ mdir b,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add n3 le_rfl))

/-- One cell: the weight `y e^{t (log y - m)}` is a power. -/
private theorem mul_exp_eq_rpow {y t m : ℝ} (hy : 0 ≤ y) (ht : 1 + t ≠ 0) :
    y * Real.exp (t * (Real.log y - m)) = Real.exp (-(t * m)) * y ^ (1 + t) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Real.zero_rpow ht, zero_mul, mul_zero]
  · rw [Real.rpow_add hy, Real.rpow_one, Real.rpow_def_of_pos hy, mul_sub, sub_eq_add_neg,
      Real.exp_add, mul_comm (Real.log y) t]
    ring

/-- **The exponential moments** of the standardized log density along a sequence of laws. -/
theorem exists_exponential_bound (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {κ : ℝ}
    (hκ : 2 / 3 < κ ∧ κ < 1) {γs : ℕ → ℝ} {Ms : ℕ → ABKModel d} {Ns : ℕ → ℕ}
    {μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hN : ∀ n, 2 ≤ Ns n)
    (hγ : ∀ n, 0 < γs n)
    (hM : ∀ n, IsShellModel (Ms n) (γs n) cstar)
    (hrot : ∀ n, IsRotationInvariant (Ms n)) (hμ : ∀ n, IsEnergyMeasure (Ms n) 0 (μs n))
    (hγ0 : Tendsto γs atTop (𝓝 0))
    (hH : Tendsto (fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3) atTop atTop)
    (hlog : Tendsto (fun n ↦ (((Ns n : ℝ) - 2) * γs n * Real.log 3) /
      Real.log (blockLength κ (γs n))) atTop (𝓝 0))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {k : ℝ} (hk : 1 ≤ k) :
    let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
    let c : ℝ := 2 / ((d : ℝ) + 2)
    ∃ B : ℝ, ∀ᶠ n in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      logTest (fun z ↦ Real.exp z + Real.exp (-z)) (c * H n) (Real.sqrt (2 * c * H n))
        (k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)))
          ∂(Ms n).P.toMeasure ≤ ENNReal.ofReal B := by
  intro H c
  have hc : 0 < c := by positivity
  obtain ⟨C, γ₁, hC, hγ₁, T1⟩ := Height.exists_inviscid_moment d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, T2⟩ := Height.exists_inviscid_measurable_nonneg d hd cstar hcstar
  have hh := pglaw_blockLength_atTop (by linarith [hκ.1] : 0 < κ) hγ hγ0
  refine ⟨2 * (k ^ (2 : ℝ) * Real.exp (1 / 2 + 2 * C)), ?_⟩
  filter_upwards [hγ0.eventually_le_const hγ₁, hγ0.eventually_le_const hγ₂,
    hH.eventually_ge_atTop (8 / c), hh.eventually_ge_atTop 3,
    hlog.eventually_le_const one_pos] with n n1 n2 n3 n4 n5
  change 8 / c ≤ H n at n3
  change H n / _ ≤ 1 at n5
  have hHn : 0 < H n := (show 0 < 8 / c by positivity).trans_le n3
  set h : ℝ := (blockLength κ (γs n) : ℝ)
  have hHh : H n ≤ h := by
    rw [div_le_one (Real.log_pos (by linarith))] at n5
    exact n5.trans (Real.log_le_self (by linarith))
  set σ := Real.sqrt (2 * c * H n)
  have hσ2 : σ ^ 2 = 2 * c * H n := Real.sq_sqrt (by positivity)
  have hσ4 : 4 ≤ σ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_le_iff₀ hc] at n3
    linarith
  have hσ : 0 < σ := by linarith
  have hfin := finite_cellIndex d (-(Ns n : ℤ)) (-2)
  have := hfin.fintype
  obtain ⟨mY, hY⟩ := T2 (γs n) (hγ n) n2 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s
  have key (t : ℝ) (ht : t = σ⁻¹ ∨ t = -σ⁻¹)
    : ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      Real.exp (-(t * (c * H n))) *
        (k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) ^ (1 + t))
        ∂(Ms n).P.toMeasure ≤ ENNReal.ofReal (k ^ (2 : ℝ) * Real.exp (1 / 2 + 2 * C)) := by
    have hi : σ⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hσ (by norm_num)]; linarith
    have hi0 : 0 < σ⁻¹ := inv_pos.2 hσ
    have ht1 : -(1 / 4) ≤ t ∧ t ≤ 1 / 4 := by rcases ht with rfl | rfl <;> constructor <;> linarith
    have ht2 : t ^ 2 * (2 * c * H n) = 1 := by
      have : t ^ 2 = (σ ^ 2)⁻¹ := by rcases ht with rfl | rfl <;> simp
      rw [this, hσ2, inv_mul_cancel₀ (by positivity)]
    have h1 :=
      (T1 (γs n) (hγ n) n1 (Ms n) (hM n) (hrot n) (μs n) (hμ n) s (Ns n) (hN n) (1 + t) (by
      linarith [ht1.1]) (by linarith [ht1.2])).2
    have hK : 0 ≤ Real.exp (-(t * (c * H n))) * k ^ (1 + t) := by positivity
    calc _ = ENNReal.ofReal (Real.exp (-(t * (c * H n))) * k ^ (1 + t)) * ∫⁻ ω, ENNReal.ofReal
           (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
          Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω) ^ (1 + t))
            ∂(Ms n).P.toMeasure := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae ?_
          filter_upwards [hY] with ω hω
          rw [← ENNReal.ofReal_mul hK]
          congr 1
          simp only [crvar2_cellAvg_eq]
          rw [mul_left_comm (Real.exp (-(t * (c * H n))) * k ^ (1 + t))]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Real.mul_rpow (by linarith) (hω _ y), mul_assoc]
      _ ≤ ENNReal.ofReal (Real.exp (-(t * (c * H n))) * k ^ (1 + t)) *
          ENNReal.ofReal (Real.exp (c * ((1 + t) * (1 + t - 1)) * H n + C * (1 + H n / h))) :=
            mul_le_mul' le_rfl h1
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul hK]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : k ^ (1 + t) ≤ k ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk (by linarith [ht1.2])
          have h3 : H n / h ≤ 1 := (div_le_one (by linarith)).2 hHh
          have h4 : Real.exp (-(t * (c * H n))) * Real.exp (c * ((1 + t) * (1 + t - 1)) * H n + C *
            (1 + H n / h)) ≤ Real.exp (1 / 2 + 2 * C) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have h5 := mul_le_mul_of_nonneg_left h3 hC.le
            linarith
          calc _ = k ^ (1 + t) *
                 (Real.exp (-(t * (c * H n))) * Real.exp (c * ((1 + t) * (1 + t - 1)) * H n + C *
                 (1 + H n / h))) := by ring
            _ ≤ _ := mul_le_mul h2 h4 (by positivity) (by positivity)
  have mk (t : ℝ) : Measurable fun ω ↦
    ENNReal.ofReal (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
      Real.exp (-(t * (c * H n))) *
        (k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) ^ (1 + t)) :=
    (Height.measurable_cellAvg hfin fun y ↦ (((mY _ y).const_mul k).pow_const _).const_mul
      _).ennreal_ofReal
  have hi : σ⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hσ (by norm_num)]; linarith
  have hi0 : 0 < σ⁻¹ := inv_pos.2 hσ
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
          Real.exp (-(σ⁻¹ * (c * H n))) *
            (k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) ^ (1 + σ⁻¹)) +
        ENNReal.ofReal (cellAvg (cellIndex d (-(Ns n : ℤ)) (-2)) fun y ↦
          Real.exp (-(-σ⁻¹ * (c * H n))) *
            (k * Height.cellDensity s (Height.cellTensor (μs n) (-(Ns n : ℤ)) y ω)) ^ (1 + -σ⁻¹)))
            ∂(Ms n).P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hY] with ω hω
        refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
        congr 1
        simp only [crvar2_cellAvg_eq, ← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hy := mul_nonneg (show 0 ≤ k by linarith) (hω (-(Ns n : ℤ)) y)
        rw [← mul_exp_eq_rpow hy (by linarith), ← mul_exp_eq_rpow hy (by linarith), ← mul_add,
          logTest, div_eq_inv_mul, neg_mul]
    _ ≤ _ := by
        rw [lintegral_add_left (mk _), two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add (key _ (.inl rfl)) (key _ (.inr rfl))

end ScalarMultifractal.Typical.Fluctuations
