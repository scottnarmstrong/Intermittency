module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.HomogDet.Transport
import IntermittentField.Exponents.Second.Pass2.Integrate
import ScalarMultifractal.Forced.Increments.Window
import ScalarMultifractal.Forced.UpperRate.Cells
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Oscillation.Depth.Moments
import ScalarMultifractal.Thin.Trees.Local
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Domain.CutoffBounds

/-!
# The annealed upper rate of the increments

`sections/14-forced.tex:108-114`, (e.fo.annealed): Lemma 11.6 of *The intermittent field* with a
window, Minkowski's inequality in `L^p(ℙ)` and the rates of the mean cell averages bound the mean of
the supremum of the increments over all directions and all radii of one triadic shell. The random
function `u` is arbitrary.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- `∑ (s+1) 3^{-s} 3^{bs/p} < ∞` for `b < p`. -/
private theorem tsum_weight_ne_top {b p : ℝ} (hp : 0 < p) (hb : b < p) :
    ∑' s : ℕ, ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ))) *
      (3 : ℝ≥0∞) ^ (b / p * s) ≠ ⊤ := by
  set q : ℝ := (3 : ℝ) ^ (b / p - 1) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith [(div_lt_one hp).2 hb])
  have hs : Summable fun s : ℕ ↦ ((s : ℝ) + 1) * q ^ s :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0.le])).add
      (summable_geometric_of_lt_one hq0.le hq1)).congr fun s ↦ by rw [pow_one, add_mul, one_mul]
  refine ne_of_eq_of_ne (tsum_congr fun s ↦ ?_) hs.tsum_ofReal_ne_top
  rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← Real.rpow_intCast, ← Real.rpow_add (by norm_num), hq, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
  congr 3
  push_cast
  ring

/-- **(e.fo.annealed), with rates.** Let `supp χ ⊆ □_{M-2}`. If the means of the averages of
`|(∇u)_Q|^p` over the cells of `□_{M-1}` have the upper rate `a < p`, the mean of the supremum of
`∫ χ |u(x + rv) - u(x)|^p` over all directions `v` and all radii `r ∈ [3^{M-N-1}, 3^{M-N})` is at
most `3^{-(p-a-ε)N}` for large `N`. -/
theorem eventually_lintegral_iSup_shell_increment_le (hd : 2 ≤ d) {u : Ω → Vec d → ℝ}
    (hu : Measurable (Function.uncurry u)) (huc : ∀ ω, Continuous (u ω)) {χ : Vec d → ℝ}
    (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {M : ℤ} (hM : tsupport χ ⊆ cube 0 (M - 2)) {p a : ℝ} (hp : 2 ≤ p)
    (hap : a < p)
    (hmean : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (M - 1)) fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (u ω)) ^ p) ∂μ ≤ 3 ^ ((a + ε) * N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, (⨆ (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ)
        (_ : r ∈ Set.Ico ((3 : ℝ) ^ (M - N - 1)) ((3 : ℝ) ^ (M - N))),
          ENNReal.ofReal (∫ x, χ x * |u ω (x + r • WithLp.ofLp v.1) - u ω x| ^ p)) ∂μ ≤
            3 ^ (-(p - a - ε) * N) := by
  intro ε hε
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, H⟩ := exists_window_increment_le_tsum d hd
  obtain ⟨B, hB⟩ := hχ.bounded_above_of_compact_support hχc
  set η : ℝ := min (ε / 2) ((p - a) / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (p - a) / 2 := min_le_right _ _
  set b : ℝ := a + η with hb
  have hbp : b < p := by linarith
  set w : ℕ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (((s : ℝ) + 1) * (3 : ℝ) ^ (-(s : ℤ))) with hw
  set T : ℝ≥0∞ := ∑' s : ℕ, w s * (3 : ℝ≥0∞) ^ (b / p * s) with hT
  have hTt : T ≠ ⊤ := tsum_weight_ne_top hp0 hbp
  set K : ℝ≥0∞ := ENNReal.ofReal B * volume (cube (0 : Vec d) (M - 2)) *
    (ENNReal.ofReal C ^ p * T ^ p) with hK
  have hKt : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_cube_lt_top _ _).ne)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hp0.le hTt))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hmean η hη0)
  filter_upwards [Increments.eventually_mul_three_rpow_le (show -(p - b) < -(p - a - ε) by linarith)
    hKt (-(M : ℝ)),
    eventually_ge_atTop (n₀ + M.toNat), eventually_ge_atTop 4] with N hN hNM hN4
  let Y (n : ℤ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (cellAvg (cellIndex d n (M - 1)) fun y ↦
    vecNorm (cubeFaceGrad (latticePt n y) n (u ω)) ^ p)
  let Z (s : ℕ) : Ω → ℝ≥0∞ := Y (M - N - s)
  have hZm (s : ℕ) : Measurable (Z s) := (measurable_cellAvg_faceGrad hu _ _ _).ennreal_ofReal
  -- the means of the cell averages
  have hZ (s : ℕ) : (∫⁻ ω, Z s ω ∂μ) ^ (1 / p) ≤ 3 ^ (b / p * (N - M)) *
    (3 : ℝ≥0∞) ^ (b / p * s) := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, M - N - s = -(j : ℤ) := ⟨(N + s - M).toNat, by omega⟩
    have h : ∫⁻ ω, Y (-(j : ℤ)) ω ∂μ ≤ 3 ^ (b * j) := hn₀ j (by omega)
    rw [← hj] at h
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h3 h3']
    congr 1
    have hj' : (j : ℝ) = N + s - M := by
      have : (j : ℤ) = N + s - M := by omega
      exact_mod_cast this
    rw [hj']
    ring
  -- Minkowski's inequality
  have hMink : ∫⁻ ω, (∑' s, w s * Z s ω ^ (1 / p)) ^ p ∂μ ≤ (3 ^ (b / p * (N - M)) * T) ^ p := by
    have h := Oscillation.Depth.rpow_sum_lintegral_tsum_le μ ({()} : Finset Unit) (fun _ ↦ 1)
      (one_le_two.trans hp)
      (fun s _ ω ↦ w s * Z s ω ^ (1 / p)) fun s _ _ ↦
        (((hZm s).pow_const _).const_mul _).aemeasurable
    simp only [Finset.sum_singleton, one_mul] at h
    rw [← ENNReal.rpow_le_rpow_iff (show 0 < 1 / p by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one, hT, ← ENNReal.tsum_mul_left]
    refine h.trans (ENNReal.tsum_le_tsum fun s ↦ ?_)
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [lintegral_const_mul _ (hZm s), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_left_comm]
    exact mul_le_mul' le_rfl (hZ s)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal B * volume (cube (0 : Vec d) (M - 2)) *
        (ENNReal.ofReal C ^ p * 3 ^ (p * (M - N))) * (∑' s, w s * Z s ω ^ (1 / p)) ^ p ∂μ := by
        refine lintegral_mono fun ω ↦ iSup_le fun v ↦ iSup₂_le fun r hr ↦ ?_
        refine (H (huc ω) hχ hB M hM N (by exact_mod_cast hN4) r hr.1
          hr.2 _ (extwo_vecNorm_sphere v) p hp).trans ?_
        rw [mul_assoc (ENNReal.ofReal B * _)]
        refine mul_le_mul' le_rfl ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine mul_le_mul' ?_ le_rfl
        rw [mul_comm p, ENNReal.rpow_mul, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_ofNat,
          ENNReal.ofReal_rpow_of_pos (by norm_num)]
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hr.2.le.trans_eq ?_))
        rw [← Real.rpow_intCast]
        push_cast
        rfl
    _ = ENNReal.ofReal B * volume (cube (0 : Vec d) (M - 2)) *
      (ENNReal.ofReal C ^ p * 3 ^ (p * (M - N))) *
        ∫⁻ ω, (∑' s, w s * Z s ω ^ (1 / p)) ^ p ∂μ :=
        lintegral_const_mul _ ((Measurable.tsum fun s ↦
          ((hZm s).pow_const _).const_mul _).pow_const _)
    _ ≤ ENNReal.ofReal B * volume (cube (0 : Vec d) (M - 2)) *
      (ENNReal.ofReal C ^ p * 3 ^ (p * (M - N))) *
        (3 ^ (b / p * (N - M)) * T) ^ p := mul_le_mul' le_rfl hMink
    _ = K * 3 ^ (-(p - b) * (N + -(M : ℝ))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, hK,
          show -(p - b) * (N + -(M : ℝ)) = p * (M - N) + b / p * (N - M) * p by field_simp; ring,
          ENNReal.rpow_add _ _ h3 h3']
        ring
    _ ≤ _ := hN

/-- **The annealed upper rate**: the same bound at every small radius,
`E sup_v ∫ χ |u(x + rv) - u(x)|^p ≤ r^{p-a-ε}`. -/
theorem eventually_lintegral_iSup_increment_le (hd : 2 ≤ d) {u : Ω → Vec d → ℝ}
    (hu : Measurable (Function.uncurry u)) (huc : ∀ ω, Continuous (u ω)) {χ : Vec d → ℝ}
    (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {p a : ℝ} (hp : 2 ≤ p) (hap : a < p)
    (hmean : ∀ m : ℤ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) m) fun y ↦
        vecNorm (cubeFaceGrad (latticePt (-N) y) (-N) (u ω)) ^ p) ∂μ ≤ 3 ^ ((a + ε) * N)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∫⁻ ω, (⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ENNReal.ofReal (∫ x, χ x * |u ω (x + r • WithLp.ofLp v.1) - u ω x| ^ p)) ∂μ ≤
          ENNReal.ofReal (r ^ (p - a - ε)) := by
  intro ε hε
  obtain ⟨k, hk, -⟩ := SpontaneousStochasticity.Domain.domain_smallest_centered_cube _ hχc.isCompact
  set M : ℤ := k + 2 with hM
  have hs : tsupport χ ⊆ cube 0 (M - 2) := by
    rwa [AnomalousScaling.cube_zero_eq, hM, add_sub_cancel_right,
      ← SpontaneousStochasticity.Cellpair.triadicCube_eq_cellpair_openCubeSet]
  set η : ℝ := min (ε / 2) ((p - a) / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by linarith)
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ (p - a) / 2 := min_le_right _ _
  set e : ℝ := p - a - η with he
  have he0 : 0 < e := by linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (eventually_lintegral_iSup_shell_increment_le hd hu huc hχ hχc hs hp hap (hmean (M - 1)) η hη0)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 3 ^ (M - n₀) by positivity),
    Thin.Trees.eventually_const_mul_rpow_le ((3 : ℝ) ^ (e * (1 - M)))
      (show p - a - ε < e by linarith)] with r hr hr'
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hr.1 (by norm_num : (1 : ℝ) < 3)
  have hnM : n < M - n₀ := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1
    (hn1.trans_lt hr.2)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = M - 1 - n := ⟨(M - 1 - n).toNat, by omega⟩
  refine (lintegral_mono fun ω ↦ iSup_mono fun v ↦ ?_).trans ((hn₀ N (by omega)).trans ?_)
  · refine le_iSup₂_of_le r ⟨?_, ?_⟩ le_rfl
    · rwa [show M - N - 1 = n by omega]
    · rwa [show M - N = n + 1 by omega]
  · rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hr')
    have hN' : (N : ℝ) = M - 1 - n := by exact_mod_cast hN
    have h : ((3 : ℝ) ^ n) ^ e ≤ r ^ e := Real.rpow_le_rpow (by positivity) hn1 he0.le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), hN']
    congr 1
    ring

end ScalarMultifractal.Forced
