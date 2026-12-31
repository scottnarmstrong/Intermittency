module

public import LagrangianIntermittency.Frozen.chainOscillation_moment_growing_le
import IntermittentField.Ceiling.Basic.HeightBounds
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.MeanInequalities
import QuenchedIntermittency.Common.Rates.PowerMean
import LagrangianIntermittency.Cubes.Oscillation.Measurable
import AnomalousScaling.Prelim.Pullback.Measurable
import LagrangianIntermittency.Peclet.Upper.Unit

/-! # The oscillation moment on a cube at most three blocks larger -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency
open Algsuperdiff.Section4.Support (normalizedL2On_nonneg)
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- *Lagrangian intermittency* Proposition 4.3 at order `max 2 (10p/7)` gives a uniform oscillation
moment at depth at most three blocks. -/
theorem qiscaleB_osc_moment_of_one_le (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ c γ₀ D H₀ : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < γ₀ ∧ 1 ≤ D ∧ 1 ≤ H₀ ∧
    ∀ R ≥ (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → H₀ * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 → m - j + 2 ≤ 3 * blockLength κ γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y j ω ^ (10 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) ≤
      ENNReal.ofReal (D ^ p) := by
  obtain ⟨kb, hkb, H⟩ := chainOscillation_moment_growing_le d hd
  obtain ⟨cx, γ₀, C, H₀, hcx, -, hγ₀, hC, hH₀, H⟩ := H cstar hcstar κ hκ
  let c := min (1 / 2) (cx / 2)
  let Z := 3 * (1 + C) * Real.log 3
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hc' : c ≤ 1 / 2 := min_le_left ..
  refine ⟨kb, hkb, c, γ₀, C * Real.exp Z, H₀, hc, hc', hγ₀,
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by dsimp [Z]; positivity)), hH₀, ?_⟩
  intro R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hdepth hmol p hp hpmax
  let h : ℝ := blockLength κ γ
  let q : ℝ := 10 / 7 * p
  let r : ℝ := max 2 q
  let B := height M.nu γ cstar m (j - 2)
  have hp₀ : 0 ≤ p := by linarith
  have hr : 2 ≤ r := le_max_left ..
  have hqr : q ≤ r := le_max_right ..
  have hq : 0 < q := by dsimp [q]; positivity
  have hrp : r ≤ 2 * p := max_le (by linarith) (by dsimp [q]; linarith)
  have hr₀ : 0 < r := by linarith
  have hh : 1 ≤ h := by
    refine le_trans ?_ hbig
    exact one_le_mul_of_one_le_of_one_le hH₀ (by linarith)
  have hh₀ : 0 < h := by linarith
  have hrmax : r ≤ cx * (γ * h) ^ (-(1 / 2 : ℝ)) := by
    calc
      r ≤ 2 * (c * (γ * h) ^ (-(1 / 2 : ℝ))) := hrp.trans (by gcongr)
      _ ≤ 2 * ((cx / 2) * (γ * h) ^ (-(1 / 2 : ℝ))) := by gcongr; exact min_le_right ..
      _ = _ := by ring
  have hsmall : γ * p ^ 2 * h ≤ 1 :=
    (PathMoments.ljmpar_order_consequences hc.le hc' hγ hh hp₀ hpmax).1.trans
      ((pow_le_pow_left₀ hc.le hc' 2).trans (by norm_num))
  have hMosc := (H R hR γ hγ hγmax hbig M hM hrot ξ hξ n m (by omega)
    hmol j hnj hjm r hr hrmax).2
  have hB : 0 ≤ B := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hBmax : B ≤ γ * (3 * h) * Real.log 3 := by
    refine (height_le_mul_sub M.nu hγ hcstar.1 (by omega : j - 2 + 2 ≤ m)).trans ?_
    have hcast : ((m - j + 2 : ℤ) : ℝ) ≤ ((3 * blockLength κ γ : ℤ) : ℝ) := Int.cast_le.mpr hdepth
    push_cast at hcast
    push_cast
    gcongr
    linarith only [hcast]
  have hRh : 1 + R ≤ h := (le_mul_of_one_le_left (by linarith) hH₀).trans hbig
  have hErr : heightError R B ≤ h * B :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hRh hB)
  have hSum : B + C / h * heightError R B ≤ (1 + C) * B := by
    calc
      _ ≤ B + C / h * (h * B) := by gcongr
      _ = _ := by field_simp
  have hA : 0 ≤ growthExponent d r := by unfold growthExponent; positivity
  have hAmax : growthExponent d r / r ≤ p ^ 2 := by
    refine (div_le_div_of_nonneg_right (PathMoments.ljmpar_growthExponent_le d hr) hr₀.le).trans ?_
    rw [div_le_iff₀ hr₀]
    have hr2 : r ^ 2 / 4 ≤ p ^ 2 := by
      have hh := pow_le_pow_left₀ hr₀.le hrp 2
      nlinarith only [hh]
    exact hr2.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith))
  have hExp : growthExponent d r / r * (B + C / h * heightError R B) ≤ Z := by
    calc
      _ ≤ growthExponent d r / r * ((1 + C) * B) :=
        mul_le_mul_of_nonneg_left hSum (div_nonneg hA hr₀.le)
      _ ≤ p ^ 2 * ((1 + C) * (γ * (3 * h) * Real.log 3)) := by gcongr
      _ = Z * (γ * p ^ 2 * h) := by dsimp [Z]; ring
      _ ≤ Z := by exact mul_le_of_le_one_right (by dsimp [Z]; positivity) hsmall
  have hnorm := hMosc.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hExp) (zero_le_one.trans hC)))
  let I := cellIndex d n (m - 2)
  let f (z : I) (ω : ℤ → ShellField d) := chainOscillation M m ξ n z j ω
  have hf (z : I) (ω : ℤ → ShellField d) : 0 ≤ f z ω :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (normalizedL2On_nonneg _ _)
  let X (s : ℝ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (cellAvg I fun z ↦ f z ω ^ s)
  have hX : Measurable (X r) := by
    let : Fintype I := (finite_cellIndex ..).fintype
    simp only [X, cellAvg, finsum_eq_sum_of_fintype]
    exact ((Finset.measurable_sum _ fun z _ ↦
      (limomA_measurable_chainOscillation M m ξ (by omega) z.2).pow_const r).div_const _).ennreal_ofReal
  have hJ (ω : ℤ → ShellField d) : X q ω ≤ X r ω ^ (q / r) := by
    have H := ENNReal.ofReal_le_ofReal (Common.qicommon_cellAvg_rpow_le I (fun z ↦ f z ω)
      (fun z ↦ hf z ω) hq hqr)
    have hnonneg : 0 ≤ cellAvg I (fun z ↦ f z ω ^ q) :=
      div_nonneg (finsum_nonneg fun z ↦ Real.rpow_nonneg (hf z ω) _) (Nat.cast_nonneg _)
    rw [← ENNReal.ofReal_rpow_of_nonneg hnonneg (div_nonneg hr₀.le hq.le)] at H
    rw [← inv_div r q, ENNReal.le_rpow_inv_iff (div_pos hr₀ hq)]
    exact H
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := M.P.toMeasure) hX.aemeasurable
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (div_nonneg hq.le hr₀.le)
    (sub_nonneg.mpr ((div_le_iff₀ hr₀).2 (by simpa using hqr))) (add_sub_cancel _ _)
  simp only [ENNReal.one_rpow, mul_one, lintegral_const, measure_univ] at hH
  have hmoment := ENNReal.rpow_le_rpow ((lintegral_mono hJ).trans hH) (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have hpow := ENNReal.rpow_le_rpow hnorm hp₀
  rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀] at hpow
  rw [← ENNReal.rpow_mul, show q / r * (7 / 10) = 1 / r * p by dsimp [q]; ring] at hmoment
  exact hmoment.trans hpow

/-- *Lagrangian intermittency* Proposition 4.3 at order `10p/7` gives a uniform oscillation moment
at depth at most three blocks. -/
theorem qiscaleB_osc_moment (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ kb : ℕ, 4 ≤ kb ∧ ∃ c γ₀ D H₀ : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < γ₀ ∧ 1 ≤ D ∧ 1 ≤ H₀ ∧
    ∀ R ≥ (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → H₀ * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    ∀ n m j : ℤ, n + 3 ≤ j → j ≤ m - kb - 3 → m - j + 2 ≤ 3 * blockLength κ γ →
    molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        chainOscillation M m ξ n y j ω ^ (10 / 7 * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ) ≤
      ENNReal.ofReal (D ^ p) := by
  obtain ⟨kb, hkb, c, γ₀, D, H₀, hc, hc', hγ₀, hD, hH₀, H⟩ :=
    qiscaleB_osc_moment_of_one_le d hd hcstar hκ
  exact ⟨kb, hkb, c, γ₀, D, H₀, hc, hc', hγ₀, hD, hH₀,
    fun R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hdepth hmol p hp ↦
      H R hR γ hγ hγmax hbig M hM hrot ξ hξ n m j hnj hjm hdepth hmol p (one_le_two.trans hp)⟩

end QuenchedIntermittency.Moments
