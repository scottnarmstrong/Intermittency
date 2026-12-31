module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Prelim.Grid.Cover
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.TwoLevel.StartupA.Solution
import AZCondensed.TwoLevel.StartupA.Readout
import AZCondensed.Maximal.Order.Small
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Localized regularity at the first observation scales -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Startup

private theorem startup_oscillation_mul {d : ℕ} (i : ℤ) (U : Set (Vec d))
    (f : Vec d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    oscillationScaled i U (fun x ↦ a * f x) = a * oscillationScaled i U f := by
  have hav (g : Vec d → ℝ) (b : ℝ) : volumeAverage U (fun x ↦ b * g x) =
      b * volumeAverage U g := by
    unfold volumeAverage
    rw [integral_const_mul]
    ring
  unfold oscillationScaled
  rw [hav]
  have hsq : (fun x ↦ (a * f x - a * volumeAverage U f) ^ 2) =
      fun x ↦ a ^ 2 * (f x - volumeAverage U f) ^ 2 := by
    funext x
    ring
  unfold normalizedL2On
  rw [hsq, hav, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

private theorem startup_range_sqrt {γ p h C₀ : ℝ}
    (hγ : 0 < γ) (hp : 2 ≤ p) (hh : 1 ≤ h) (hC : 1 ≤ C₀)
    (hr : p ^ 2 * γ * h ≤ C₀⁻¹) :
    p ≤ (γ * h) ^ (-1 / 2 : ℝ) ∧ (p * Real.sqrt γ) ^ 2 * h ≤ 1 := by
  have hγh : 0 < γ * h := mul_pos hγ (by linarith)
  have hlo : p ^ 2 * γ * h ≤ 1 := hr.trans (inv_le_one_of_one_le₀ hC)
  refine ⟨?_, ?_⟩
  · rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow]
    rw [← one_div]
    apply (le_div_iff₀ (Real.sqrt_pos.2 hγh)).2
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [mul_pow, Real.sq_sqrt hγh.le]
    nlinarith only [hlo]
  · rw [mul_pow, Real.sq_sqrt hγ.le]
    exact hlo

private theorem startup_completion_id {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω μ) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := μ)) mΩ (fun x ↦ x) μ.completion μ := by
  have hm : @Measurable (NullMeasurableSpace Ω μ) Ω
      (NullMeasurableSpace.instMeasurableSpace (μ := μ)) mΩ (fun x ↦ x) := by
    intro s hs
    change NullMeasurableSet s μ
    exact hs.nullMeasurableSet
  exact ⟨hm, Measure.ext fun s hs ↦ Measure.map_apply hm hs⟩

/-- Equation (7.39). The small-cube oscillation grows at most as the inverse square root of its
length relative to the observation scale. -/
theorem startup_oscillation_moment_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (p_localized_regularity :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ),
    let W := cube z (K + 1)
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion,
        1 ≤ D ω ∧
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
            oscillationScaled i (cube x i) u.toFun ≤
              C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
            (‖x - y‖ ≤ (3 : ℝ) ^ i →
              (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                  (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω))
    (l_max_elementary :
    ∃ C > 0, ∃ γ₀ > 0, ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → 0 < γ → γ ≤ γ₀ →
      ∀ (y : Vec d) (j : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d),
      let W := cube y j
      let F := harmonicCubeFun M y j ω ξ
      ENNReal.ofReal (oscillationScaled j W F) + sizeDelta M j W 0 ≤
        ENNReal.ofReal (Real.sqrt d * Book.Ch02.vecNorm ξ) ∧
      oscillationScaled j W (fun x ↦ F x - vecDot ξ x) ≤
        C * Book.Ch02.vecNorm ξ *
          min 1 (homogenizationError y j (1 / 16) (coeffField M.nu j ω) (sigmaBar M j))) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ K : ℝ, ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ), (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d n (n + 2 + (g : ℤ) - 2),
    ∀ (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
    ∀ x ∈ Metric.closedBall (triadicLatticePoint n a) (5 / 6 * (3 : ℝ) ^ n),
    ∀ i : ℤ, i ≤ n →
      let X := fun ω ↦ oscillationScaled i (cube x i) (harmonicCubeFun M 0 (n + 2 + (g : ℤ)) ω ξ)
      Measurable X ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ K * p →
        eLpNorm X (ENNReal.ofReal (2 * q)) M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (((n : ℝ) - i) / 2)) := by
  obtain ⟨B, β, hB, hβ, hβ', hreg⟩ := p_localized_regularity
  obtain ⟨_, _, δ, hδ, hdata⟩ := l_max_elementary
  let C₀ := max 256 (3 * (J : ℝ))
  refine ⟨C₀, le_rfl, ?_⟩
  intro K
  have hC₀ : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left _ _)
  let ε := (B * (3 * (J : ℝ) + 2))⁻¹
  have hε : 0 < ε := inv_pos.mpr (mul_pos hB (by positivity))
  obtain ⟨τ, hτ, hsmall⟩ := Maximal.order_small_bounds ε hε
  let T := (2 * max 1 K * B) ^ 2
  let σ : ℝ := (3 : ℝ) ^ (-(4 / 3) * T)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let γ₀ := min C₀⁻¹ (min β (min δ (min τ σ)))
  refine ⟨1 + 6 * Real.sqrt d * B, γ₀, le_add_of_nonneg_right (by positivity),
    lt_min (inv_pos.mpr (by linarith)) (lt_min hβ (lt_min hδ (lt_min hτ hσ))), min_le_left _ _, ?_⟩
  intro γ hγ hγ' p hp hr M hM hR n g hg a ha ξ hξ x hx i hi X
  have hrest := hγ'.trans (min_le_right _ _)
  have hβγ := hrest.trans (min_le_left _ _)
  have hδγ := (hrest.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hτσ := (hrest.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hγ₄ : γ ≤ 1 / 4 := hβγ.trans hβ'
  have hhpos : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne))
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by omega)
  have hT : T ≤ (blockLength γ : ℝ) := by
    have hl := Real.logb_le_logb_of_le (b := 3) (by norm_num) hγ
      (hτσ.trans (min_le_right _ _))
    change Real.logb 3 γ ≤ Real.logb 3 ((3 : ℝ) ^ (-(4 / 3) * T)) at hl
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hl
    have hc : (3 / 4 : ℝ) * |Real.logb 3 γ| ≤ (blockLength γ : ℝ) := Int.le_ceil _
    linarith only [hc, hl, neg_le_abs (Real.logb 3 γ)]
  have hsqrt := startup_range_sqrt hγ hp hh hC₀ hr
  have heps := (hsmall γ hγ (le_min (hτσ.trans (min_le_left _ _)) hγ₄) p hp hsqrt.1).2
  have hs : Real.sqrt γ * (blockLength γ : ℝ) ≤ ε := by
    refine le_trans ?_ heps
    have hpγ : Real.sqrt γ ≤ Real.sqrt (p * γ) := Real.sqrt_le_sqrt (by nlinarith only [hp, hγ])
    have hh4 : (blockLength γ : ℝ) ≤ (blockLength γ : ℝ) ^ 4 := by
      conv_lhs => rw [← pow_one (blockLength γ : ℝ)]
      exact pow_le_pow_right₀ hh (by norm_num)
    exact (mul_le_mul hpγ hh4 (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hBsmall : B * Real.sqrt γ * ((3 * (J : ℝ) + 2) * (blockLength γ : ℝ)) ≤ 1 := by
    calc
      _ = (B * (3 * (J : ℝ) + 2)) * (Real.sqrt γ * (blockLength γ : ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity : B * (3 * (J : ℝ) + 2) ≠ 0))
  let m := n + 2 + (g : ℤ)
  let W := cube (0 : Vec d) m
  have hloc := Prelim.observation_region_interior
    (show n + 2 ≤ m by dsimp [m]; omega) ha hx
  have hxint : x ∈ cube (0 : Vec d) (m - 1) := hloc.2.2
  have hsub : cube x i ⊆ W := by
    have him : i ≤ m - 2 := by dsimp [m]; omega
    rw [show W = cube (0 : Vec d) m from rfl, Prelim.cube_subset_cube_iff (by omega), sub_zero]
    have hpow : (3 : ℝ) ^ i ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) him
    have hpm : (3 : ℝ) ^ m = 9 * (3 : ℝ) ^ (m - 2) := by
      conv_lhs => rw [show m = m - 2 + 2 by omega]
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num
      ring
    linarith only [hloc.1.trans_lt hloc.2.1, hpow, hpm, zpow_pos (by norm_num : (0 : ℝ) < 3) (m - 2)]
  have hXm : Measurable X := startup_oscillation_measurable M m i ξ x hsub
  refine ⟨hXm, fun q hq hq' ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hqD : 2 * q ≤ 1 / (B * Real.sqrt γ) := by
    apply (le_div_iff₀ (by positivity)).2
    have hle : (p * Real.sqrt γ) * (2 * max 1 K * B) ≤ 1 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
      rw [mul_pow]
      simpa only [one_pow] using (mul_le_mul_of_nonneg_left hT (sq_nonneg _)).trans hsqrt.2
    have hqK : q ≤ max 1 K * p := hq'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp0.le)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqK (by norm_num))
      (show 0 ≤ B * Real.sqrt γ by positivity)).trans (by nlinarith only [hle])
  have hexp : B * Real.sqrt γ * (((m - 1 : ℤ) : ℝ) - i) ≤ 1 + ((n : ℝ) - i) / 2 := by
    have hgr : (g : ℝ) ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by exact_mod_cast hg
    have hA : 0 ≤ B * Real.sqrt γ := by positivity
    have hprod : B * Real.sqrt γ * ((g : ℝ) + 1) ≤ 1 :=
      (mul_le_mul_of_nonneg_left
        (by nlinarith only [hh, hgr]) hA).trans hBsmall
    have hhalf : B * Real.sqrt γ ≤ 1 / 2 := by
      have hh' : 2 ≤ (3 * (J : ℝ) + 2) * (blockLength γ : ℝ) := by
        nlinarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (show 0 ≤ (blockLength γ : ℝ) by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left hh' hA, hBsmall]
    have hn : (i : ℝ) ≤ n := by exact_mod_cast hi
    have hw : (((m - 1 : ℤ) : ℝ) - i) = ((n : ℝ) - i) + ((g : ℝ) + 1) := by
      dsimp [m]
      push_cast
      ring
    rw [hw, mul_add]
    linarith only [mul_le_mul_of_nonneg_right hhalf (sub_nonneg.mpr hn), hprod]
  let μ := M.P.toMeasure
  let Ω := NullMeasurableSpace (ℤ → ShellField d) μ
  let ν : Measure Ω := μ.completion
  let : IsProbabilityMeasure ν := ⟨by
    change μ Set.univ = 1
    exact measure_univ⟩
  have hmEq : m - 1 + 1 = m := by omega
  obtain ⟨D, hDm, hDmomt, hD⟩ := hreg γ hγ hβγ M hM hR 0 (m - 1)
  simp only [hmEq] at hD
  have hDmom : eLpNorm D (ENNReal.ofReal (2 * q)) ν ≤ 2 := by
    have hb : 1 ≤ 1 / (B * Real.sqrt γ) := (by linarith : (1 : ℝ) ≤ 2 * q).trans hqD
    have hb0 : 0 < 1 / (B * Real.sqrt γ) := zero_lt_one.trans_le hb
    refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hqD)).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hb0).ne'
      ENNReal.ofReal_ne_top hDm.aestronglyMeasurable, ENNReal.toReal_ofReal hb0.le]
    have hlin : (∫⁻ ω, ‖D ω‖ₑ ^ (1 / (B * Real.sqrt γ)) ∂ν) ≤ 2 := by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hDmomt
      filter_upwards [hD] with ω hw
      rw [Real.enorm_of_nonneg (zero_le_one.trans hw.1)]
    have hpow : (2 : ℝ≥0∞) ^ (1 / (1 / (B * Real.sqrt γ))) ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        (by simpa only [one_div] using inv_le_one_of_one_le₀ hb)
    exact (ENNReal.rpow_le_rpow hlin (by positivity)).trans (by simpa only [ENNReal.rpow_one] using hpow)
  let s := Real.sqrt d
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  let P := s * B * (3 : ℝ) ^ (1 + ((n : ℝ) - i) / 2)
  have hpoint : ∀ᵐ ω : Ω ∂ν, ‖X ω‖ ≤ (P • D) ω := by
    filter_upwards [hD] with ω hω
    obtain ⟨u, huf, _, hu⟩ := startup_harmonic_h1 M 0 m ω ξ
    let v := s⁻¹ • u
    have hweak : IsDivFormWeakSolutionOn (coeffField M.nu m ω) W v (0 : VectorL2 W) := by
      intro φ
      have hw : (∫ z in W, vecDot (matVecMul (coeffField M.nu m ω z) (u.grad z))
          (φ.toH1Function.grad z)) = 0 := by
        simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hu φ
      have hz : (∫ z in W, vecDot ((0 : VectorL2 W) z) (φ.toH1Function.grad z)) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero (Vec d) 2 (volume.restrict W)] with z hz
        simp only [hz, Pi.zero_apply, vecDot_zero_left]
      simp only [v, H1Function.smul_grad, matVecMul_smul, vecDot_smul_left, integral_const_mul]
      rw [hw, hz, mul_zero, neg_zero]
    have hsize := (hdata γ M hM hR hγ hδγ 0 m ξ ω).1
    rw [hξ, mul_one] at hsize
    have hosc : oscillationScaled m W u.toFun ≤ s := by
      rw [startup_oscillation_congr m huf]
      exact (ENNReal.ofReal_le_ofReal_iff hs0.le).1
        ((le_add_of_nonneg_right bot_le).trans hsize)
    have hv (j : ℤ) (U : Set (Vec d)) :
        oscillationScaled j U v.toFun = s⁻¹ * oscillationScaled j U u.toFun :=
      startup_oscillation_mul j U u.toFun (inv_nonneg.mpr hs0.le)
    have hnorm : IsNormalizedPair M m W (coeffField M.nu m ω) v 0 := by
      refine ⟨hweak, ?_⟩
      unfold normalizedSize
      rw [startup_sizeDelta_zero, add_zero, hv, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hosc
        (inv_nonneg.mpr hs0.le)).trans_eq (inv_mul_cancel₀ hs0.ne'))
    have hregω := hω.2 m (by omega)
    rw [hmEq] at hregω
    have hl := (hregω v 0 hnorm).2.2 x hxint x hxint i (by dsimp [m]; omega)
    rw [hv, startup_oscillation_congr i (ae_restrict_of_ae_restrict_of_subset hsub huf)] at hl
    rw [Real.norm_of_nonneg (oscillationScaled_nonneg _ _ _)]
    calc
      X ω ≤ s * (B * (3 : ℝ) ^ (B * Real.sqrt γ * (((m - 1 : ℤ) : ℝ) - i)) * D ω) := by
        have h := mul_le_mul_of_nonneg_left hl.1 hs0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at h
      _ ≤ (P • D) ω := by
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
        have hD₀ : 0 ≤ D ω := zero_le_one.trans hω.1
        change _ ≤ (s * B * (3 : ℝ) ^ (1 + ((n : ℝ) - i) / 2)) * D ω
        nlinarith only [mul_le_mul_of_nonneg_right hle
          (mul_nonneg (mul_nonneg hs0.le hB.le) hD₀)]
  have hcomp := startup_completion_id μ
  have hXν : AEStronglyMeasurable (fun ω : Ω ↦ X ω) ν :=
    (hXm.comp hcomp.measurable).aestronglyMeasurable
  have heLp := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal (2 * q))
    hXm.aestronglyMeasurable hcomp
  change eLpNorm (fun ω : Ω ↦ X ω) (ENNReal.ofReal (2 * q)) ν =
    eLpNorm X (ENNReal.ofReal (2 * q)) μ at heLp
  rw [← heLp]
  refine (eLpNorm_mono_ae_real hXν hpoint).trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by dsimp [P]; positivity)]
  refine (mul_le_mul_right hDmom _).trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by dsimp [P]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [P, s]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
  nlinarith only [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (((n : ℝ) - i) / 2)]

end AZCondensed.Startup
