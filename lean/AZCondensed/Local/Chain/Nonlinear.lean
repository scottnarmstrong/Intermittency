module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Mathlib.MeasureTheory.Measure.WithDensity
import AZCondensed.Local.Chain.Energy
import AZCondensed.Local.ShellA2.Size
import AZCondensed.Local.ShellB.Independence
import AZCondensed.LocalStability.Fresh.Weight
import AZCondensed.Maximal.FunctionB.ForcedMoments
import AZCondensed.Maximal.Order.Small
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The nonlinear fresh error with a threshold uniform in the auxiliary moment parameters. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal

namespace AZCondensed.Local

private theorem fresh_four_factor_holder {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K Z X : Ω → ℝ≥0∞}
    (hK : AEMeasurable K μ) (hZ : AEMeasurable Z μ) (hX : AEMeasurable X μ)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm' (fun ω ↦ K ω * Z ω * (1 + Z ω) ^ (4 : ℕ) * X ω) q μ ≤
      eLpNorm' K (4 * q) μ * eLpNorm' Z (8 * q) μ *
        (eLpNorm' (fun ω ↦ 1 + Z ω) (8 * q) μ) ^ (4 : ℕ) * eLpNorm' X (8 * q) μ := by
  let P (ω : Ω) : ℝ≥0∞ := (1 + Z ω) ^ (4 : ℕ)
  have hP : AEMeasurable P μ := (aemeasurable_const.add hZ).pow_const _
  have holder {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
      (r : ℝ) (hr : 0 < r) := Maximal.lintegralRootMoment_mul_le hf hg hr
    (by positivity : 0 < 2 * r) (by positivity : 0 < 2 * r) (by field_simp; norm_num)
  have hq₀ := zero_lt_one.trans_le hq
  have H := holder (hK.mul (hZ.mul hX)) hP q hq₀
  have H₁ := holder hK (hZ.mul hX) (2 * q) (by positivity)
  have H₂ := holder hZ hX (4 * q) (by positivity)
  rw [show (2 : ℝ) * (2 * q) = 4 * q by ring] at H₁
  rw [show (2 : ℝ) * (4 * q) = 8 * q by ring] at H₂
  have HP : Maximal.lintegralRootMoment μ (2 * q) P =
      Maximal.lintegralRootMoment μ (8 * q) (fun ω ↦ 1 + Z ω) ^ (4 : ℕ) := by
    simp only [Maximal.lintegralRootMoment, P, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      Nat.cast_ofNat, show (4 : ℝ) * (2 * q) = 8 * q by ring,
      show 1 / (8 * q) * 4 = 1 / (2 * q) by ring]
  simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  change Maximal.lintegralRootMoment μ q _ ≤ _
  simp_rw [show (fun ω ↦ K ω * Z ω * (1 + Z ω) ^ (4 : ℕ) * X ω) =
    (fun ω ↦ (K ω * (Z ω * X ω)) * P ω) by funext ω; dsimp [P]; ac_rfl]
  refine H.trans ((mul_le_mul' (H₁.trans (mul_le_mul' le_rfl H₂)) (le_of_eq HP)).trans_eq ?_)
  unfold Maximal.lintegralRootMoment
  ac_rfl

private theorem fresh_moment_one_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z μ) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm' (fun ω ↦ 1 + Z ω) r μ ≤ 1 + eLpNorm' Z r μ := by
  simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
    ENNReal.one_rpow, lintegral_one, measure_univ, Pi.add_apply] using
    (ENNReal.lintegral_Lp_add_le (f := fun _ : Ω ↦ 1) aemeasurable_const hZ hr)


/-- Equation (7.26). Independence removes the weight from the fresh derivative factor. -/
theorem fresh_nonlinear_weighted_moment_le (d J : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (z x : Vec d) (m i L : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
      L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ ξ : Vec d, euclideanNorm ξ = 1 →
      eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω - ξ))) (32 * t) M.P.toMeasure ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    let K := fun ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let X := fun ω ↦ ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω (η ω))
    let Z := fun ω ↦ ENNReal.ofReal (freshComparisonError M J z x m i L hx ω (η ω) ξ)
    let F := fun ω ↦ K ω * Z ω * (1 + Z ω) ^ (4 : ℕ) * X ω
    AEMeasurable F M.P.toMeasure ∧ eLpNorm' F q
      (M.P.toMeasure.withDensity ζ) ≤ ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) := by
  obtain ⟨D, C₁, δ₁, hD, hC₁, hδ₁, hδ₁', H₁⟩ :=
    freshShellDerivativeNorm_moment_le d hd J hJ cstar hcstar
  obtain ⟨C₂, hC₂, H₂⟩ := fresh_comparison_factors_moment_le d J cstar hd hJ hcstar
  obtain ⟨δ₃, hδ₃, H₃⟩ := Maximal.order_small_bounds 1 zero_lt_one
  have hC₁' : (256 : ℝ) ≤ C₁ := (le_max_left _ _).trans hC₁
  have hC₂' : (256 : ℝ) ≤ C₂ := (le_max_left _ _).trans hC₂
  have hC₁pos : 0 < C₁ := (by norm_num : (0 : ℝ) < 256).trans_le hC₁'
  have hC₂pos : 0 < C₂ := (by norm_num : (0 : ℝ) < 256).trans_le hC₂'
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), ?_⟩
  intro A Cη hA hCη Cζ hCζ
  obtain ⟨E, δ₂, hE, hδ₂, hδ₂', H₂⟩ := H₂ A Cη hA hCη
  obtain ⟨B, hB⟩ := LocalStability.exists_weighted_moment_le Cζ hCζ
  let Dζ := (B : ℝ) + 1
  let C := (2 * D) * (Dζ * E) * (Dζ * (1 + E * Real.sqrt A)) ^ 4 * (Dζ * E)
  refine ⟨C, min (min δ₁ δ₂) δ₃, by dsimp [C, Dζ]; positivity,
    lt_min (lt_min hδ₁ hδ₂) hδ₃, ?_, ?_⟩
  · rcases le_total C₁ C₂ with h | h
    · rw [max_eq_right h]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans hδ₂'
    · rw [max_eq_left h]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans hδ₁'
  intro γ hγ hγ₀ p hp hrange M hs hr q t hq hqt ht z x m i L hm hgap hshort hi him hx hsub
    η hη ξ hξ hslope ζ hζ hmass hmoment K X Z
  have ht1 := hq.trans hqt
  have hδa := hγ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδb := hγ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr₁ := hrange.trans (inv_anti₀ hC₁pos (le_max_left _ _))
  have hr₂ := hrange.trans (inv_anti₀ hC₂pos (le_max_right _ _))
  have hγmax : γ ≤ 1 / 4 :=
    (hδa.trans (hδ₁'.trans (inv_anti₀ (by norm_num) hC₁'))).trans (by norm_num)
  have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 3) hγ (by linarith)
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ from Int.ceil_pos.mpr
      (mul_pos (by norm_num) (abs_pos.mpr hlog.ne)))
  have hp' : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hbase : 0 < γ * (blockLength γ : ℝ) := mul_pos hγ (zero_lt_one.trans_le hh)
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hbase.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_inv, Real.le_sqrt (by linarith), ← one_div, le_div_iff₀ hbase]
    · simpa only [mul_assoc] using hr₁.trans ((inv_anti₀ (by norm_num) hC₁').trans (by norm_num))
    · exact inv_nonneg.mpr hbase.le
  have hsmall := (H₃ γ hγ (le_min (hγ₀.trans (min_le_right _ _)) hγmax) p hp hp').2
  have hscale : (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (t * γ) ≤ Real.sqrt A := by
    have hpow : (blockLength γ : ℝ) ^ (3 / 2 : ℝ) ≤ (blockLength γ : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
    calc
      _ ≤ (blockLength γ : ℝ) ^ (4 : ℕ) * Real.sqrt (A * p * γ) :=
        mul_le_mul hpow (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ht hγ.le))
          (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt A * ((blockLength γ : ℝ) ^ (4 : ℕ) * Real.sqrt (p * γ)) := by
        rw [mul_assoc A, Real.sqrt_mul (zero_le_one.trans hA)]
        ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg A)
  have Hk := H₁ γ hγ hδa p hp hr₁ M hs hr z L m (by omega) hgap
  have hKae : AEMeasurable K M.P.toMeasure :=
    (measurable_freshShellDerivativeNorm M z L m).ennreal_ofReal.aemeasurable
  have Hz := H₂ γ hγ hδb p hp hr₂ M hs hr t ht1 ht z x m i L hm hgap (by simpa only [neg_div] using hshort) hi him hx hsub η hη ξ hξ hslope
  let μ := M.P.toMeasure
  let ν := μ.withDensity ζ
  have hζae : AEMeasurable ζ μ := aemeasurable_lowerShell_weight M L hζ
  have hν := withDensity_absolutelyContinuous μ ζ
  have hKn : eLpNorm' K (4 * q) ν = eLpNorm' K (4 * q) μ := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    rw [show (∫⁻ ω, K ω ^ (4 * q) ∂ν) = ∫⁻ ω, ζ ω * K ω ^ (4 * q) ∂μ by
      simpa only [ν, Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul₀ hζae
        (hKae.pow_const (4 * q))]
    rw [fresh_norm_weighted_moment_eq M z L m q ζ hζ hmass]
  have hKd : eLpNorm' K (4 * q) μ ≤
      ENNReal.ofReal (D * (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((4 * q) * γ)) := by
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div, K, freshShellDerivativeNorm]
      using Hk (4 * q) (by linarith)
  rw [show 4 * q * γ = 4 * (q * γ) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]] at hKd
  let h := (blockLength γ : ℝ)
  let k := h ^ (3 / 2 : ℝ) * Real.sqrt (q * γ)
  let z' := h ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)
  have hKd' : eLpNorm' K (4 * q) ν ≤ ENNReal.ofReal ((2 * D) * k) := by
    rw [hKn]
    refine hKd.trans_eq ?_
    congr 1
    dsimp [k, h]
    ring
  -- Apply the three parts of the weighted estimate with the same witness B.
  have hw (Y : (ℤ → ShellField d) → ℝ≥0∞) (hY : AEMeasurable Y μ) :
      eLpNorm' Y (8 * q) ν ≤ ENNReal.ofReal Dζ * eLpNorm' Y (16 * t) μ := by
    have H := hB μ hζae hY hq hqt (a := 8) (by norm_num) hmass hmoment
    have hH := H.1.trans (H.2.1.trans H.2.2)
    have hB' : (B : ℝ≥0∞) ≤ ENNReal.ofReal Dζ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    refine le_trans ?_ (mul_le_mul' hB' le_rfl)
    simpa only [ν, eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
      show (2 : ℝ) * 8 = 16 by norm_num,
      lintegral_withDensity_eq_lintegral_mul₀ hζae (hY.pow_const (8 * q)), Pi.mul_apply] using hH
  have hZn : eLpNorm' Z (8 * q) ν ≤ ENNReal.ofReal (Dζ * E * z') := by
    refine (hw Z Hz.2.2.1).trans ((mul_le_mul' le_rfl Hz.2.2.2).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [z', h]
    ring
  have hXn : eLpNorm' X (8 * q) ν ≤ ENNReal.ofReal (Dζ * E) :=
    (hw X Hz.1).trans ((mul_le_mul' le_rfl Hz.2.1).trans_eq (ENNReal.ofReal_mul (by positivity)).symm)
  have hZsmall : eLpNorm' Z (16 * t) μ ≤ ENNReal.ofReal (E * Real.sqrt A) :=
    Hz.2.2.2.trans (ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale hE.le))
  have hone : eLpNorm' (fun ω ↦ 1 + Z ω) (8 * q) ν ≤
      ENNReal.ofReal (Dζ * (1 + E * Real.sqrt A)) := by
    refine (hw _ (aemeasurable_const.add Hz.2.2.1)).trans ?_
    refine (mul_le_mul' le_rfl ((fresh_moment_one_add Hz.2.2.1 (by linarith)).trans
      (add_le_add_right hZsmall 1))).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨((hKae.mul Hz.2.2.1).mul ((aemeasurable_const.add Hz.2.2.1).pow_const _)).mul Hz.1, ?_⟩
  refine (fresh_four_factor_holder ν (hKae.mono_ac hν) (Hz.2.2.1.mono_ac hν)
    (Hz.1.mono_ac hν) hq).trans ?_
  refine (mul_le_mul' (mul_le_mul' (mul_le_mul' hKd' hZn)
    (pow_le_pow_left' hone _)) hXn).trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hkz : k * z' = h ^ (3 : ℕ) * γ * Real.sqrt (t * q) := by
    dsimp only [k, z']
    rw [show h ^ (3 / 2 : ℝ) * Real.sqrt (q * γ) * (h ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)) =
      (h ^ (3 / 2 : ℝ) * h ^ (3 / 2 : ℝ)) * (Real.sqrt (q * γ) * Real.sqrt (t * γ)) by ring,
      ← Real.rpow_add (zero_lt_one.trans_le hh), ← Real.sqrt_mul (by positivity : 0 ≤ q * γ),
      show q * γ * (t * γ) = γ ^ 2 * (t * q) by ring, Real.sqrt_mul (sq_nonneg γ),
      Real.sqrt_sq hγ.le]
    norm_num [h, mul_assoc]
  dsimp only [C]
  calc
    _ = (2 * D * (Dζ * E) * (Dζ * (1 + E * Real.sqrt A)) ^ 4 * (Dζ * E)) * (k * z') := by ring
    _ = _ := by rw [hkz]; ring

end AZCondensed.Local
