module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import AZCondensed.Maximal.Basic.OrderRange

/-! # Moments of the local forced gradient. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Topology

namespace AZCondensed.Maximal

/-- The nonnegative integral moment with its reciprocal-exponent root. -/
noncomputable abbrev lintegralRootMoment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℝ) (f : Ω → ℝ≥0∞) := (∫⁻ ω, (f ω) ^ r ∂μ) ^ (1 / r)

theorem lintegralRootMoment_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 0 ≤ r) {f g : Ω → ℝ≥0∞} (hfg : f ≤ᵐ[μ] g) :
    lintegralRootMoment μ r f ≤ lintegralRootMoment μ r g :=
  ENNReal.rpow_le_rpow (lintegral_mono_ae (hfg.mono fun _ h ↦ ENNReal.rpow_le_rpow h hr))
    (one_div_nonneg.mpr hr)

theorem lintegralRootMoment_exponent_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    lintegralRootMoment μ r f ≤ lintegralRootMoment μ s f := by
  have hs : 0 < s := hr.trans_le hrs
  have hdiv : 0 ≤ r / s := div_nonneg hr.le hs.le
  have hx : 0 ≤ 1 - r / s := sub_nonneg.mpr ((div_le_iff₀ hs).2 (by simpa using hrs))
  have H := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const s)
    (aemeasurable_const (b := (1 : ℝ≥0∞)) (μ := μ)) hdiv hx
    (add_sub_cancel _ _ : r / s + (1 - r / s) = 1)
  simp only [ENNReal.one_rpow, mul_one, lintegral_one, measure_univ,
    ← ENNReal.rpow_mul, show s * (r / s) = r by field_simp] at H
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hr.le)
  rw [← ENNReal.rpow_mul, show r / s * (1 / r) = 1 / s by field_simp] at H'
  exact H'

theorem lintegralRootMoment_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hst : r / s + r / t = 1) :
    lintegralRootMoment μ r (fun ω ↦ f ω * g ω) ≤ lintegralRootMoment μ s f * lintegralRootMoment μ t g := by
  have H := ENNReal.lintegral_mul_norm_pow_le (hf.pow_const s) (hg.pow_const t)
    (div_nonneg hr.le hs.le) (div_nonneg hr.le ht.le) hst
  simp only [← ENNReal.rpow_mul, show s * (r / s) = r by field_simp,
    show t * (r / t) = r by field_simp, ← ENNReal.mul_rpow_of_nonneg _ _ hr.le] at H
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hr.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show r / s * (1 / r) = 1 / s by field_simp, show r / t * (1 / r) = 1 / t by field_simp] at H'
  exact H'

theorem lintegralRootMoment_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (C : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    lintegralRootMoment μ p (fun ω ↦ C * f ω) = C * lintegralRootMoment μ p f := by
  simp_rw [lintegralRootMoment, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [lintegral_const_mul'' _ (hf.pow_const _), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem lintegralRootMoment_completion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ) :
    let Ω' := NullMeasurableSpace Ω μ
    let f' : Ω' → ℝ≥0∞ := f
    AEMeasurable f' μ.completion ∧ lintegralRootMoment μ.completion r f' = lintegralRootMoment μ r f := by
  intro Ω' f'
  let j : Ω' → Ω := id
  have hmp : MeasurePreserving j μ.completion μ := by
    have hj : Measurable j := fun _ h ↦ h.nullMeasurableSet
    refine ⟨hj, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hj hs]
    rfl
  refine ⟨hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving, ?_⟩
  have hf' : AEMeasurable (fun ω : Ω ↦ f ω ^ r) (Measure.map j μ.completion) := by
    rw [hmp.map_eq]
    exact hf.pow_const _
  simp only [lintegralRootMoment]
  congr 1
  change (∫⁻ ω, (fun a : Ω ↦ f a ^ r) (j ω) ∂μ.completion) = _
  rw [← lintegral_map' hf' hmp.measurable.aemeasurable, hmp.map_eq]

/-- Hölder's inequality at orders `8q, 8q, 2q` yields two gradient moments
from the pointwise forced bound and the normalized error moment. -/
theorem local_forced_root_moments_of_gradient_bound (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_errors_normalized :
      2 ≤ d → ∃ J : ℕ, 64 ≤ J ∧
      ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
      ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
        AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L))) M.P.toMeasure ∧
        (∫⁻ ω, (ENNReal.ofReal
          (homogenizationError z m (1 / 16)
            (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
            (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (q * γ) *
            ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)))
    (K A : ℝ) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ (γ * (blockLength γ : ℝ)) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ j : ℤ), x ∈ cube z₀ (m₀ - 2) →
    3 ≤ m₀ - j → ((m₀ - j : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ A * p →
    let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
    let μ := M.P.toMeasure.completion
    let W := cube z₀ m₀
    ∀ (u : Ω → H1Function W) (G : Ω → VectorL2 W) (D : Ω → ℝ),
    let U : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M j) *
      vectorNormalizedL2On (cube x j) (u ω).grad)
    let N := fun ω ↦ normalizedSize M m₀ W (u ω) (G ω)
    let E : Ω → ℝ := fun ω ↦ homogenizationError x (j + 2) (1 / 16)
      (fun y ↦ coeffField M.nu m₀ ω y - coarseShellAverage x (j + 2) m₀ ω) (sigmaBar M (j + 2))
    AEMeasurable U μ → AEMeasurable N μ → AEMeasurable D μ →
    (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (K * Real.sqrt γ)) ∂μ) ≤ 2 →
    (∀ᵐ ω ∂μ, U ω ≤ ENNReal.ofReal (K * (1 + E ω) ^ 4 * D ω) * N ω) →
    (∫⁻ ω, (U ω) ^ (4 * q / 3) ∂μ) ^ (1 / (4 * q / 3)) ≤
      ENNReal.ofReal C * (∫⁻ ω, (N ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) ∧
    (∫⁻ ω, (U ω) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ ω, (N ω) ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
  obtain ⟨J, _, Herr⟩ := e_errors_normalized hd
  obtain ⟨B, δ, hB, hδ, hδ₄, Herr⟩ := Herr cstar hcstar.1 hcstar.2
  let L : ℝ := (32 * A * K) ^ 2
  have hL : 1 ≤ L := by
    dsimp [L]
    have h := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 32) hA) hK
    exact one_le_pow₀ h
  have hevent : ∀ᶠ γ : ℝ in 𝓝[>] 0, L ≤ (blockLength γ : ℝ) := by
    filter_upwards [tendsto_atBot.1 (Real.tendsto_logb_nhdsGT_zero (by norm_num : (1 : ℝ) < 3))
      (-(4 / 3) * L)] with γ hγ
    calc
      L ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by linarith only [hγ]
      _ ≤ (3 / 4 : ℝ) * |Real.logb 3 γ| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)
      _ ≤ _ := Int.le_ceil _
  obtain ⟨δ', hδ', hlarge⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp hevent
  let C := K * (1 + 4 * B) ^ 4 * 2
  have hC : 1 ≤ C := by
    dsimp [C]
    have hb : 1 ≤ 1 + 4 * B := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hb)) (by norm_num)
  refine ⟨C, min δ δ', hC, lt_min hδ hδ', (min_le_left _ _).trans hδ₄, ?_⟩
  intro γ hγ hsmall p hp hpr M hM hR z₀ x m₀ j hx hj hgap q hq hqA Ω μ W u G D U N E hU hN hD hDm hpoint
  let : IsProbabilityMeasure μ := ⟨(Measure.completion_apply M.P.toMeasure _).trans measure_univ⟩
  have hδγ : γ ≤ δ := hsmall.trans (min_le_left _ _)
  have hγ₄ : γ ≤ 1 / 4 := hδγ.trans hδ₄
  have hq₀ : 0 < q := by linarith
  have hγ₀ := Real.sqrt_pos.2 hγ
  have hLg : L ≤ (blockLength γ : ℝ) := hlarge ⟨hγ, hsmall.trans (min_le_right _ _)⟩
  have hlpos : 0 < (blockLength γ : ℝ) := by linarith only [hL, hLg]
  have hroot : 32 * A * K ≤ Real.sqrt (blockLength γ : ℝ) :=
    (Real.le_sqrt (by positivity) hlpos.le).2 hLg
  have hpr' : p * Real.sqrt γ ≤ 1 / Real.sqrt (blockLength γ : ℝ) := by
    have hpr₀ : p ≤ (γ * (blockLength γ : ℝ)) ^ (-1 / 2 : ℝ) := by
      simpa only [neg_div] using hpr
    have H := (order_range_bounds hγ hγ₄ hp hpr₀).1
    change p * Real.sqrt γ ≤ (blockLength γ : ℝ) ^ (-1 / 2 : ℝ) at H
    rw [neg_div, Real.rpow_neg hlpos.le, ← Real.sqrt_eq_rpow, ← one_div] at H
    exact H
  have horder : (32 * A * K) * (p * Real.sqrt γ) ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans
      ((le_div_iff₀ (Real.sqrt_pos.2 hlpos)).1 hpr')
  have hqOrd : 32 * q * Real.sqrt γ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hqA (by positivity : 0 ≤ 32 * Real.sqrt γ)
    have h' := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ 32 * A * p * Real.sqrt γ)
    nlinarith only [h, h', horder]
  have hDOrd : 8 * q ≤ 1 / (K * Real.sqrt γ) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hqA (by positivity : 0 ≤ 8 * K * Real.sqrt γ)
    linarith only [show 32 * A * K * (p * Real.sqrt γ) ≤ 1 from horder,
      show 8 * q * (K * Real.sqrt γ) ≤ 8 * A * K * (p * Real.sqrt γ) by nlinarith only [h]]
  have herrOrd : 32 * q ≤ 3 * γ⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hγ).2
    have ht := mul_le_mul_of_nonneg_right hqOrd (Real.sqrt_nonneg γ)
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hγ.le] at ht
    have hs : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    linarith only [ht, hs]
  let i := j + 2
  have hi : i ≤ m₀ := by dsimp [i]; omega
  obtain ⟨hemeas, hem⟩ := Herr γ hγ hδγ M hM hR x i m₀ (32 * q) (by linarith) herrOrd
  rw [min_eq_left hi, max_eq_right (sub_nonpos.mpr hi), Int.cast_zero, neg_zero, zero_div,
    Real.rpow_zero] at hem
  rw [min_eq_left hi] at hemeas
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (E ω)
  let e : Ω → ℝ≥0∞ := fun ω ↦ 1 + f ω
  let D' : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (D ω)
  obtain ⟨hf, hfint⟩ := lintegralRootMoment_completion M.P.toMeasure hemeas.ennreal_ofReal (32 * q)
  have hf' : lintegralRootMoment μ (32 * q) f ≤ ENNReal.ofReal (4 * B) := by
    rw [hfint]
    refine hem.trans (ENNReal.ofReal_le_ofReal ?_)
    have hs : Real.sqrt γ ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    have hsq : Real.sqrt (32 * q * γ) ≤ 2 := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by norm_num, ?_⟩
      have hh := (le_div_iff₀ hγ).1 (by rwa [div_eq_mul_inv] :
        32 * q ≤ 3 / γ)
      linarith
    calc
      _ ≤ (B * 2) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by linarith))
        (by linarith only [hs]) (by positivity) (by positivity)
      _ = _ := by ring
  have he : AEMeasurable e μ := hf.const_add _
  have he' : lintegralRootMoment μ (32 * q) e ≤ ENNReal.ofReal (1 + 4 * B) := by
    have H := ENNReal.lintegral_Lp_add_le (aemeasurable_const (b := (1 : ℝ≥0∞))) hf
      (by linarith : 1 ≤ 32 * q)
    simp only [ENNReal.one_rpow, lintegral_one, measure_univ] at H
    exact (H.trans (add_le_add_right hf' 1)).trans_eq (by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one])
  have hd' : lintegralRootMoment μ (8 * q) D' ≤ 2 := by
    apply (lintegralRootMoment_exponent_le hD.ennreal_ofReal (by positivity) hDOrd).trans
    refine (ENNReal.rpow_le_rpow hDm (by positivity)).trans ?_
    calc
      _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ (by positivity : 0 < 1 / (K * Real.sqrt γ))).2
          (by linarith only [hq, hDOrd]))
      _ = 2 := ENNReal.rpow_one _
  let f₄ : Ω → ℝ≥0∞ := fun ω ↦ e ω ^ (4 : ℝ)
  have hf₄ : AEMeasurable f₄ μ := he.pow_const _
  have hfm : lintegralRootMoment μ (8 * q) f₄ ≤ (ENNReal.ofReal (1 + 4 * B)) ^ (4 : ℝ) := by
    have H := ENNReal.rpow_le_rpow he' (by norm_num : (0 : ℝ) ≤ 4)
    simp only [lintegralRootMoment, ← ENNReal.rpow_mul] at H
    change (∫⁻ ω, (e ω ^ (4 : ℝ)) ^ (8 * q) ∂μ) ^ (1 / (8 * q)) ≤ _
    simp_rw [← ENNReal.rpow_mul, show (4 : ℝ) * (8 * q) = 32 * q by ring]
    have hEq : 1 / (32 * q) * 4 = 1 / (8 * q) := by field_simp; norm_num
    rwa [hEq] at H
  let fD : Ω → ℝ≥0∞ := fun ω ↦ f₄ ω * D' ω
  have hfD : AEMeasurable fD μ := hf₄.mul hD.ennreal_ofReal
  have hfm' := lintegralRootMoment_mul_le hf₄ hD.ennreal_ofReal (r := 4 * q) (s := 8 * q) (t := 8 * q)
    (by positivity) (by positivity) (by positivity) (by field_simp; norm_num)
  have hpm := lintegralRootMoment_mul_le hfD hN (r := 4 * q / 3) (s := 4 * q) (t := 2 * q)
    (by positivity) (by positivity) (by positivity) (by field_simp; norm_num)
  have hpoint' : U ≤ᵐ[μ] fun ω ↦ ENNReal.ofReal K * (fD ω * N ω) := by
    filter_upwards [hpoint] with ω ho
    have h0 : 0 ≤ E ω := Real.sqrt_nonneg _
    refine ho.trans_eq ?_
    dsimp only [fD, f₄, e, f, D']
    have hpow : ENNReal.ofReal ((1 + E ω) ^ 4) =
        (ENNReal.ofReal (1 + E ω)) ^ (4 : ℝ) := by
      have H := (ENNReal.ofReal_rpow_of_nonneg (x := 1 + E ω) (p := ((4 : ℕ) : ℝ))
        (by positivity) (by positivity)).symm
      rw [Real.rpow_natCast] at H
      simpa only [Nat.cast_ofNat] using H
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), hpow,
      ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one]
    ring
  have H : lintegralRootMoment μ (4 * q / 3) U ≤ ENNReal.ofReal C * lintegralRootMoment μ (2 * q) N := by
    refine (lintegralRootMoment_mono (by positivity) hpoint').trans ?_
    have hscale := lintegralRootMoment_scale (f := fun ω ↦ fD ω * N ω) (by exact hfD.mul hN)
      (ENNReal.ofReal K) (show 0 < 4 * q / 3 by positivity)
    rw [hscale]
    calc
      _ ≤ ENNReal.ofReal K * (lintegralRootMoment μ (4 * q) fD * lintegralRootMoment μ (2 * q) N) :=
        mul_le_mul' le_rfl hpm
      _ ≤ ENNReal.ofReal K * (((ENNReal.ofReal (1 + 4 * B)) ^ (4 : ℝ) * 2) * lintegralRootMoment μ (2 * q) N) :=
        mul_le_mul' le_rfl (mul_le_mul' (hfm'.trans (mul_le_mul' hfm hd')) le_rfl)
      _ = _ := by
        dsimp only [C]
        have hpow : ENNReal.ofReal ((1 + 4 * B) ^ 4) =
            (ENNReal.ofReal (1 + 4 * B)) ^ (4 : ℝ) := by
          have H' := (ENNReal.ofReal_rpow_of_nonneg (x := 1 + 4 * B) (p := ((4 : ℕ) : ℝ))
            (by positivity) (by positivity)).symm
          rw [Real.rpow_natCast] at H'
          simpa only [Nat.cast_ofNat] using H'
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat, hpow]
        ring
  exact ⟨H, (lintegralRootMoment_exponent_le hU hq₀ (by linarith)).trans H⟩

end AZCondensed.Maximal
