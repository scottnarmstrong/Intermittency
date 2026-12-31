module

public import SpontaneousStochasticity.Energygood.LoadKernel
public import SpontaneousStochasticity.Energygood.OverlapFractional
public import Algsuperdiff.Section4.Provider.Regularity.HolderGagliardoRadial
import Homogenization.Sobolev.Fractional.AssemblyPieces

/-! # The fractional product estimate for the centered load -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory Algsuperdiff.Section4.Provider.Regularity
open scoped ENNReal

private theorem energygood_load_radial_domination {d : ℕ} (x y : Vec d) {b : ℝ} (hb : 0 < b) :
    ENNReal.ofReal (euclideanDist x y ^ (-b)) ≤ ‖x - y‖ₑ ^ (-b) := by
  by_cases h : x = y
  · subst y
    rw [sub_self, enorm_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hb)]
    exact le_top
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he : ‖x - y‖ ≤ euclideanDist x y := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_le_norm_ofVec _
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hn]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hn he (by linarith))

private theorem energygood_load_l2_square {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {v : α → ℝ} (hv : Measurable v) :
    eLpNorm v 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖v x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hv.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

private theorem energygood_load_cube_ae {d : ℕ} (Q : TriadicCube d) :
    ∀ᵐ x ∂normalizedCubeMeasure Q, x ∈ openCubeSet Q := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  exact (ae_restrict_mem (isOpen_openCubeSet Q).measurableSet).filter_mono (Measure.ae_smul_measure_le _)

private theorem energygood_load_lintegral_prod_bound {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SFinite ν] (K : α × α → ℝ≥0∞) (hK : Measurable K)
    (f : α → ℝ≥0∞) (hf : Measurable f) (M : ℝ≥0∞)
    (hbound : ∀ᵐ x ∂μ, ∫⁻ y, K (x, y) ∂ν ≤ M) :
    (∫⁻ z, f z.1 * K z ∂μ.prod ν) ≤ M * ∫⁻ x, f x ∂μ := by
  have hm : Measurable (fun z : α × α => f z.1 * K z) := (hf.comp measurable_fst).mul hK
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ x, f x * M ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      have hy : Measurable (fun y => K (x, y)) := hK.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hy]
      exact mul_le_mul_right hx _
    _ = _ := (lintegral_mul_const _ hf).trans (mul_comm _ _)

private theorem energygood_load_radial_sections {d : ℕ} (Q : TriadicCube d) {b : ℝ}
    (f : Vec d → ℝ≥0∞) (hf : Measurable f) (M : ℝ≥0∞)
    (hrad : ∀ x ∈ openCubeSet Q, ∫⁻ y in openCubeSet Q, ‖x - y‖ₑ ^ (-b) ∂volume ≤ M) :
    (∫⁻ z, f z.1 * ‖z.1 - z.2‖ₑ ^ (-b) ∂Gagliardo.gagliardoCubeMeasure Q) ≤
      M * ∫⁻ x, f x ∂normalizedCubeMeasure Q := by
  let K := fun z : Vec d × Vec d => ‖z.1 - z.2‖ₑ ^ (-b)
  have hm : Measurable K :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_fst.sub measurable_snd).enorm
  rw [Gagliardo.gagliardoCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  apply energygood_load_lintegral_prod_bound _ _ K hm f hf M
  exact (energygood_load_cube_ae Q).mono hrad

private theorem energygood_load_radial_integral {d : ℕ} (Q : TriadicCube d)
    {r : ℝ} (hr : 0 < r) (hd : 2 ≤ d) (v : Vec d → ℝ) (hv : Measurable v)
    (hball : ∀ x ∈ openCubeSet Q, openCubeSet Q ⊆ Metric.ball x r) :
    let b := (d : ℝ) - 5 / 4
    (∫⁻ z, ‖v z.1‖ₑ ^ (2 : ℝ) * ‖z.1 - z.2‖ₑ ^ (-b)
      ∂Gagliardo.gagliardoCubeMeasure Q) ≤
      ENNReal.ofReal (radialKernelConst d b * r ^ (5 / 4 : ℝ)) *
        eLpNorm v 2 (normalizedCubeMeasure Q) ^ (2 : ℝ) := by
  intro b
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; linarith
  have hbd : b < (d : ℝ) := by dsimp [b]; linarith
  rw [energygood_load_l2_square _ hv]
  have hf : Measurable (fun x => ‖v x‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp hv.enorm
  refine energygood_load_radial_sections Q _ hf _ (fun x hx => ?_)
  have H := lintegral_enorm_sub_rpow_neg_le_of_subset_ball (hball x hx) hr hb hbd
  rw [← Real.rpow_natCast, ← Real.rpow_add hr, show (d : ℝ) + -b = 5 / 4 by dsimp [b]; ring] at H
  exact H

private theorem energygood_load_integral_square {d : ℕ} (Q : TriadicCube d)
    {F : Vec d → Vec d} (hF : Measurable F) :
    (cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two F) ^ 2 =
      ∫⁻ z, ‖cubeEuclideanWspKernel blockLoadOrder FiniteLpExponent.two F z‖ₑ ^ (2 : ℝ)
        ∂Gagliardo.gagliardoCubeMeasure Q := by
  simpa only [FiniteLpExponent.two_exponent, ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    cubeEuclideanWspESeminorm_rpow_eq_lintegral Q blockLoadOrder FiniteLpExponent.two F
      (block_euclideanWspKernel_aestronglyMeasurable Q blockLoadOrder FiniteLpExponent.two hF)

/-- Fractional multiplication at order 3/8 with a bounded Lipschitz vector
factor. The scalar seminorm is expressed in a unit-coordinate embedding, and
the integrable radial term uses normalized L² on the original cube. -/
theorem block_load_product_seminorm_le {d : ℕ} (Q : TriadicCube d) (i : Fin d)
    (hd : 2 ≤ d) {r L H : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hball : ∀ x ∈ openCubeSet Q, openCubeSet Q ⊆ Metric.ball x r)
    (v : Vec d → ℝ) (B : Vec d → Vec d) (hv : Measurable v) (hB : Measurable B)
    (hsize : ∀ y ∈ openCubeSet Q, ‖HilbertVec.ofVec (B y)‖ ≤ L)
    (hDiff : ∀ x ∈ openCubeSet Q, ∀ y ∈ openCubeSet Q,
      ‖HilbertVec.ofVec (B x - B y)‖ ≤ H * euclideanDist x y) :
    cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two (fun x => v x • B x) ≤
      2 * ENNReal.ofReal L *
        cubeEuclideanWspESeminorm Q blockLoadOrder FiniteLpExponent.two (fun x => v x • basisVec i) +
      (2 * ENNReal.ofReal H *
        (ENNReal.ofReal (radialKernelConst d ((d : ℝ) - 5 / 4) * r ^ (5 / 4 : ℝ))) ^ ((2 : ℝ)⁻¹)) *
        eLpNorm v 2 (normalizedCubeMeasure Q) := by
  let b := (d : ℝ) - 5 / 4
  let M := ENNReal.ofReal (radialKernelConst d b * r ^ (5 / 4 : ℝ))
  let p := FiniteLpExponent.two
  let μ := Gagliardo.gagliardoCubeMeasure Q
  let K := cubeEuclideanWspKernel blockLoadOrder p (fun x => v x • basisVec i)
  let a := cubeEuclideanWspESeminorm Q blockLoadOrder p (fun x => v x • basisVec i)
  let e := eLpNorm v 2 (normalizedCubeMeasure Q)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; linarith
  have hbase : Measurable (fun x => v x • basisVec i) := hv.smul measurable_const
  have hk : AEMeasurable (fun z => ‖K z‖ₑ ^ (2 : ℝ)) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (block_euclideanWspKernel_aestronglyMeasurable Q blockLoadOrder p hbase).enorm
  have hpoint (x y : Vec d) (hx : x ∈ openCubeSet Q) (hy : y ∈ openCubeSet Q) :
      ‖cubeEuclideanWspKernel blockLoadOrder p (fun z => v z • B z) (x, y)‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * L ^ 2) * ‖K (x, y)‖ₑ ^ (2 : ℝ) +
        ENNReal.ofReal (2 * H ^ 2) * (‖v x‖ₑ ^ (2 : ℝ) * ‖x - y‖ₑ ^ (-b)) := by
    have H₀ := ENNReal.ofReal_le_ofReal (block_load_product_kernel_sq i v B x y
      (hsize y hy) (hDiff x hx y hy))
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
      (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * L ^ 2),
      show 2 * H ^ 2 * v x ^ 2 * euclideanDist x y ^ (-((d : ℝ) - 5 / 4)) =
        (2 * H ^ 2) * (v x ^ 2 * euclideanDist x y ^ (-b)) by dsimp only [b]; ring,
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * H ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _)] at H₀
    have hv2 : ‖v x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (v x ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    have hnorm (w : HilbertVec d) : ‖w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖w‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hnorm, hnorm, hv2]
    exact H₀.trans (add_le_add_right (mul_le_mul_right
      (mul_le_mul_right (energygood_load_radial_domination x y hb) _) _) _)

  have hmem : ∀ᵐ z ∂μ, z.1 ∈ openCubeSet Q ∧ z.2 ∈ openCubeSet Q := by
    dsimp only [μ, Gagliardo.gagliardoCubeMeasure, cubeMeasure]
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    let hm := (isOpen_openCubeSet Q).measurableSet
    exact (Measure.ae_prod_mem_iff_ae_ae_mem (hm.prod hm)).mpr (by
      filter_upwards [energygood_load_cube_ae Q] with x hx
      filter_upwards [ae_restrict_mem hm] with y hy
      exact ⟨hx, hy⟩)
  have Hsq : cubeEuclideanWspESeminorm Q blockLoadOrder p (fun x => v x • B x) ^ 2 ≤
      ENNReal.ofReal (2 * L ^ 2) * a ^ 2 + ENNReal.ofReal (2 * H ^ 2) * (M * e ^ 2) := by
    dsimp only [p, a]
    rw [energygood_load_integral_square Q (show Measurable (fun x => v x • B x) from hv.smul hB)]
    refine (lintegral_mono_ae (hmem.mono fun z hz => hpoint z.1 z.2 hz.1 hz.2)).trans ?_
    simp only [Prod.mk.eta]
    have hk' : AEMeasurable (fun z => ENNReal.ofReal (2 * L ^ 2) * ‖K z‖ₑ ^ (2 : ℝ)) μ :=
      aemeasurable_const.mul hk
    rw [lintegral_add_left' hk', lintegral_const_mul'' _ hk,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← energygood_load_integral_square Q hbase,
      ← ENNReal.rpow_two e]
    exact add_le_add_right (mul_le_mul_right (energygood_load_radial_integral Q hr hd v hv hball) _) _
  change _ ≤ 2 * ENNReal.ofReal L * a + (2 * ENNReal.ofReal H * M ^ ((2 : ℝ)⁻¹)) * e
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  simp only [ENNReal.rpow_two]
  refine Hsq.trans ?_
  have hM : (M ^ ((2 : ℝ)⁻¹)) ^ (2 : ℕ) = M := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one]
  let X := 2 * ENNReal.ofReal L * a
  let Y := 2 * ENNReal.ofReal H * M ^ ((2 : ℝ)⁻¹) * e
  change _ ≤ (X + Y) ^ 2
  have hc : (2 : ℝ≥0∞) ≤ 2 ^ (2 : ℕ) := by norm_num
  have hX : ENNReal.ofReal (2 * L ^ 2) * a ^ 2 ≤ X ^ 2 := by
    dsimp only [X]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hL,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, mul_pow, mul_pow]
    exact mul_le_mul_left (mul_le_mul_left hc _) _
  have hY : ENNReal.ofReal (2 * H ^ 2) * (M * e ^ 2) ≤ Y ^ 2 := by
    dsimp only [Y]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hH,
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, mul_pow, mul_pow, mul_pow, hM, ← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hc _) _) _
  refine (add_le_add hX hY).trans ?_
  calc
    _ ≤ (X ^ 2 + Y ^ 2) + 2 * X * Y := le_self_add
    _ = _ := by ring

end SpontaneousStochasticity.Energygood
