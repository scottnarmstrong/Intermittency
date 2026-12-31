module

public import SpontaneousStochasticity.Newton.CubeBounds
import SpontaneousStochasticity.Newton.Fundamental
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability of the Newtonian pairing on `Q × Q`, for any bounded continuous linear forms -/

public section

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Newton Homogenization WithLp Function
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {z : Vec d} {a : ℝ} {b : Vec d → ℝ}

/-- The product `b(y) ℓ(x)(N(x - y))`, with `N` the Newtonian kernel, is integrable over the square
of the cube (adapted from SS, `Newton/Divergence.lean`). -/
theorem sgf_prod_integrable (hd : 0 < d) (ha : 0 < a) (hb : MemLp b ∞ (volume.restrict (openCube z a)))
    {ℓ : Vec d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)} (hℓ : Continuous ℓ) {C : ℝ}
    (hC : ∀ x, ‖ℓ x‖ ≤ C) :
    Integrable (uncurry fun y x : Vec d => b y * ℓ x (newtonKernel (toLp 2 (x - y))))
      ((volume.restrict (openCube z a)).prod (volume.restrict (openCube z a))) := by
  let μ : Measure (Vec d) := volume.restrict (openCube z a)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hk : Measurable (fun p : Vec d × Vec d => newtonKernel (toLp 2 (p.2 - p.1))) :=
    newton_kernel_measurable.comp <| (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
      (measurable_snd.sub measurable_fst)
  have hev : Continuous (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin d) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm : AEStronglyMeasurable (uncurry fun y x : Vec d => b y * ℓ x (newtonKernel (toLp 2 (x - y))))
      (μ.prod μ) :=
    hb.aestronglyMeasurable.comp_fst.mul
      (hev.measurable.comp ((hℓ.measurable.comp measurable_snd).prodMk hk)).aestronglyMeasurable
  have : IsFiniteMeasure μ := ⟨by simp [μ, Measure.restrict_apply, Classical.volume_openCube_side z ha]⟩
  refine (integrable_prod_iff hm).mpr ?_
  let A := newtonSphereArea d
  let B := lpNorm b ∞ μ
  let L := B * (C * A⁻¹)
  let R : ℝ := (d + 1 : ℝ) * a
  have hA := newton_sphereArea_pos hd
  have hL : 0 ≤ L := mul_nonneg lpNorm_nonneg (mul_nonneg hC0 (inv_nonneg.mpr hA.le))
  have hsection : ∀ᵐ y ∂μ, Integrable (fun x => b y * ℓ x (newtonKernel (toLp 2 (x - y)))) μ ∧
      (∫ x, ‖b y * ℓ x (newtonKernel (toLp 2 (x - y)))‖ ∂μ) ≤ L * (A * R) := by
    filter_upwards [ae_restrict_mem (newton_cube_measurable z a), ae_le_lpNorm_exponent_top hb] with y hy hyb
    let g (x : Vec d) := L * ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d)
    obtain ⟨hi, hI⟩ := newton_cube_radial_bound hd ha (s := 0) zero_lt_one (subset_closure hy)
    simp only [sub_zero, Real.rpow_one, div_one] at hi hI
    have hg : Integrable g μ := hi.const_mul L
    have hfg : ∀ᵐ x ∂μ, ‖b y * ℓ x (newtonKernel (toLp 2 (x - y)))‖ ≤ g x := Filter.Eventually.of_forall fun x => by
      have hnorm : ‖(toLp 2 (x - y) : EuclideanSpace ℝ (Fin d))‖ = ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ :=
        norm_sub_rev (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 y)
      have hm' : ‖ℓ x (newtonKernel (toLp 2 (x - y)))‖ ≤
          C * (A⁻¹ * ‖(toLp 2 (y - x) : EuclideanSpace ℝ (Fin d))‖ ^ ((1 : ℝ) - d)) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hC x) ?_ (norm_nonneg _) hC0)
        rw [← hnorm]
        exact newton_kernel_norm_le hd _
      rw [norm_mul]
      exact (mul_le_mul hyb hm' (norm_nonneg _) lpNorm_nonneg).trans_eq (by dsimp [g, L]; ring)
    have hsec : Measurable (fun x : Vec d => b y * ℓ x (newtonKernel (toLp 2 (x - y)))) := by
      have harg : Measurable (fun x : Vec d => newtonKernel (toLp 2 (x - y))) :=
        newton_kernel_measurable.comp <| (MeasurableEquiv.toLp 2 (Vec d)).measurable.comp
          (measurable_id.sub_const y)
      exact measurable_const.mul (hev.measurable.comp (hℓ.measurable.prodMk harg))
    have hfi := hg.mono' hsec.aestronglyMeasurable hfg
    refine ⟨hfi, (integral_mono_ae hfi.norm hg hfg).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hI hL
  refine ⟨hsection.mono fun _ hy => hy.1, ?_⟩
  refine (integrable_const (L * (A * R))).mono' hm.norm.integral_prod_right' ?_
  filter_upwards [hsection] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hy.2

end IntermittentField
