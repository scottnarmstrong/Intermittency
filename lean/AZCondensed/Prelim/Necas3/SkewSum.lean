module

public import AZCondensed.Prelim.Necas3.BandEnergy
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalComparisonBridges
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Summing the mixed fractional estimates of the Poisson bands. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (normalizedL2On)
open DivergenceFormProcess.Form
open scoped ENNReal Topology

namespace AZCondensed.Necas

open AZCondensed.Prelim

variable {d : ℕ}

private noncomputable def fractionalKernel (g : Vec d → Vec d) (p : Vec d × Vec d) : HilbertVec d :=
  (euclideanDist p.1 p.2) ^ (-((d : ℝ) + 1 / 2) / 2) •
    (HilbertVec.ofVec (g p.1 - g p.2))

private theorem fractionalKernel_aestronglyMeasurable {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : MemVectorL2 U g) :
    AEStronglyMeasurable (fractionalKernel g) ((volume.restrict U).prod (volume.restrict U)) := by
  have h := (memHilbertVectorL2_hilbertifyVecField hg).aestronglyMeasurable
  have hm : Measurable (fun p : Vec d × Vec d ↦ euclideanDist p.1 p.2) := by
    unfold euclideanDist euclideanNorm vecNormSq vecDot
    fun_prop
  have he : fractionalKernel g = fun p ↦
      (euclideanDist p.1 p.2) ^ (-((d : ℝ) + 1 / 2) / 2) •
        (hilbertifyVecField g p.1 - hilbertifyVecField g p.2) := by
    funext p
    rfl
  rw [he]
  exact (hm.pow_const _).aestronglyMeasurable.smul (h.comp_fst.sub h.comp_snd)

private theorem fractionalKernel_sq (g : Vec d → Vec d) (x y : Vec d) :
    ‖fractionalKernel g (x,y)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (vecNormSq (g x - g y)) *
        ENNReal.ofReal (euclideanDist x y) ^ (-((d : ℝ) + 2 * (1 / 4))) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [fractionalKernel, vecNormSq, vecDot]
  have hp : 0 < euclideanDist x y := (euclideanDist_nonneg _ _).lt_of_ne
    (fun h ↦ hxy (euclideanDist_eq_zero_iff.mp h.symm))
  rw [← ofReal_norm, fractionalKernel, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hp.le _), ← euclideanNorm_eq_norm_ofVec,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (euclideanNorm_nonneg _))
      (by norm_num), ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (vecNormSq_nonneg _)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hp.le _) (euclideanNorm_nonneg _),
    ← Real.rpow_mul hp.le, Real.rpow_two, euclideanNorm_sq, mul_comm]
  congr 2
  ring

private theorem fracSeminorm_eq_kernel_norm {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : MemVectorL2 U g) :
    fracSeminorm (1 / 4) U g = (volume U)⁻¹ ^ (1 / 2 : ℝ) *
      eLpNorm (fractionalKernel g) 2 ((volume.restrict U).prod (volume.restrict U)) := by
  have hm := fractionalKernel_aestronglyMeasurable hg
  rw [fracSeminorm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  congr 2
  rw [lintegral_prod _ (hm.enorm.pow_const _)]
  simp_rw [fractionalKernel_sq]

private theorem gradient_hasSum_ae {ι : Type*} [Countable ι] {U : Set (Vec d)}
    (w : H10Function U) (W : ι → H10Function U)
    (hW : HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (W j)) (ZeroTraceSobolev.ofH10Function w))
    (hnG : Summable (fun j ↦ ‖(W j).gradToHilbertVectorL2‖)) :
    ∀ᵐ x ∂volume.restrict U,
      HasSum (fun j ↦ HilbertVec.ofVec ((W j).grad x)) (HilbertVec.ofVec (w.grad x)) := by
  have hsum := hW.mapL ZeroTraceSobolev.gradient
  have h := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hnG)
  change HasSum (fun j ↦ (W j).gradToHilbertVectorL2) w.gradToHilbertVectorL2 at hsum
  rw [hsum.tsum_eq] at h
  filter_upwards [h, coeFn_toHilbertVectorL2OfVecField w.toH1Function.grad_memVectorL2,
    ae_all_iff.mpr (fun j ↦ coeFn_toHilbertVectorL2OfVecField (W j).toH1Function.grad_memVectorL2)]
    with x hx hw hwj
  change HasSum (fun j ↦ (W j).gradToHilbertVectorL2 x) (w.gradToHilbertVectorL2 x) at hx
  have hw' : w.gradToHilbertVectorL2 x = HilbertVec.ofVec (w.grad x) := hw
  have hwj' (j : ι) : (W j).gradToHilbertVectorL2 x = HilbertVec.ofVec ((W j).grad x) := hwj j
  simp_rw [hwj', hw'] at hx
  exact hx

private theorem fractionalKernel_ae_tsum {ι : Type*} [Countable ι] {U : Set (Vec d)}
    (w : H10Function U) (W : ι → H10Function U)
    (hGradAE : ∀ᵐ x ∂volume.restrict U,
      HasSum (fun j ↦ HilbertVec.ofVec ((W j).grad x)) (HilbertVec.ofVec (w.grad x)))
    (hmem : ∀ j, MemLp (fractionalKernel (W j).grad) 2 ((volume.restrict U).prod (volume.restrict U)))
    (hnK : Summable (fun j ↦ ‖(hmem j).toLp (fractionalKernel (W j).grad)‖)) :
    fractionalKernel w.grad =ᵐ[(volume.restrict U).prod (volume.restrict U)]
      ⇑(∑' j, (hmem j).toLp (fractionalKernel (W j).grad)) := by
  let μ := volume.restrict U
  let K := fun j ↦ (hmem j).toLp (fractionalKernel (W j).grad)
  have hkAE := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hnK)
  have hfst := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (ν := μ)) hGradAE
  have hsnd := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ)) hGradAE
  have hcoe : ∀ᵐ p ∂μ.prod μ, ∀ j, K j p = fractionalKernel (W j).grad p :=
    ae_all_iff.mpr fun j ↦ (hmem j).coeFn_toLp
  filter_upwards [hkAE, hfst, hsnd, hcoe] with p hp hpf hps hKj
  have hsum : HasSum (fun j ↦ fractionalKernel (W j).grad p) (fractionalKernel w.grad p) :=
    (hpf.sub hps).const_smul ((euclideanDist p.1 p.2) ^ (-((d : ℝ) + 1 / 2) / 2))
  change HasSum (fun j ↦ K j p) ((∑' j, K j) p) at hp
  simp_rw [hKj] at hp
  exact hsum.unique hp

/-- A summable majorant for the mixed norms of the bands controls the mixed
norm of their sum. The fractional part is closed under the absolutely
convergent sum in the weighted pair-space L². -/
theorem fracFullNorm_grad_le_of_hasSum {ι : Type*} [Countable ι]
    {U : Set (Vec d)} (hvol0 : volume U ≠ 0) (hvol : volume U ≠ ∞)
    (L : ℤ) (w : H10Function U) (W : ι → H10Function U)
    (hW : HasSum (fun j ↦ ZeroTraceSobolev.ofH10Function (W j)) (ZeroTraceSobolev.ofH10Function w))
    (b : ι → ℝ) (B : ℝ) (hb : ∀ j, 0 ≤ b j) (hB : HasSum b B)
    (hbound : ∀ j, fracFullNorm L U (W j).grad ≤ ENNReal.ofReal (b j)) :
    fracFullNorm L U w.grad ≤ ENNReal.ofReal (2 * B) := by
  let c := Real.sqrt (volume U).toReal⁻¹
  let r := (3 : ℝ)^((L : ℝ) / 4)
  have hc : 0 < c := Real.sqrt_pos.2 (inv_pos.mpr (ENNReal.toReal_pos hvol0 hvol))
  have hr : 0 < r := by positivity
  have hB0 : 0 ≤ B := hB.tsum_eq ▸ tsum_nonneg hb
  have hcl : (volume U)⁻¹ ^ (1 / 2 : ℝ) = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hvol, ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hvol0 hvol),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (by norm_num),
      ← Real.sqrt_eq_rpow]
  have hG (j : ι) : c * ‖(W j).gradToHilbertVectorL2‖ ≤ b j := by
    apply (ENNReal.ofReal_le_ofReal_iff (hb j)).mp
    rw [← normalizedL2_gradient_eq]
    exact (le_self_add (b := ENNReal.ofReal r * fracSeminorm (1 / 4) U (W j).grad)).trans (hbound j)
  have hsumG := hW.mapL (c • ZeroTraceSobolev.gradient)
  change HasSum (fun j ↦ c • (W j).gradToHilbertVectorL2) (c • w.gradToHilbertVectorL2) at hsumG
  have hGtotal : c * ‖w.gradToHilbertVectorL2‖ ≤ B := by
    have H := hsumG.norm_le_of_bounded hB (fun j ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact hG j)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at H
  have hnG : Summable (fun j ↦ ‖(W j).gradToHilbertVectorL2‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hB.summable.mul_left c⁻¹)
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hG j
  have hGradAE := gradient_hasSum_ae w W hW hnG
  let μ := volume.restrict U
  have hK (j : ι) :
      ENNReal.ofReal (r * c) * eLpNorm (fractionalKernel (W j).grad) 2 (μ.prod μ) ≤ ENNReal.ofReal (b j) := by
    rw [ENNReal.ofReal_mul hr.le, mul_assoc, ← hcl, ← fracSeminorm_eq_kernel_norm (W j).toH1Function.grad_memVectorL2]
    exact (le_add_self : ENNReal.ofReal r * fracSeminorm (1 / 4) U (W j).grad ≤
      ENNReal.ofReal (normalizedL2On U (fun x ↦ euclideanNorm ((W j).grad x))) + _).trans (hbound j)
  have hmem (j : ι) : MemLp (fractionalKernel (W j).grad) 2 (μ.prod μ) := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have h' := hK j
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hr hc)).ne'] at h'
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h')
  let K := fun j ↦ (hmem j).toLp (fractionalKernel (W j).grad)
  have hbK (j : ι) : (r * c) * ‖K j‖ ≤ b j := by
    have he := Lp.norm_toLp (fractionalKernel (W j).grad) (hmem j)
    apply (ENNReal.ofReal_le_ofReal_iff (hb j)).mp
    rw [ENNReal.ofReal_mul (mul_nonneg hr.le hc.le), show ‖K j‖ = _ from he,
      ENNReal.ofReal_toReal (hmem j).eLpNorm_ne_top]
    exact hK j
  have hnK : Summable (fun j ↦ ‖K j‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hB.summable.mul_left (r * c)⁻¹)
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hr hc), mul_comm]
    exact hbK j
  have heq := fractionalKernel_ae_tsum w W hGradAE hmem hnK
  have hKsum : (r * c) * ‖∑' j, K j‖ ≤ B := by
    have hsum := (hnK.of_norm).hasSum
    have hnorm := hsum.norm_le_of_bounded (hB.mul_left (r * c)⁻¹) (fun j ↦ by
      rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hr hc), mul_comm]
      exact hbK j)
    rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hr hc), mul_comm] at hnorm
    exact hnorm
  have hKt : ENNReal.ofReal r * fracSeminorm (1 / 4) U w.grad ≤ ENNReal.ofReal B := by
    rw [fracSeminorm_eq_kernel_norm w.toH1Function.grad_memVectorL2, hcl, ← mul_assoc,
      ← ENNReal.ofReal_mul hr.le, eLpNorm_congr_ae heq, ← Lp.enorm_def, ← ofReal_norm,
      ← ENNReal.ofReal_mul (mul_nonneg hr.le hc.le)]
    exact ENNReal.ofReal_le_ofReal hKsum
  rw [fracFullNorm, normalizedL2_gradient_eq, show Real.sqrt (volume U).toReal⁻¹ = c from rfl,
    show (3 : ℝ)^((L : ℝ) / 4) = r from rfl]
  refine (add_le_add (ENNReal.ofReal_le_ofReal hGtotal) hKt).trans_eq ?_
  rw [← ENNReal.ofReal_add hB0 hB0]
  congr 1
  ring

end AZCondensed.Necas
