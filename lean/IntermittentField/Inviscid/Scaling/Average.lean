module

public import AnomalousScaling.Frozen.Defs.cubeAverage

/-! Positive dilations of Euclidean space: null sets and normalized averages over `r • U`. -/

public section

open Homogenization MeasureTheory
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

/-- The dilation `x ↦ r • x` carries `volume.restrict U` into null sets of `volume.restrict (r • U)`
after pullback. -/
theorem ivscale_quasiMeasurePreserving {r : ℝ} (hr : 0 < r) (U : Set (Vec d)) :
    Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x) (volume.restrict U)
      (volume.restrict (r • U)) := by
  have hemb := (Homeomorph.smulOfNeZero (α := Vec d) r hr.ne').measurableEmbedding
  have hpre : (fun x : Vec d ↦ r • x) ⁻¹' (r • U) = U := by
    ext x
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨measurable_const_smul r, ?_⟩
  have h := hemb.restrict_map volume (r • U)
  have hpre' : ⇑(Homeomorph.smulOfNeZero (α := Vec d) r hr.ne') ⁻¹' (r • U) = U := hpre
  rw [hpre'] at h
  change (volume.map fun x : Vec d ↦ r • x).restrict (r • U) =
    (volume.restrict U).map fun x : Vec d ↦ r • x at h
  rw [← h, Measure.map_addHaar_smul volume hr.ne', Measure.restrict_smul]
  exact Measure.smul_absolutelyContinuous

/-- Normalized averages over a dilated set are averages of the dilated function. -/
theorem ivscale_volumeAverage {r : ℝ} (hr : 0 < r) (U : Set (Vec d)) (f : Vec d → ℝ) :
    volumeAverage (r • U) f = volumeAverage U (fun x ↦ f (r • x)) := by
  have hvol : (volume (r • U)).toReal = r ^ d * (volume U).toReal := by
    rw [Measure.addHaar_smul_of_nonneg volume hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), Module.finrank_fin_fun]
  have hint : ∫ x in U, f (r • x) = (r ^ d)⁻¹ * ∫ y in r • U, f y := by
    simpa [Vec, Module.finrank_fin_fun] using
      Measure.setIntegral_comp_smul_of_pos (μ := volume) f U hr
  unfold volumeAverage
  rw [hint, hvol]
  by_cases h0 : (volume U).toReal = 0
  · simp [h0]
  · field_simp [(pow_pos hr d).ne']

end IntermittentField
