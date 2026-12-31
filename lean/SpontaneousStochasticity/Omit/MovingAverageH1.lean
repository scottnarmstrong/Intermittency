module

public import SpontaneousStochasticity.Omit.AveragedWeakGradient
public import Homogenization.Sobolev.H1.Translation
import Homogenization.Sobolev.Fractional.ConvexApproxGagliardoSmoothing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The Sobolev moving average on the expansion cube -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory
open scoped ENNReal

private theorem omission_product_add_map_le {d : ℕ} (W U : Set (Vec d))
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (hWU : ∀ᵐ y ∂η, translateSet y W ⊆ U) :
    Measure.map (fun p : Vec d × Vec d => p.1 + p.2) ((volume.restrict W).prod η) ≤ volume.restrict U := by
  let T := fun p : Vec d × Vec d => p.1 + p.2
  have hT : Measurable T := measurable_fst.add measurable_snd
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hT hs, Measure.prod_apply_symm (hT hs)]
  have hs' (y : Vec d) (hy : translateSet y W ⊆ U) :
      volume.restrict W ((fun x => (x, y)) ⁻¹' (T ⁻¹' s)) ≤ volume.restrict U s := by
    have h := measurePreserving_addRight_restrict_translateSet y W
    change volume.restrict W ((fun x => x + y) ⁻¹' s) ≤ _
    rw [← Measure.map_apply h.measurable hs, h.map_eq]
    exact (Measure.restrict_mono hy le_rfl) s
  exact (lintegral_mono_ae (hWU.mono fun y hy => hs' y hy)).trans_eq (by simp)

private theorem omission_memLp_two_average_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (η : Measure Y) [IsProbabilityMeasure η]
    {f : X × Y → ℝ} (hf : MemLp f 2 (μ.prod η)) :
    MemLp (fun x => ∫ y, f (x, y) ∂η) 2 μ := by
  have hsec : ∀ᵐ x ∂μ, ∀ᵐ y ∂η, f (x, y) = hf.aestronglyMeasurable.mk f (x, y) :=
    Measure.ae_ae_eq_of_ae_eq_uncurry (by
      change f =ᵐ[μ.prod η] hf.aestronglyMeasurable.mk f
      exact hf.aestronglyMeasurable.ae_eq_mk)
  let g := hf.aestronglyMeasurable.mk f
  have hg : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  suffices hh : MemLp (fun x => ∫ y, g (x, y) ∂η) 2 μ by
    exact hh.ae_eq (hsec.mono fun _ hx => (integral_congr_ae hx).symm)
  have hg2 : MemLp g 2 (μ.prod η) := hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk
  have hgSq := hg2.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [ENNReal.toReal_ofNat] at hgSq
  have hgInt : ∀ᵐ x ∂μ, Integrable (fun y => g (x, y)) η := by
    filter_upwards [hgSq.prod_right_ae] with x hx
    have H : MemLp (fun y => g (x, y)) 2 η :=
      (memLp_two_iff_integrable_sq_norm
        ((hg.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).2
        (by simpa only [Real.rpow_two, Function.comp_apply, id_eq] using hx)
    exact H.integrable (by norm_num)
  have hj := lintegral_enorm_rpow_integral_le_lintegral_lintegral μ η
    (H := fun y x => g (x, y)) (by norm_num : (1 : ℝ) ≤ 2)
    hgInt hgSq.prod_right_ae (hg.measurable.enorm.pow_const 2).aemeasurable
  have hfin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2)
    (by norm_num) (by norm_num) hg2.eLpNorm_lt_top
  rw [ENNReal.toReal_ofNat] at hfin
  rw [← lintegral_prod_symm _ (hg.measurable.enorm.pow_const (2 : ℝ)).aemeasurable] at hj
  exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hg.integral_prod_right'.aestronglyMeasurable).2 (by
      simpa only [ENNReal.toReal_ofNat] using hj.trans_lt hfin)

/-- The moving average is an (H^1) function. Its weak gradient is
the average of the original gradient, with the same translations.
The large cube contains all shifted windows used in the average. -/
theorem exists_omission_moving_average_h1 {d : ℕ} {W U : Set (Vec d)}
    [IsFiniteMeasure (volume.restrict W)] (hW : IsOpen W)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (hWU : ∀ᵐ y ∂η, translateSet y W ⊆ U) (u : H1Function U) :
    ∃ v : H1Function W,
      v.toFun = (fun x => ∫ y, u.toFun (x + y) ∂η) ∧
      v.grad = (fun x i => ∫ y, u.grad (x + y) i ∂η) := by
  let μ := volume.restrict W
  let T := fun p : Vec d × Vec d => p.1 + p.2
  have hT : Measurable T := measurable_fst.add measurable_snd
  have hm := omission_product_add_map_le W U η hWU
  have hu : MemLp (fun t => u.toFun (T t)) 2 (μ.prod η) :=
    (u.memL2.mono_measure hm).comp_of_map hT.aemeasurable
  have hg (i : Fin d) : MemLp (fun t => u.grad (T t) i) 2 (μ.prod η) :=
    ((u.gradMemL2 i).mono_measure hm).comp_of_map hT.aemeasurable
  have hh : ∀ᵐ y ∂η, HasWeakGradientOn W (fun x => u.toFun (x + y)) (fun x => u.grad (x + y)) := by
    filter_upwards [hWU] with y hy
    have ho : IsOpen (translateSet y W) := by
      rw [← image_addRight_eq_translateSet]
      exact (Homeomorph.addRight y).isOpenMap _ hW
    exact (H1Function.untranslate y (u.restrict ho hy)).hasWeakGradient
  have huI (f : Vec d × Vec d → ℝ) (hf : MemLp f 2 (μ.prod η)) : Integrable f (μ.prod η) := by
    exact hf.integrable (by norm_num)
  have hweak := omission_weak_gradient_average W η
    (fun x y => u.toFun (x + y)) (fun x y => u.grad (x + y))
    (huI _ hu) (fun i => huI _ (hg i)) hh
  refine ⟨⟨_, _, omission_memLp_two_average_right μ η hu,
    fun i => omission_memLp_two_average_right μ η (hg i), hweak⟩, rfl, rfl⟩

end SpontaneousStochasticity.Omit
