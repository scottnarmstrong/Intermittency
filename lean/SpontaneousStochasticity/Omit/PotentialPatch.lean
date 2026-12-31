module

public import Homogenization.Sobolev.Foundations.CoerciveH1
import Algsuperdiff.Section5.Support.Representative

/-! # A common pointwise representative of the expansion potential -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory

/-- On a connected bounded cube, two potentials of the same weak gradient
can be aligned by adding a constant. -/
theorem exists_omission_potential_offset {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (u v : H1Function U)
    (hgrad : u.grad =ᵐ[volumeMeasureOn U] v.grad) :
    ∃ b : ℝ, (fun x => u.toFun x + b) =ᵐ[volumeMeasureOn U] v.toFun := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let w := u - v
  have hw : w.grad =ᵐ[volumeMeasureOn U] 0 := by
    filter_upwards [hgrad] with x hx
    rw [H1Function.sub_grad]
    change u.grad x - v.grad x = (0 : Vec d)
    rw [hx, sub_self]
  have hzero : w.gradToVectorL2 = 0 := by
    apply Lp.ext
    exact w.coeFn_gradToVectorL2.trans (hw.trans (Lp.coeFn_zero _ _ _).symm)
  have hn := (h1CoerciveEstimate_of_isOpenBoundedConvexDomain hU).bound_subAverage w
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have he : w.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have huv := w.toMeanZero.toH1Function.coeFn_toScalarL2
  rw [H1Function.toMeanZero_toH1Function] at huv
  change (w.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn U] w.subAverage at huv
  rw [he] at huv
  have hval := huv.symm.trans (Lp.coeFn_zero _ _ _)
  refine ⟨-integralAverage U w, ?_⟩
  filter_upwards [hval] with x hx
  have hn' : u.toFun x - v.toFun x - integralAverage U w = 0 := by
    simpa only [H1Function.subAverage_apply, w, H1Function.sub_toFun, Pi.sub_apply, Pi.zero_apply] using hx
  linarith only [hn']

/-- Continuous local versions of a fixed potential agree throughout each
open intersection. They give a single version with the original values
almost everywhere, so each local seminorm applies to the same function. -/
theorem exists_omission_common_potential {d : ℕ} {ι : Type*} [Countable ι]
    (U : ι → Set (Vec d)) (hU : ∀ i, IsOpen (U i))
    (f : Vec d → ℝ) (g : ι → Vec d → ℝ)
    (hg : ∀ i, ContinuousOn (g i) (U i))
    (he : ∀ i, g i =ᵐ[volume.restrict (U i)] f) :
    ∃ F : Vec d → ℝ, F =ᵐ[volume] f ∧ ∀ i, Set.EqOn F (g i) (U i) := by
  classical
  have hagree (i j : ι) : Set.EqOn (g i) (g j) (U i ∩ U j) := by
    have hi : g i =ᵐ[volume.restrict (U i ∩ U j)] f := (he i).filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))
    have hj : g j =ᵐ[volume.restrict (U i ∩ U j)] f := (he j).filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl))
    exact Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn ((hU i).inter (hU j))
      (hi.trans hj.symm) ((hg i).mono Set.inter_subset_left) ((hg j).mono Set.inter_subset_right)
  let F (x : Vec d) : ℝ := if h : ∃ i, x ∈ U i then g (Classical.choose h) x else f x
  refine ⟨F, ?_, ?_⟩
  · have hh (i : ι) : ∀ᵐ x ∂volume, x ∈ U i → g i x = f x :=
      (ae_restrict_iff' (hU i).measurableSet).1 (he i)
    filter_upwards [ae_all_iff.2 hh] with x hx
    by_cases h : ∃ i, x ∈ U i
    · exact (dite_eq_left h).trans (hx (Classical.choose h) (Classical.choose_spec h))
    · exact dite_eq_right h
  · intro i x hx
    let h : ∃ j, x ∈ U j := ⟨i, hx⟩
    exact (dite_eq_left h).trans (hagree (Classical.choose h) i ⟨Classical.choose_spec h, hx⟩)

end SpontaneousStochasticity.Omit
