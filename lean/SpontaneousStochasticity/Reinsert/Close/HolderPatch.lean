module

public import SpontaneousStochasticity.Pairing.Basic
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.Foundations.H1Graph.Graph
import Algsuperdiff.Section5.Support.Representative

/-! # Aligning the potentials on the observation cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory
open scoped ENNReal

/-- Potentials with the same gradient differ by their mean offset. -/
theorem reinsertion_equal_gradient_offset {d : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (v u : H1Function U)
    (hg : v.grad =ᵐ[volumeMeasureOn U] u.grad) :
    (fun x => v x - integralAverage U (v - u : H1Function U).toFun) =ᵐ[volumeMeasureOn U] u.toFun := by
  let : IsFiniteMeasure (volumeMeasureOn U) := hU.isFiniteMeasure_restrict_volume
  let f := v - u
  have hf : f.grad =ᵐ[volumeMeasureOn U] 0 := by
    filter_upwards [hg] with x hx
    rw [H1Function.sub_grad]
    change v.grad x - u.grad x = (0 : Vec d)
    rw [hx, sub_self]
  have hzero : f.gradToVectorL2 = 0 := by
    apply Lp.ext
    exact f.coeFn_gradToVectorL2.trans (hf.trans (Lp.coeFn_zero _ _ _).symm)
  have hn := (h1CoerciveEstimate_of_isOpenBoundedConvexDomain hU).bound_subAverage f
  rw [hzero, norm_zero, mul_zero, H1MeanZeroFunction.valueL2Norm] at hn
  have he : f.toMeanZero.toScalarL2 = 0 := norm_le_zero_iff.mp hn
  have ha := f.toMeanZero.toH1Function.coeFn_toScalarL2
  rw [H1Function.toMeanZero_toH1Function] at ha
  change (f.toMeanZero.toScalarL2 : Vec d → ℝ) =ᵐ[volumeMeasureOn U] f.subAverage at ha
  rw [he] at ha
  filter_upwards [ha.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
  rw [H1Function.subAverage_apply] at hx
  have hval : f.toFun x = v x - u x := congrFun (H1Function.sub_toFun v u) x
  have heq : v x - u x - integralAverage U f.toFun = 0 := by
    simpa only [hval, Pi.zero_apply] using hx
  change v x - integralAverage U f.toFun = u x
  linarith only [heq]

private theorem reinsertion_holder_shift {d : ℕ} (U : Set (Vec d)) (α : ℝ)
    (f : Vec d → ℝ) (b : ℝ) :
    Pairing.pairingHolderSeminormOn U α (fun x => f x - b) =
      Pairing.pairingHolderSeminormOn U α f := by
  simp only [Pairing.pairingHolderSeminormOn, sub_sub_sub_cancel_right]

private theorem reinsertion_holder_eqOn {d : ℕ} (U : Set (Vec d)) (α : ℝ)
    {f g : Vec d → ℝ} (h : Set.EqOn f g U) :
    Pairing.pairingHolderSeminormOn U α f = Pairing.pairingHolderSeminormOn U α g := by
  unfold Pairing.pairingHolderSeminormOn
  congr 1
  funext x
  congr 1
  funext hx
  congr 1
  funext y
  congr 1
  funext hy
  simp only [h hx, h hy]

private theorem reinsertion_patch_ae {d : ℕ} {ι : Type*} [Countable ι]
    (U : ι → Set (Vec d)) (hU : ∀ i, IsOpen (U i))
    (f : Vec d → ℝ) (g : ι → Vec d → ℝ)
    (hc : ∀ i, ContinuousOn (g i) (U i))
    (he : ∀ i, g i =ᵐ[volume.restrict (U i)] f) :
    ∃ F : Vec d → ℝ, F =ᵐ[volume] f ∧ ∀ i, Set.EqOn F (g i) (U i) := by
  classical
  have hab (i j : ι) : Set.EqOn (g i) (g j) (U i ∩ U j) := by
    have hi : g i =ᵐ[volume.restrict (U i ∩ U j)] f := (he i).filter_mono (ae_mono (Measure.restrict_mono_set volume Set.inter_subset_left))
    have hj : g j =ᵐ[volume.restrict (U i ∩ U j)] f := (he j).filter_mono (ae_mono (Measure.restrict_mono_set volume Set.inter_subset_right))
    exact Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn ((hU i).inter (hU j))
      (hi.trans hj.symm) ((hc i).mono Set.inter_subset_left) ((hc j).mono Set.inter_subset_right)
  let F (x : Vec d) : ℝ := if h : ∃ i, x ∈ U i then g h.choose x else f x
  refine ⟨F, ?_, ?_⟩
  · have hh (i : ι) := (ae_restrict_iff' (hU i).measurableSet).1 (he i)
    filter_upwards [ae_all_iff.2 hh] with x hx
    by_cases h : ∃ i, x ∈ U i
    · exact (dite_eq_left h).trans (hx h.choose h.choose_spec)
    · exact dite_eq_right h
  · intro i x hx
    have h : ∃ i, x ∈ U i := ⟨i, hx⟩
    exact (dite_eq_left h).trans (hab h.choose i ⟨h.choose_spec, hx⟩)

/-- Align the local representatives by their mean offset from one common
potential. The aligned patch retains the gradient and scalar L² class on
the parent and the Hölder seminorm on each observation cube. -/
theorem exists_reinsertion_aligned_cover {d : ℕ} {ι : Type*} [Countable ι]
    {W : Set (Vec d)} (hW : MeasurableSet W)
    (U : ι → Set (Vec d)) (hU : ∀ i, IsOpenBoundedConvexDomain (U i))
    (hUW : ∀ i, U i ⊆ W) (u : H1Function W) (v : ∀ i, H1Function (U i))
    (hg : ∀ i, (v i).grad =ᵐ[volumeMeasureOn (U i)] u.grad)
    {α : ℝ} (hα : 0 < α)
    (hv : ∀ i, Pairing.pairingHolderSeminormOn (U i) α (v i).toFun < ∞) :
    ∃ w : H1Function W, w.grad = u.grad ∧ w.toScalarL2 = u.toScalarL2 ∧
      ∀ i, Pairing.pairingHolderSeminormOn (U i) α w.toFun =
        Pairing.pairingHolderSeminormOn (U i) α (v i).toFun := by
  let r (i : ι) := u.restrict (hU i).isOpen (hUW i)
  let b (i : ι) := integralAverage (U i) (v i - r i : H1Function (U i)).toFun
  let g (i : ι) (x : Vec d) := v i x - b i
  have hg' (i : ι) : g i =ᵐ[volume.restrict (U i)] u.toFun :=
    reinsertion_equal_gradient_offset (hU i) (v i) (r i) (hg i)
  have hgc (i : ι) : ContinuousOn (g i) (U i) :=
    (Blocksetup.blocksetup_continuousOn_of_holder hα (hv i)).sub continuousOn_const
  obtain ⟨f, hf, hEq⟩ := reinsertion_patch_ae U (fun i => (hU i).isOpen) u.toFun g hgc hg'
  obtain ⟨w, hwg, hwl, _, hwe⟩ := Blocksetup.exists_blocksetup_representative hW u f
    (hf.filter_mono (ae_mono Measure.restrict_le_self))
  refine ⟨w, hwg, hwl, fun i => ?_⟩
  exact (reinsertion_holder_eqOn (U i) α ((hwe.mono (hUW i)).trans (hEq i))).trans
    (reinsertion_holder_shift (U i) α (v i).toFun (b i))

end SpontaneousStochasticity.Reinsert
