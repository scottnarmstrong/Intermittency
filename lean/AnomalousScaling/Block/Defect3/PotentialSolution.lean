module

public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Fresh.Shell.Matrix
import Algsuperdiff.Section4.Provider.ExcessDecay.ForceTransport
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CorrectorMeasurableGradient
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.Sobolev.Foundations.H10Graph
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Measurable norms of the fresh Dirichlet potential

The potential in AZ (e.blk.S) is represented by translated zero-trace
Dirichlet solutions. The measurable gradient determines the scalar
`L²` class by the zero-trace Poincaré inequality.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch01 (volumeAverage_translateSet_eq_comp_addRight)
open Algsuperdiff.Section3 Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_measurable_h10_value {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {V : Set (Vec d)} (hV : IsOpenBoundedConvexDomain V) {u : Ω → H10Function V}
    (hu : Measurable fun ω ↦ (u ω).toH1Function.gradToHilbertVectorL2) :
    Measurable fun ω ↦ ‖(u ω).toH1Function.toScalarL2‖ := by
  let : MeasurableSpace (H10GraphClosedSpace V) := borel _
  let : BorelSpace (H10GraphClosedSpace V) := ⟨rfl⟩
  let G := H10GraphClosed.gradientCLM (U := V)
  have hc : IsClosed (G.range : Set (HilbertVectorL2 V)) :=
    H10GraphClosed.isClosed_range_gradientCLM hV
  let : CompleteSpace G.range := hc.completeSpace_coe
  obtain ⟨_, hG⟩ := H10GraphClosed.exists_antilipschitzWith_gradientCLM hV
  let e := ContinuousLinearEquiv.ofBijective G.rangeRestrict
    (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ hG.injective (congrArg Subtype.val h))
    (LinearMap.range_eq_top.mpr fun y ↦ by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩)
  let v (ω : Ω) : H10GraphClosedSpace V :=
    ⟨((u ω).toH1Function.toScalarL2, (u ω).toH1Function.gradToHilbertVectorL2),
      Submodule.le_topologicalClosure _ (h10_pair_mem_h10GraphSubmodule (u ω))⟩
  have hm : Measurable (fun ω ↦ e (v ω)) := hu.subtype_mk
  have h := H10GraphClosed.valueCLM.continuous.norm.measurable.comp
    (e.symm.continuous.measurable.comp hm)
  simpa only [Function.comp_def, e.symm_apply_apply, H10GraphClosed.valueCLM_apply, v] using h

/-- A weak fresh-potential family with a measurable normalized `L²` norm, in the
finite-band equation used in AZ (e.blk.potential). This holds on every translated cube. -/
theorem blk_exists_measurable_potential {d : ℕ} [NeZero d] (x : Vec d) (L m : ℤ)
    (σ : ℝ) (ξ : Vec d) :
    let V := translateSet x (openCubeSet (originCube d m))
    ∃ ψ : (ℤ → ShellField d) → H10Function V,
      Measurable (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (ψ ω).toH1Function.toFun) ∧
      ∀ ω, ∀ w : H10Function V,
        (∫ z in V, vecDot ((ψ ω).toH1Function.grad z) (w.toH1Function.grad z)) =
          -σ⁻¹ * ∑ k ∈ Finset.Ioc L m, ∫ z in V,
            vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z) := by
  classical
  intro V
  let Q := originCube d m
  let U := openCubeSet Q
  choose v hv using (fun ω : ℤ → ShellField d ↦
    exists_isZeroTraceDirichletRhsWeakSolution_streamForcing Q σ⁻¹ ω L m ξ)
  have hvmeas := measurable_freshShellDirichletGradL2 Q σ⁻¹ L m ξ v hv
  have hval := blk_measurable_h10_value (isOpenBoundedConvexDomain_openCubeSet Q) hvmeas
  let T := ShellField.translateSequence x
  let ψ := fun ω ↦ (v (T ω)).translate x
  refine ⟨ψ, ?_, ?_⟩
  · have hh (ω : ℤ → ShellField d) :
        normalizedL2On V (ψ ω).toH1Function.toFun =
        ‖(v (T ω)).toH1Function.toScalarL2‖ / Real.sqrt ((volume U).toReal) := by
      have h := volumeAverage_translateSet_eq_comp_addRight x U
        (fun z ↦ (ψ ω).toH1Function.toFun z ^ 2)
      change Real.sqrt (volumeAverage (translateSet x U) (fun z ↦ (ψ ω).toH1Function.toFun z ^ 2)) = _
      rw [h]
      simp only [ψ, H10Function.translate_toH1Function, H1Function.translate_toFun, add_sub_cancel_right]
      change normalizedL2On U (v (T ω)).toH1Function.toFun = _
      have hco := H1Function.coeFn_toScalarL2 (v (T ω)).toH1Function
      rw [← Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hco]
      rw [normalizedL2On_eq_toReal_eLpNorm_div (Lp.memLp _), ← Lp.norm_def]
    simp_rw [hh]
    exact ((hval.comp (ShellField.measurable_translateSequence x)).div_const _).const_mul _
  intro ω w
  have hw := hv (T ω) (w.untranslate x)
  simp only [show ∀ z : Vec d, matVecMul 1 z = z from Matrix.one_mulVec] at hw
  change (∫ z in U, vecDot ((v (T ω)).toH1Function.grad z)
    ((w.untranslate x).toH1Function.grad z)) =
      ∫ z in U, vecDot (-(streamForcing σ⁻¹ (T ω) L m ξ z))
        ((w.untranslate x).toH1Function.grad z) at hw
  have hL : (∫ z in U, vecDot ((v (T ω)).toH1Function.grad z)
      ((w.untranslate x).toH1Function.grad z)) =
      ∫ z in V, vecDot ((ψ ω).toH1Function.grad z) (w.toH1Function.grad z) := by
    simpa only [ψ, H10Function.untranslate_toH1Function, H10Function.translate_toH1Function,
      H1Function.untranslate_grad, H1Function.translate_grad, add_sub_cancel_right] using
      setIntegral_comp_addRight_translateSet x U
        (fun z ↦ vecDot ((ψ ω).toH1Function.grad z) (w.toH1Function.grad z))
  have hF (z : Vec d) : -(streamForcing σ⁻¹ (T ω) L m ξ z) =
      (-σ⁻¹) • ∑ k ∈ Finset.Ioc L m, matVecMul (ω k (z + x)) ξ := by
    simp only [streamForcing, ← neg_smul, Cutoff.finiteShellIncrement_apply,
      T]
    congr 1
    exact Matrix.sum_mulVec _ _ _
  rw [← hL, hw]
  have hDot (z : Vec d) :
      vecDot (∑ k ∈ Finset.Ioc L m, matVecMul (ω k (z + x)) ξ) (w.toH1Function.grad (z + x)) =
        ∑ k ∈ Finset.Ioc L m, vecDot (matVecMul (ω k (z + x)) ξ) (w.toH1Function.grad (z + x)) := by
    simp only [vecDot, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hF, H10Function.untranslate_toH1Function, H1Function.untranslate_grad,
    vecDot_smul_left, hDot, integral_const_mul]
  congr 1
  have hVfin : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.2 (by rw [volume_translateSet_eq]; exact (volume_openCubeSet_lt_top Q).ne)
  have hVb : Bornology.IsBounded V := by
    change Bornology.IsBounded (translateSet x (openCubeSet Q))
    rw [← Algsuperdiff.Section4.Provider.ExcessDecay.image_add_eq_translateSet]
    exact (((isBounded_openCubeSet Q).isCompact_closure.image
      (continuous_const.add continuous_id)).isBounded).subset (Set.image_mono subset_closure)
  have hint (k : ℤ) :
      Integrable (fun z ↦ vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z))
        (volume.restrict V) := by
    have hg := AnomalousScaling.Fresh.memVectorL2_oneShellForcing hVb (ω k) ξ
    exact integrable_finsetSum _ fun i _ ↦
      (hg.eval i).integrable_mul (w.toH1Function.grad_memVectorL2.eval i)
  rw [← integral_finsetSum _ (fun k _ ↦ hint k)]
  exact setIntegral_comp_addRight_translateSet x U
    (fun z ↦ ∑ k ∈ Finset.Ioc L m, vecDot (matVecMul (ω k z) ξ) (w.toH1Function.grad z))

end AnomalousScaling.Block
