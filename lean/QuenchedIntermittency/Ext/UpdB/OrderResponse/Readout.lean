module

public import QuenchedIntermittency.Ext.UpdB.OrderResponse.Sine
public import AnomalousScaling.Prelim.HomogDet.Transport
public import AnomalousScaling.Fresh.Shell.Matrix
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Exponents.Oscillation.Limit.Lip
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Energy and measurability readouts for the Dirichlet response -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open AnomalousScaling SpontaneousStochasticity.Cellpair
open scoped ENNReal InnerProductSpace Topology

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The gradient of the identity-coefficient solution has unnormalized
(L^2) norm at most the unnormalized (L^2) norm of the shell. -/
theorem qordResponseGradientLe {U : Set (Vec d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hV : 0 < (volume U).toReal)
    (j : ShellField d) (x ξ : Vec d) (hξ : vecNorm ξ = 1) (v : H10Function U)
    (hv : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) U v.toH1Function
      (fun z ↦ matVecMul (j (z + x)) ξ)) :
    ‖v.toH1Function.gradToHilbertVectorL2‖ ≤ Real.sqrt (volume U).toReal *
      normalizedL2On U (fun z ↦ matrixOperatorNorm (j (z + x))) := by
  let G (z : Vec d) := matVecMul (j (z + x)) ξ
  have hG : MemVectorL2 U G := by
    exact Fresh.memVectorL2_oneShellForcing hUb (ShellField.translate x j) ξ
  have hgn : normalizedL2On U (fun z ↦ vecNorm (v.grad z)) ≤
      normalizedL2On U (fun z ↦ vecNorm (G z)) := by
    simpa only [one_smul, inv_one, one_mul] using
      TwoLevel.dirichlet_grad_bound (σ := 1) zero_lt_one hG v (by simpa only [one_smul] using hv)
  have hc : Continuous fun z ↦ matrixOperatorNorm (j (z + x)) :=
    ShellField.continuous_matrixOperatorNorm.comp (j.1.1.continuous.comp (continuous_id.add continuous_const))
  have hgmem : MemLp (fun z ↦ vecNorm (G z)) 2 (volume.restrict U) :=
    IntermittentField.exosc_memLp_of_continuous hU hUb
      ((Fresh.Vector.continuous_euclideanVecNorm (d := d)).comp
        ((Fresh.continuous_oneShellForcing j ξ).comp (continuous_id.add continuous_const)))
  have hle : normalizedL2On U (fun z ↦ vecNorm (G z)) ≤
      normalizedL2On U (fun z ↦ matrixOperatorNorm (j (z + x))) := by
    unfold normalizedL2On volumeAverage
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le))
    apply integral_mono hgmem.integrable_sq
      (IntermittentField.exosc_memLp_of_continuous hU hUb hc).integrable_sq
    intro z
    apply pow_le_pow_left₀ (vecNorm_nonneg _)
    simpa only [G, hξ, mul_one] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (j (z + x)) ξ
  have hnorm : ‖v.toH1Function.gradToHilbertVectorL2‖ =
      Real.sqrt (volume U).toReal * normalizedL2On U (fun z ↦ vecNorm (v.grad z)) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _))).1
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hV.le, normalizedL2On_sq]
    unfold volumeAverage
    rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    apply integral_congr_ae
    filter_upwards [v.toH1Function.coeFn_gradToHilbertVectorL2] with z hz
    rw [hz, HilbertVec.inner_def, vecNorm_sq_eq_vecNormSq]
    rfl
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (hgn.trans hle) (Real.sqrt_nonneg _)

/-- The oscillation of a family of Dirichlet functions is measurable when its
sine coefficients are measurable. Its absolute value is bounded by the
scale-normalized scalar (L^2) norm. -/
theorem qordResponseOscillation [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (Q : TriadicCube d) (l : ℤ) (v : Ω → H10Function (openCubeSet Q))
    (hcoef : ∀ i, Measurable fun ω ↦ ⟪cellpairSineLp Q i, (v ω).toH1Function.toScalarL2⟫_ℝ) :
    let Y := fun ω ↦ cubeOscillation (openCubeSet Q) l (v ω).toH1Function.toFun
    Measurable Y ∧ ∀ ω, |Y ω| ≤ (3 : ℝ) ^ (-l) *
      (‖(v ω).toH1Function.toScalarL2‖ / Real.sqrt (volume (openCubeSet Q)).toReal) := by
  classical
  intro Y
  let U := openCubeSet Q
  let f (ω : Ω) := (v ω).toH1Function.toScalarL2
  have hU := measurableSet_openCubeSet Q
  have hb := isBounded_openCubeSet Q
  have hfin := (volume_openCubeSet_lt_top Q).ne
  have hvol : 0 < (volume U).toReal := by
    rw [volume_openCubeSet_toReal]
    exact cubeVolume_pos Q
  let b := HilbertBasis.mk (LagrangianIntermittency.floor_orthonormal_cubeSine Q)
    (cellpair_sine_span_topologicalClosure Q).ge
  have hbasis : (b : CellpairSineIndex d → _) = cellpairSineLp Q := HilbertBasis.coe_mk _ _
  let _ : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let _ : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hf : Measurable f := by
    apply measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset (CellpairSineIndex d)))
      (f := fun s ω ↦ ∑ i ∈ s, b.repr (f ω) i • b i)
    · intro s
      apply Finset.measurable_fun_sum
      intro i _
      have hrepr : (fun ω ↦ b.repr (f ω) i) = fun ω ↦ ⟪cellpairSineLp Q i, f ω⟫_ℝ := by
        funext ω
        rw [b.repr_apply_apply, congrFun hbasis i]
      have hh := hcoef i
      rw [← hrepr] at hh
      exact hh.smul measurable_const
    · exact tendsto_pi_nhds.2 fun ω ↦ b.hasSum_repr (f ω)
  constructor
  · have hc : Continuous (fun u : ScalarL2 U ↦ cubeOscillation U l (fun z ↦ u z)) := by
      simpa only [vecDot_zero_left, zero_add] using
        IntermittentField.exosc_continuous_oscillation hU hb hvol (Set.Subset.rfl (s := U)) (0 : Vec d) l
    have he : Y = (fun u : ScalarL2 U ↦ cubeOscillation U l (fun z ↦ u z)) ∘ f := by
      funext ω
      exact TwoLevel.twoLevel_cubeOscillation_congr l (v ω).toH1Function.coeFn_toScalarL2.symm
    rw [he]
    exact hc.measurable.comp hf
  · intro ω
    have h := IntermittentField.exosc_oscillation_sub_le hU hvol hfin l
      (v ω).toH1Function.memL2 (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 (volume.restrict U))
    have hzero : cubeOscillation U l (0 : Vec d → ℝ) = 0 := by
      simp only [cubeOscillation, normalizedL2On, volumeAverage, Pi.zero_apply, integral_zero,
        mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero]
    change |cubeOscillation U l (v ω).toH1Function.toFun - cubeOscillation U l (0 : Vec d → ℝ)| ≤ _ at h
    rw [hzero, sub_zero] at h
    simp only [Pi.zero_apply, sub_zero] at h
    rw [normalizedL2On_eq_toReal_eLpNorm_div (v ω).toH1Function.memL2] at h
    have hn : ‖(v ω).toH1Function.toScalarL2‖ =
        (eLpNorm (v ω).toH1Function.toFun 2 (volume.restrict U)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (v ω).toH1Function.coeFn_toScalarL2]
    rw [hn]
    exact h

end QuenchedIntermittency
