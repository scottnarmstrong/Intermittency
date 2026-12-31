module

public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Energygood.CutoffAgreement
import SpontaneousStochasticity.Energygood.Coefficient
import SpontaneousStochasticity.Energygood.DefectTail
import SpontaneousStochasticity.Energygood.DerivativeMeasurable
import SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity
import SpontaneousStochasticity.CoarseObservables.DefectContinuity
import SpontaneousStochasticity.Gridholder.ABK
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # The common local event for the omitted block -/

public section

namespace SpontaneousStochasticity.Energygood

open Algsuperdiff.Section4.Support Algsuperdiff.Section5.Support
open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces.Energygood
open scoped ENNReal Matrix.Norms.Elementwise

private theorem block_origin_mem_openCube {d : ℕ} (j : ℤ) :
    (0 : Vec d) ∈ openCube 0 ((3 : ℝ) ^ j) := by
  intro i _
  change (0 : ℝ) - 3 ^ j / 2 < 0 ∧ 0 < (0 : ℝ) + 3 ^ j / 2
  exact ⟨sub_lt_self _ (by positivity), lt_add_of_pos_right _ (by positivity)⟩

private theorem blockFrobenius_continuous {d : ℕ} :
    Continuous (matrixFrobeniusNorm : Mat d → ℝ) := by
  unfold matrixFrobeniusNorm matrixFrobeniusNormSq
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i)).pow 2)

private theorem energygood_measurable_of_cover {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {f : Ω → E} (T : ℕ → Set Ω) (hT : ∀ n, MeasurableSet (T n))
    (hcover : ∀ ω, ∃ n, ω ∈ T n) (hm : ∀ n, Measurable (fun ω : T n => f ω.1)) :
    Measurable f := by
  intro s hs
  have he : f ⁻¹' s = ⋃ n : ℕ, (Subtype.val : T n → Ω) ''
      (fun ω : T n => f ω.1) ⁻¹' s := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := hcover ω
      exact Set.mem_iUnion.2 ⟨n, ⟨⟨ω, hn⟩, hω, rfl⟩⟩
    · intro hω
      obtain ⟨_, j, hj, rfl⟩ := Set.mem_iUnion.1 hω
      exact hj
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.subtype_image (hT n) (hm n hs)

private theorem energygood_orient_skew {d : ℕ} (a : Bool) (K : Mat d)
    (hK : K.transpose = -K) :
    matTranspose (Interfaces.Compare.comparisonOrient a K) =
      -(Interfaces.Compare.comparisonOrient a K) := by
  cases a
  · exact hK
  · change K.transpose.transpose = -K.transpose
    rw [Matrix.transpose_transpose, hK, neg_neg]

private theorem block_defect_measurable_of_skewLp {d : ℕ} [NeZero d]
    [MeasurableSpace (ShellSequence d)]
    (ν : {v : ℝ // 0 < v}) (σ : ℝ) (m : ℤ) (adjoint : Bool)
    [MeasurableSpace (Lp (Mat d) ∞ (volumeMeasureOn (openCubeSet (originCube d (m + 3)))))]
    [BorelSpace (Lp (Mat d) ∞ (volumeMeasureOn (openCubeSet (originCube d (m + 3)))))]
    (K : ShellSequence d → CoarseObservables.CutoffSkewLp (openCubeSet (originCube d (m + 3))))
    (hK : Measurable K)
    (hval : ∀ ω, (fun x => (K ω).1 x) =ᵐ[volumeMeasureOn (openCubeSet (originCube d (m + 3)))]
      fun x => Interfaces.Compare.comparisonOrient adjoint ((blockLocalSkew m ω).1 x)) :
    Measurable (blockLocalDefect (d := d) ν σ m (m + 3) adjoint) := by
  let Q := originCube d (m + 3)
  let T (n : ℕ) : Set (ShellSequence d) := {ω | ‖(K ω).1‖ ≤ (n : ℝ)}
  have hT (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_le (continuous_norm.measurable.comp
      (measurable_subtype_coe.comp hK)) measurable_const
  let k (n : ℕ) (ω : T n) : CoarseObservables.CutoffSkewBall Q n :=
    ⟨(K ω.1).1, ω.2, (K ω.1).2⟩
  let f : ShellSequence d → ℝ := blockLocalDefect ν σ m (m + 3) adjoint
  have hm (n : ℕ) : Measurable (fun ω : T n => f ω.1) := by
    have hk : Measurable (k n) :=
      ((measurable_subtype_coe.comp hK).comp measurable_subtype_coe).subtype_mk
    have hcont := CoarseObservables.continuous_cutoffLinf_defect Q ν n
      (by norm_num : (0 : ℝ) < 1 / 32) (scalarMatrix σ) .infinity (.finite 2) (by trivial)
      (by norm_num [MultiscaleExponent.IsAdmissible])
    have he (ω : T n) : f ω.1 =
        HomogenizationErrorOnCube Q (1 / 32) .infinity (.finite 2)
          (CoarseObservables.cutoffLinfTriadicFamily Q ν n (k n ω)) (scalarMatrix σ) := by
      unfold f blockLocalDefect
      refine blockDefect_eq_of_agree Q _ _ σ fun R hR => ?_
      have hcoeff :=
        CoarseObservables.cutoffLinfTriadicFamily_ae_eq_on_descendant Q R hR ν n (k n ω)
      have hval := (hval ω.1).filter_mono (ae_mono (Measure.restrict_mono hR le_rfl))
      filter_upwards [hcoeff, hval] with x hx hv
      change (k n ω).1 x = _ at hv
      rw [hx, hv]
      exact block_centeredCoeffFamily_origin_toCoeffField ν (blockLocalSkew m ω.1).1
        (blockLocalSkew m ω.1).2 adjoint R x
    simpa only [Function.comp_def, ← he] using hcont.measurable.comp hk
  exact energygood_measurable_of_cover T hT
    (fun ω => exists_nat_ge ‖(K ω).1‖) hm


private noncomputable def energygood_clampTo {d : ℕ} (m : ℤ) :
    C(Vec d, closure (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))) := by
  have hc (x : Vec d) : clampTo 0 (m + 3) x ∈ closure (openCube 0 ((3 : ℝ) ^ (m + 3))) := by
    have hx := clampTo_mem (0 : Vec d) (m + 3) x
    rw [closedCubeAt_eq_closedBall] at hx
    rw [Classical.closure_openCube_eq_supClosedBall 0 (by positivity)]
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hx
  exact ⟨fun x => ⟨clampTo 0 (m + 3) x, hc x⟩,
    (continuous_clampTo 0 (m + 3)).subtype_mk hc⟩

/-- The top signed defect is measurable from the shells at or below the
base scale observed in the enlarged cube. -/
theorem blockLocalDefect_measurable_top {d : ℕ} [NeZero d]
    (ν : {v : ℝ // 0 < v}) (σ : ℝ) (m : ℤ) (adjoint : Bool) :
    @Measurable _ _ (Shell.lowerSigma m (openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3)))) _
      (blockLocalDefect ν σ m (m + 3) adjoint) := by
  let ℓ := m + 3
  let Q := originCube d ℓ
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ ℓ)
  let : CompactSpace (closure U) := Pairing.compactSpace_pairingCubeClosure 0 ℓ
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m U
  let μ := volumeMeasureOn (openCubeSet Q)
  let : IsFiniteMeasure μ := (isOpenBoundedConvexDomain_openCubeSet Q).isFiniteMeasure_restrict_volume
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩
  let χ : C(Vec d, closure U) := energygood_clampTo m
  let : NormedAddCommGroup (BoundedContinuousFunction (Vec d) (Mat d)) :=
    BoundedContinuousFunction.instNormedAddCommGroup
  let : NormedAddCommGroup (BoundedContinuousFunction (closure U) (Mat d)) :=
    BoundedContinuousFunction.instNormedAddCommGroup
  let : NormedSpace ℝ (BoundedContinuousFunction (Vec d) (Mat d)) :=
    BoundedContinuousFunction.instNormedSpace
  let : NormedSpace ℝ (BoundedContinuousFunction (closure U) (Mat d)) :=
    BoundedContinuousFunction.instNormedSpace
  let : MeasurableSpace (BoundedContinuousFunction (Vec d) (Mat d)) := borel _
  let : BorelSpace (BoundedContinuousFunction (Vec d) (Mat d)) := ⟨rfl⟩
  let extend : C(closure U, Mat d) →L[ℝ] (BoundedContinuousFunction (Vec d) (Mat d)) :=
    (BoundedContinuousFunction.compContinuousCLM (Mat d) ℝ χ).comp
      ((ContinuousMap.linearIsometryBoundedOfCompact (closure U) (Mat d) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)
  let raw := CoarseObservables.localCutoff U m
  let sign := fun ω => extend (if adjoint then -raw ω else raw ω)
  let L : BoundedContinuousFunction (Vec d) (Mat d) →L[ℝ] Lp (Mat d) ∞ μ :=
    BoundedContinuousFunction.toLp ∞ μ ℝ
  have hraw : Measurable raw :=
    CoarseObservables.measurable_localCutoff ⟨0, block_origin_mem_openCube ℓ⟩ m
  have hsign : Measurable sign := by
    by_cases ha : adjoint = true
    · simpa only [sign, ite_eq_left ha, Function.comp_def, Pi.neg_apply] using
        extend.continuous.measurable.comp hraw.neg
    · simpa only [sign, ite_eq_right ha, Function.comp_def] using
        extend.continuous.measurable.comp hraw
  have hraw_eq (ω : ShellSequence d) (x : Vec d) :
      extend (raw ω) x = (blockLocalSkew m ω).1 x := rfl
  have sign_eq (ω : ShellSequence d) (x : Vec d) :
      sign ω x = Interfaces.Compare.comparisonOrient adjoint ((blockLocalSkew m ω).1 x) := by
    change extend (if adjoint = true then -raw ω else raw ω) x = _
    by_cases ha : adjoint = true
    · rw [ite_eq_left ha, map_neg]
      change -(extend (raw ω) x) = _
      rw [hraw_eq, Interfaces.Compare.comparisonOrient, ite_eq_left ha, (blockLocalSkew m ω).2]
    · rw [ite_eq_right ha, hraw_eq, Interfaces.Compare.comparisonOrient, ite_eq_right ha]
  let : MeasurableSpace (Lp (Mat d) ∞ μ) := borel _
  let : BorelSpace (Lp (Mat d) ∞ μ) := ⟨rfl⟩
  have hL (ω : ShellSequence d) : (fun x => L (sign ω) x)
      =ᵐ[μ] (sign ω : Vec d → Mat d) :=
    BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ (sign ω)
  have hskew (ω : ShellSequence d) : ∀ᵐ x ∂μ,
      matTranspose (L (sign ω) x) = -(L (sign ω) x) :=
    (hL ω).mono fun x hx =>
      let he := hx.trans (sign_eq ω x)
      (congrArg (matTranspose (d := d)) he).trans
        ((energygood_orient_skew adjoint ((blockLocalSkew m ω).1 x) ((blockLocalSkew m ω).2 x)).trans
          (congrArg (fun M : Mat d => -M) he.symm))
  let K : ShellSequence d → CoarseObservables.CutoffSkewLp (openCubeSet Q) := fun ω =>
    ⟨L (sign ω), hskew ω⟩
  have hK : Measurable K :=
    (L.continuous.measurable.comp hsign).subtype_mk (h := fun ω => (K ω).2)
  have hval (ω : ShellSequence d) : (fun x => (K ω).1 x)
      =ᵐ[volumeMeasureOn (openCubeSet Q)]
      fun x => Interfaces.Compare.comparisonOrient adjoint ((blockLocalSkew m ω).1 x) := by
    have hLp : (fun x => (K ω).1 x) =ᵐ[μ] (sign ω : Vec d → Mat d) :=
      BoundedContinuousFunction.coeFn_toLp ∞ μ ℝ (sign ω)
    exact hLp.mono fun x hx => hx.trans (sign_eq ω x)
  exact @block_defect_measurable_of_skewLp d _ (Shell.lowerSigma m U) ν σ m adjoint
    (borel (Lp (Mat d) ∞ μ)) ⟨rfl⟩ K hK hval

/-- All three tests are measurable from the upper shell index and the
enlarged cube. The same event uses the actual signed cutoff on regular
samples. -/
theorem blockEventStmt_cond : blockEventStmt := by
  intro d hd gamma cstar hg _ P hP ν m c1 h0 hactive η _ _ h Q
  have hh : 4 ≤ h := hactive.2.2.2.1
  have hw : m ≤ m + h := by omega
  have hσ : Shell.lowerSigma m Q ≤ Shell.lowerSigma (m + h) Q :=
    Shell.restrictionSigma_mono (Set.Iic_subset_Iic.2 hw) Set.Subset.rfl
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma (m + h) Q
  have hfalse := (blockLocalDefect_measurable_top ν σ m false).mono hσ le_rfl
  have htrue := (blockLocalDefect_measurable_top ν σ m true).mono hσ le_rfl
  have hcenter := blockFrobenius_continuous.measurable.comp
    (measurable_normalizedUpperBlock_apply P hP ν m h h0 (block_origin_mem_openCube (m + 3)))
  exact ⟨(measurableSet_le (hfalse.max htrue) measurable_const).inter
    ((measurableSet_le (upperBlockDerivativeSize_measurable_local P hP ν m h h0)
      measurable_const).inter (measurableSet_le hcenter measurable_const)),
    fun ω hω x hx => blockLocalSkew_eq_retained hg m hω hx⟩

end SpontaneousStochasticity.Energygood
