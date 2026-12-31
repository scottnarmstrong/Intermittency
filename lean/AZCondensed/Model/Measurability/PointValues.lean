module

public import AZCondensed.Model.Measurability.Holder
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.ZerothOrderCarrier
public import Homogenization.CoarseGraining.Definitions
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.InteriorContinuity
import Algsuperdiff.Section5.Support.SolutionSelector
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Interior point values of random weak solutions

The continuous skew coefficient is at each point, so the small-contrast interior Schauder theorem
applies to bounded vector forcing.
-/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped ENNReal Topology

namespace AZCondensed.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem weakSolution_vector_ballTransfer {a : CoeffField d} (z : Vec d)
    {r : ℝ} (hr : 0 < r) {u : H1Function (euclideanBall z r)} {f : Vec d → Vec d}
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall z r) u 0 f) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (ballCoeff a z r) (smallContrastUnitBall d)
      (ballTransfer z hr u) 0 (fun x ↦ f (ballChart z r x)) := by
  intro ψ
  let A (y : Vec d) := vecDot (matVecMul (a y) (u.grad y))
    (ψ.toH1Function.grad (r⁻¹ • (y - z)))
  let B (y : Vec d) := vecDot (f y) (ψ.toH1Function.grad (r⁻¹ • (y - z)))
  have hφ := hu (ballTestTransfer z hr ψ)
  simp only [ballTestTransfer_grad, Pi.zero_apply, zero_mul, integral_zero, zero_sub,
    vecDot_smul_right, integral_const_mul] at hφ
  have he : (∫ y in euclideanBall z r, A y) = -(∫ y in euclideanBall z r, B y) := by
    apply mul_left_cancel₀ (inv_ne_zero hr.ne')
    rw [mul_neg]
    exact hφ
  have hinv (x : Vec d) : r⁻¹ • (r • x + z - z) = x := by
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, ballTransfer_grad]
  have hA := setIntegral_comp_ballChart z hr A
  have hB := setIntegral_comp_ballChart z hr B
  simp only [A, B, hinv] at hA hB
  change (∫ x in smallContrastUnitBall d, vecDot (matVecMul (a (r • x + z))
    (u.grad (r • x + z))) (ψ.toH1Function.grad x)) =
    -(∫ x in smallContrastUnitBall d, vecDot (f (r • x + z)) (ψ.toH1Function.grad x))
  rw [hA, hB, he, mul_neg]

private theorem weakSolution_vector_const_smul {a : CoeffField d} {u : H1Function U}
    {f : Vec d → Vec d} (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 f) (c : ℝ) :
    IsMatrixDivFormWeakSolutionZerothOrderOn (fun x ↦ c • a x) U u 0 (fun x ↦ c • f x) := by
  intro φ
  have h := hu φ
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub] at h ⊢
  simp_rw [smul_matVecMul, vecDot_smul_left, integral_const_mul]
  rw [h, mul_neg]

private theorem smallBall_continuous_vector [NeZero d] (hd : 2 ≤ d) (z : Vec d)
    {r δ : ℝ} (hr : 0 < r) {a : CoeffField d} (hmeas : Measurable a)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ smallContrastThreshold d (1 / 2))
    (hsmall : CoefficientIdentityDistanceLE (euclideanBall z r) a δ)
    {u : H1Function (euclideanBall z r)} {g : Vec d → HilbertVec d}
    (hg : MemLp g ⊤ (volume.restrict (euclideanBall z r)))
    (hweak : IsMatrixDivFormWeakSolutionZerothOrderOn a (euclideanBall z r) u 0
      (fun x ↦ (g x).toVec)) :
    ∃ v : Vec d → ℝ, ContinuousOn v (euclideanBall z (r / 2)) ∧
        v =ᵐ[volume.restrict (euclideanBall z (r / 2))] u.toFun := by
  have : IsFiniteMeasure (volume.restrict (euclideanBall z r)) :=
    (isOpenBoundedConvexDomain_euclideanBall z hr).isFiniteMeasure_restrict_volume
  have hgBp := hg.mono_exponent (p := ENNReal.ofReal (schauderSourceExponent d (1 / 2))) le_top
  have hgmap : MemLp (g) (ENNReal.ofReal (schauderSourceExponent d (1 / 2)))
      ((volume.restrict (smallContrastUnitBall d)).map (ballChart z r)) := by
    rw [map_ballChart_volume_restrict z hr]
    exact hgBp.smul_measure ENNReal.ofReal_ne_top
  have hgchart := (measurableEmbedding_ballChart z hr).memLp_map_measure_iff.mp hgmap
  have hdata : MemVectorLpOn (smallContrastUnitBall d) (schauderSourceExponent d (1 / 2))
      (fun x ↦ (g (ballChart z r x)).toVec) := by
    exact hgchart
  obtain ⟨-, v, hv, hvae, -⟩ := schauder_interior_holder_zerothOrder hd
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1) hδ0 hδ
    (measurable_ballCoeff hmeas z hr)
    (coefficientIdentityDistanceLE_ballCoeff z hr hsmall)
    (weakSolution_vector_ballTransfer z hr hweak) MemLp.zero hdata
  have hmaps : Set.MapsTo (ballChartInv z r) (euclideanBall z (r / 2))
      (smallContrastBall d (1 / 2)) := by
    intro y hy
    refine (ballChart_mem_euclideanBall_iff z hr (ballChartInv z r y)).1 ?_
    rw [ballChart_ballChartInv z hr, show r * (1 / 2 : ℝ) = r / 2 by ring]
    exact hy
  have hsub : euclideanBall z (r / 2) ⊆ euclideanBall z r :=
    euclideanBall_subset_euclideanBall (by positivity) (by linarith)
  refine ⟨fun y ↦ r * v (ballChartInv z r y),
    continuousOn_const.mul (hv.comp (continuous_ballChartInv z r).continuousOn hmaps), ?_⟩
  have hpull := (quasiMeasurePreserving_ballChartInv z hr).ae hvae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hpull] with y hy
  have hy' : v (ballChartInv z r y) = r⁻¹ * u.toFun (r • ballChartInv z r y + z) := by
    simpa only [ballTransfer_toFun] using hy
  rw [hy', show r • ballChartInv z r y + z = y from ballChart_ballChartInv z hr y,
    ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem freeze_local_vector (hU : IsOpen U)
    {ν : ℝ} {a : CoeffField d} {u : H1Function U} {g : Vec d → HilbertVec d}
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 (fun x ↦ (g x).toVec))
    {z : Vec d} {r δ : ℝ} (hrU : euclideanBall z r ⊆ U)
    (hs : symmPart (a z) = ν • (1 : Mat d))
    (hsmall : CoefficientIdentityDistanceLE (euclideanBall z r) (normalizedFrozenCoeff ν a z) δ)
    (hEll : IsEllipticFieldOn 1 ((1 + δ) ^ 2) (euclideanBall z r) (normalizedFrozenCoeff ν a z)) :
    ∃ b : CoeffField d, Measurable b ∧ CoefficientIdentityDistanceLE (euclideanBall z r) b δ ∧
      IsMatrixDivFormWeakSolutionZerothOrderOn b (euclideanBall z r)
        (u.restrict (isOpen_euclideanBall z r) hrU) 0 (fun x ↦ ν⁻¹ • (g x).toVec) := by
  let B := euclideanBall z r
  let uB := u.restrict (isOpen_euclideanBall z r) hrU
  have hbase : IsMatrixDivFormWeakSolutionZerothOrderOn a B uB 0 (fun x ↦ (g x).toVec) := isMatrixDivFormWeakSolutionZerothOrderOn_restrict hU
    (isOpen_euclideanBall z r) hrU hu
  have hskew := sub_scalar_one_isSkew_of_symmPart_eq hs
  have hfrozen := (isMatrixDivFormWeakSolutionZerothOrderOn_sub_skew_const_iff hskew).2 hbase
  have hnorm := weakSolution_vector_const_smul hfrozen ν⁻¹
  classical
  let aLocal : CoeffField d := fun x i j ↦
    if x ∈ B then normalizedFrozenCoeff ν a z x i j else 0
  have hmeas : Measurable aLocal := by simpa only [aLocal, B] using! hEll.1
  have hsmall' : CoefficientIdentityDistanceLE B aLocal δ := by
    filter_upwards [hsmall, ae_restrict_mem (isOpen_euclideanBall z r).measurableSet]
      with x hx hxb
    simpa only [aLocal, hxb, ite_true] using hx
  have hweak : IsMatrixDivFormWeakSolutionZerothOrderOn aLocal B uB 0
      (fun x ↦ ν⁻¹ • (g x).toVec) := by
    intro φ
    rw [← hnorm φ]
    exact setIntegral_congr_fun (isOpen_euclideanBall z r).measurableSet fun x hx ↦ by
      simp only [aLocal, hx, ite_true, normalizedFrozenCoeff]
  exact ⟨aLocal, hmeas, hsmall', hweak⟩

private theorem memLp_restrict_smul {B : Set (Vec d)} (hBU : B ⊆ U)
    {g : Vec d → HilbertVec d} (hg : MemLp g ⊤ (volume.restrict U)) (c : ℝ) :
    MemLp (fun x ↦ c • g x) ⊤ (volume.restrict B) := by
  have hg' : MemLp g ⊤ (volume.restrict B) :=
    hg.mono_measure (Measure.restrict_mono hBU le_rfl)
  exact hg'.const_smul c

private theorem exists_continuous_local_vector [NeZero d] (hd : 2 ≤ d) (hU : IsOpen U)
    {ν : ℝ} (hν : 0 < ν) {a : CoeffField d}
    (hs : ∀ y, symmPart (a y) = ν • (1 : Mat d))
    (hc : ContinuousOn a U) {u : H1Function U} {g : Vec d → HilbertVec d}
    (hg : MemLp g ⊤ (volume.restrict U))
    (hu : IsMatrixDivFormWeakSolutionZerothOrderOn a U u 0 (fun x ↦ (g x).toVec))
    (z : Vec d) (hz : z ∈ U) :
    ∃ r > 0, euclideanBall z r ⊆ U ∧
      ∃ v : Vec d → ℝ, ContinuousOn v (euclideanBall z r) ∧
        v =ᵐ[volume.restrict (euclideanBall z r)] u.toFun := by
  let δ := smallContrastThreshold d (1 / 2 : ℝ)
  have hδ : 0 < δ := by unfold δ smallContrastThreshold; positivity
  obtain ⟨r, hr, hrU, hsmall, hEll⟩ :=
    exists_ball_coefficientIdentityDistanceLE_normalizedFrozenCoeff hU hν hs
      (hc.sub continuousOn_const) hz hδ
  obtain ⟨b, hmeas, hsmall', hweak⟩ := freeze_local_vector (ν := ν) (a := a)
    (u := u) (g := g) (z := z) (r := r) (δ := δ) hU hu hrU (hs z) hsmall hEll
  have hgB : MemLp (fun x ↦ ν⁻¹ • g x) ⊤ (volume.restrict (euclideanBall z r)) :=
    memLp_restrict_smul hrU hg ν⁻¹
  have hweak' : IsMatrixDivFormWeakSolutionZerothOrderOn b (euclideanBall z r)
      (u.restrict (isOpen_euclideanBall z r) hrU) 0 (fun x ↦ (ν⁻¹ • g x).toVec) := hweak
  obtain ⟨v, hvc, hvae⟩ := smallBall_continuous_vector (δ := δ) (a := b)
    (u := u.restrict (isOpen_euclideanBall z r) hrU) (g := fun x ↦ ν⁻¹ • g x)
    hd z hr hmeas hδ.le le_rfl hsmall' hgB hweak'
  have hsub : euclideanBall z (r / 2) ⊆ euclideanBall z r :=
    euclideanBall_subset_euclideanBall (by positivity) (by linarith)
  change v =ᵐ[volume.restrict (euclideanBall z (r / 2))] u.toFun at hvae
  exact ⟨r / 2, half_pos hr, hsub.trans hrU, v, hvc, hvae⟩

private theorem measurable_volumeAverage_scalarL2 {Ω : Type*} [MeasurableSpace Ω]
    [IsFiniteMeasure (volumeMeasureOn U)] {u : Ω → ScalarL2 U} (hu : StronglyMeasurable u)
    {S : Set (Vec d)} (hS : MeasurableSet S) (hSU : S ⊆ U) :
    Measurable fun ω ↦ volumeAverage S (u ω) := by
  let χ : ScalarL2 U := indicatorConstLp 2 hS (measure_ne_top (volumeMeasureOn U) S) 1
  have he : (fun ω ↦ volumeAverage S (u ω)) = fun ω ↦
      (volume S).toReal⁻¹ * inner ℝ χ (u ω) := by
    funext ω
    rw [show inner ℝ χ (u ω) = ∫ x in S, u ω x ∂volumeMeasureOn U from
      L2.inner_indicatorConstLp_one hS (measure_ne_top _ _) _]
    change _ = (volume S).toReal⁻¹ * ∫ x, u ω x ∂(volume.restrict U).restrict S
    rw [Measure.restrict_restrict hS, Set.inter_eq_left.2 hSU]
    rfl
  rw [he]
  exact ((innerSL ℝ χ).continuous.comp_stronglyMeasurable hu).measurable.const_mul _


/-- Lemma 3.4 (point values). Random weak solutions with finite forcing budget have interior
continuous representatives almost surely, and each point value is a measurable limit of local
averages. -/
theorem exists_measurable_continuousRepresentative [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (hne : U.Nonempty) {ν : ℝ} (hν : 0 < ν)
    (a : Ω → CoeffField d) (u : Ω → H1Function U) (g : Ω → HilbertVectorL2 U)
    (hu : StronglyMeasurable (fun ω ↦ (u ω).toScalarL2))
    (hcoeff : ∀ᵐ ω ∂μ, (∀ y, symmPart (a ω y) = ν • (1 : Mat d)) ∧ ContinuousOn (a ω) U)
    (hfinite : ∀ᵐ ω ∂μ, holderHalfSeminorm (g ω) < ∞)
    (hweak : ∀ᵐ ω ∂μ, IsMatrixDivFormWeakSolutionZerothOrderOn (a ω) U (u ω) 0
      (fun x ↦ (g ω x).toVec)) :
    ∃ v : Ω → Vec d → ℝ, (∀ x ∈ U, Measurable (fun ω ↦ v ω x)) ∧
      ∀ᵐ ω ∂μ, ContinuousOn (v ω) U ∧ v ω =ᵐ[volume.restrict U] (u ω).toFun ∧
        ∀ x ∈ U, Tendsto (fun n : ℕ ↦
          volumeAverage (U ∩ Metric.ball x (1 / ((n : ℝ) + 1))) (u ω).toScalarL2)
          atTop (𝓝 (v ω x)) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let W (x : Vec d) (n : ℕ) := U ∩ Metric.ball x (r n)
  let v (ω : Ω) (x : Vec d) := limsup (fun n ↦ volumeAverage (W x n) (u ω).toScalarL2) atTop
  have : IsFiniteMeasure (volumeMeasureOn U) := isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine ⟨v, fun x _ ↦ Measurable.limsup fun n ↦ measurable_volumeAverage_scalarL2 hu
    (hU.measurableSet.inter Metric.isOpen_ball.measurableSet) Set.inter_subset_left, ?_⟩
  filter_upwards [hcoeff, hfinite, hweak] with ω hco hf hw
  obtain ⟨w, hwc, hwe⟩ := exists_continuousOn_representative_of_local hU (u ω).toFun
    (exists_continuous_local_vector hd hU hν hco.1 hco.2
      (memLp_top_of_holderHalfSeminorm_lt_top hU hb hne hf) hw)
  have hlim (x : Vec d) (hx : x ∈ U) :
      Tendsto (fun n ↦ volumeAverage (W x n) (u ω).toScalarL2) atTop (𝓝 (w x)) := by
    have hl := Algsuperdiff.Section5.Support.tendsto_setAverage_ball_of_continuousOn hU hwc hx
      (r := r) (fun n ↦ by positivity) hr
    refine hl.congr' ?_
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
    filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
    have hball : Metric.ball x (r n) ⊆ U := (Metric.ball_subset_ball hn.le).trans hsub
    change (⨍ y in Metric.ball x (r n), w y ∂volume) =
      volumeAverage (U ∩ Metric.ball x (r n)) (u ω).toScalarL2
    rw [Set.inter_eq_right.2 hball, volumeAverage, setAverage_eq, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact ae_restrict_of_ae_restrict_of_subset hball
      (hwe.trans (u ω).coeFn_toScalarL2.symm)
  have heq : Set.EqOn (v ω) w U := fun x hx ↦ (hlim x hx).limsup_eq
  refine ⟨hwc.congr fun x hx ↦ heq hx, ?_, fun x hx ↦ ?_⟩
  · filter_upwards [ae_restrict_mem hU.measurableSet, hwe] with x hx h'
    exact (heq hx).trans h'
  · rw [heq hx]
    exact hlim x hx

end AZCondensed.Model
