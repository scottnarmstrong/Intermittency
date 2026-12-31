module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Omit.SpatialMoment
public import SpontaneousStochasticity.Omit.BoxAverage
import SpontaneousStochasticity.Omit.VectorPoincare
import SpontaneousStochasticity.Tiling.CubeCoordinates
import SpontaneousStochasticity.Gridholder.ABK
import Algsuperdiff.Section5.Support.CubeCarrier
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorGeometry
import Algsuperdiff.Section3.Provider.Stream.ShellSecondMoment

/-! # The comparison-gradient fluctuation about its box mean -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02
open MeasureTheory Grad Interfaces.Compare Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_matrix_entry_bound {d : ℕ} (A : Mat d) (i j : Fin d) :
    ‖A i j‖ ≤ ‖matrixFrobeniusNorm A‖ := by
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (matrixFrobeniusNorm_nonneg _), matrixFrobeniusNorm,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Algsuperdiff.Section3.Provider.Stream.sq_entry_le_matrixFrobeniusNormSq A i j)

private theorem omission_origin_cube_exhaustion (d : ℕ) (n : ℤ) :
    ∃ M : ℕ+, openCube (0 : Vec d) ((3 : ℝ) ^ n) ⊆ triadicCube d M := by
  let M : ℕ+ := ⟨n.toNat + 1, Nat.succ_pos _⟩
  refine ⟨M, ?_⟩
  have hQ : openCubeSet (originCube d n) = openCube (0 : Vec d) ((3 : ℝ) ^ n) :=
    (Algsuperdiff.Section5.Support.cubeSetAt_zero_eq_openCubeSet n).symm.trans (Gridholder.gridholder_cubeSetAt_eq_openCube 0 n)
  rw [← Tiling.tiling_cubeDomain_origin_eq_triadicCube d M, cubeDomain_coe, ← hQ]
  exact Algsuperdiff.Section4.Provider.ExcessDecay.openCubeSet_originCube_subset_of_le (by
    change n ≤ ((n.toNat + 1 : ℕ) : ℤ)
    omega)

/-- A weak comparison Jacobian controls the normalized spatial fluctuation
over the actual expansion cube in every stated moment order. -/
theorem exists_omission_comparison_oscillation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)},
      ∀ (hP : ShellLaw d γ cstar P) (n : ℤ) (F : ShellGradientL2 P)
        {J : ShellSequence d → Mat d} (_hJ : AEStronglyMeasurable J P.toMeasure)
        (_hweak : isComparisonJacobian P F J) {p : ℝ} (_hp : 2 ≤ p)
        (_hJp : MemLp (fun ω => matrixFrobeniusNorm (J ω)) (ENNReal.ofReal p) P.toMeasure),
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
      ∃ V : ShellSequence d → ℝ,
        MemLp V (ENNReal.ofReal p) P.toMeasure ∧
        eLpNorm V (ENNReal.ofReal p) P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ n) * eLpNorm (fun ω => matrixFrobeniusNorm (J ω))
            (ENNReal.ofReal p) P.toMeasure ∧
        ∀ᵐ ω ∂P.toMeasure, normalizedL2On U (fun x =>
          ‖shellRealization F ω x - omissionBoxAverage hP n F ω‖) ≤ V ω := by
  obtain ⟨C, hC, HC⟩ := exists_omission_vector_poincare d
  refine ⟨C, hC, ?_⟩
  intro γ cstar P hP n F J hJ hweak p hp hJp U
  let J' := hJ.mk J
  have hJ'm : Measurable J' := hJ.stronglyMeasurable_mk.measurable
  let D := fun ω => matrixFrobeniusNorm (J' ω)
  have hDm : Measurable D := by
    unfold D matrixFrobeniusNorm matrixFrobeniusNormSq
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hJ'm)).pow_const 2)
  have hd : (fun ω => matrixFrobeniusNorm (J ω)) =ᵐ[P.toMeasure] D :=
    hJ.ae_eq_mk.fun_comp matrixFrobeniusNorm
  have hDp := hJp.ae_eq hd
  obtain ⟨hO, hOnorm⟩ := omission_spatial_l2_moment hP hDm hp hDp 0
    (zpow_pos (by norm_num : (0 : ℝ) < 3) n)
  let a := C * (3 : ℝ) ^ n
  let O := fun ω => normalizedL2On U (fun x => ‖shellRealization D ω x‖)
  have ha : 0 ≤ a := mul_nonneg hC.le (zpow_nonneg (by norm_num) _)
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr
    ((Classical.volume_openCube_side 0 (zpow_pos (by norm_num : (0 : ℝ) < 3) n)).trans_ne ENNReal.ofReal_ne_top)
  have hU : IsOpen U := by
    change IsOpen (openCube (0 : Vec d) ((3 : ℝ) ^ n))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.isOpen_ball
  have hD₂ : MemLp D 2 P.toMeasure := hDp.mono_exponent
    (by simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp)
  refine ⟨a • O, hO.const_smul a, ?_, ?_⟩
  · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal ha, eLpNorm_congr_ae hd]
    exact mul_le_mul_right hOnorm _
  obtain ⟨M, hM⟩ := omission_origin_cube_exhaustion d n
  filter_upwards [hweak, ae_ae_shellRealization_congr hP hJ.ae_eq_mk,
    ae_memLp_two_shellRealization hP hDm hD₂ (volume.restrict U),
    ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable F).measurable (Lp.memLp F) (volume.restrict U),
    omissionBoxAverage_toVec_ae hP n F] with ω hw he hDo hF hmean
  have he' := he.filter_mono (ae_mono (Measure.restrict_le_self (s := U)))
  have hdom (i j : Fin d) : ∀ᵐ x ∂volume.restrict U,
      ‖shellRealization J ω x i j‖ ≤ ‖shellRealization D ω x‖ := by
    filter_upwards [he'] with x hx
    rw [hx]
    exact omission_matrix_entry_bound _ _ _
  have hJωm : AEStronglyMeasurable (shellRealization J ω) (volume.restrict U) :=
    ((measurable_shellRealization hJ'm).comp measurable_prodMk_left).aestronglyMeasurable.congr he'.symm
  let f (i : Fin d) : H1Function U :=
    ⟨fun x => (shellRealization F ω x).toVec i, fun x => shellRealization J ω x i,
      hF.eval_piLp i, fun j => hDo.mono
        ((continuous_apply j).comp_aestronglyMeasurable ((continuous_apply i).comp_aestronglyMeasurable hJωm))
        (hdom i j), (hw M i).restrict hU hM⟩
  have hpoincare := HC 0 ((3 : ℝ) ^ n) (zpow_pos (by norm_num) _) f
    (fun x => ‖shellRealization D ω x‖) hDo.norm (fun i j => by simpa only [norm_norm] using hdom i j)
  have hEq (x : Vec d) : HilbertVec.ofVec (fun i => (f i).toFun x - volumeAverage U (f i).toFun) =
      shellRealization F ω x - omissionBoxAverage hP n F ω := by
    apply (HilbertVec.continuousLinearEquivVec d).injective
    ext i
    change (shellRealization F ω x).toVec i - volumeAverage U (f i).toFun =
      (shellRealization F ω x).toVec i - (omissionBoxAverage hP n F ω).toVec i
    rw [hmean]
    rfl
  change _ ≤ a * O ω
  change normalizedL2On U (fun x => ‖HilbertVec.ofVec
    (fun i => (f i).toFun x - volumeAverage U (f i).toFun)‖) ≤ a * O ω at hpoincare
  simpa only [hEq] using hpoincare

end SpontaneousStochasticity.Omit
