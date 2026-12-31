module

public import SpontaneousStochasticity.Brown.CubeData
public import SpontaneousStochasticity.Brown.Path
import SpontaneousStochasticity.Brown.CubeStopped
import SpontaneousStochasticity.Brown.ExitLimit
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# Killed Brownian occupation and the scalar Dirichlet resolvent

The undiscounted Poisson equation with unit load gives a finite mean exit
time. For an arbitrary bounded continuous load, the same stopped generator
identity converges to the full occupation formula at every interior start.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MarkovProcess Viscous
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {d : ℕ} [NeZero d]

/-- Every interior start has finite Brownian mean exit time from the cube. -/
theorem brownian_cube_exitTime_lintegral_lt_top (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) (x : openCube z r) :
    (∫⁻ p, ContinuousPath.exitTime (openCube z r) p ∂(brownianPathLaw sigma x.1).toMeasure) <
      ∞ := by
  let Q := openCube z r
  let mu := (brownianPathLaw sigma x.1).toMeasure
  have hQ := (Resolvent.killed_openCube_domain z r).isOpen
  obtain ⟨u, w, hwc, hwcpt, _, _, hw, hu⟩ :=
    brownianDirichletRep_exists_zeroExtension hd z hr sigma (lam := 0) le_rfl (1 : Q →ᵇ ℝ)
  obtain ⟨C, hC⟩ := hwc.bounded_above_of_compact_support hwcpt
  let M := max C 1
  have hM : 0 ≤ M := zero_le_one.trans (le_max_right _ _)
  have hwM y : ‖w y‖ ≤ M := (hC y).trans (le_max_left _ _)
  have hunit := hu.congr_datum (g' := fun y => 1 - 0 * u.toH1Function.toFun y)
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec d))) hQ.measurableSet] with y hy
      change 1 - 0 * u.toH1Function.toFun y =
        extendCubeDatum Q (1 : Q →ᵇ ℝ) y - 0 * u.toH1Function.toFun y
      rw [show extendCubeDatum Q (1 : Q →ᵇ ℝ) y = 1 from domainExtension_of_mem hy])
  refine (brownian_exitTime_lintegral_le_of_truncated mu hQ (C := 2 * M) ?_).trans_lt
    ENNReal.ofReal_lt_top
  intro n
  let S := ContinuousPath.exitTimeTrunc Q (n : NNReal)
  have hStop := ContinuousPath.isStoppingTime_exitTimeTrunc Q hQ (n : NNReal)
  have hSm := ContinuousPath.measurable_of_isStoppingTime S hStop
  have hSe := ContinuousPath.measurable_eval_stoppingTime_borel S hStop
  have hWI : Integrable (fun p => w (p (S p))) mu :=
    Integrable.of_bound (hwc.measurable.comp hSe).aestronglyMeasurable M
      (Eventually.of_forall fun _ => hwM _)
  have hSI : Integrable (fun p => (S p : ℝ)) mu := by
    refine Integrable.of_bound (measurable_coe_nnreal_real.comp hSm).aestronglyMeasurable n
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast ContinuousPath.exitTimeTrunc_le Q (n : NNReal) p
  have hId : w x.1 = (∫ p, w (p (S p)) ∂mu) + ∫ p, (S p : ℝ) ∂mu := by
    rw [← integral_add hWI hSI]
    have h := brownian_weak_stopped_cube z hr sigma (lam := 0) le_rfl hwc measurable_const
      continuousOn_const hM hwM (fun _ => by
        rw [norm_one]
        exact le_max_right C (1 : ℝ))
      u.toH1Function hunit hw (n : NNReal) x
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one] using h
  have hLower : -M ≤ ∫ p, w (p (S p)) ∂mu := by
    calc
      -M = ∫ _ : ContinuousPath (Vec d), -M ∂mu := by
        rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) hWI
        (fun p => (abs_le.mp (hwM (p (S p)))).1)
  have hUpper := (abs_le.mp (hwM x.1)).2
  linarith

omit [NeZero d] in
private theorem brownian_occupationIntegral_eq_interval {U : Set (Vec d)} (lam : ℝ)
    (f : Vec d → ℝ) (p : ContinuousPath (Vec d)) (h : ContinuousPath.exitTime U p ≠ ∞) :
    occupationIntegral U lam f p =
      ∫ s in (0 : ℝ)..(ContinuousPath.exitTime U p).toReal,
        Real.exp (-lam * s) * f (p (Real.toNNReal s)) := by
  let τ := ContinuousPath.exitTime U p
  have he : {s : ℝ | 0 ≤ s ∧ ENNReal.ofReal s < τ} = Ico 0 τ.toReal := by
    ext s
    constructor
    · rintro ⟨hs, hlt⟩
      exact ⟨hs, by
        have hreal := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top h).2 hlt
        simpa only [ENNReal.toReal_ofReal hs] using hreal⟩
    · rintro ⟨hs, hlt⟩
      exact ⟨hs, (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top h).1
        (by simpa only [ENNReal.toReal_ofReal hs] using hlt)⟩
  rw [occupationIntegral, he, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le ENNReal.toReal_nonneg]

/-- The Brownian occupation represents the continuous zero-Dirichlet solution
at every start in the open cube. -/
theorem brownianDirichlet_eq_brownian_occupation (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam) (f : openCube z r →ᵇ ℝ)
    (x : openCube z r) :
    brownianDirichletRep hd z hr sigma hlam (brownianCubeLoad z r f)
      (brownianCubeLoad_memLp_top z r f) ⟨x.1, subset_closure x.2⟩ =
      ∫ p, cubeOccupation (openCube z r) lam f p ∂(brownianPathLaw sigma x.1).toMeasure := by
  let Q := openCube z r
  let F := extendCubeDatum Q f
  let mu := (brownianPathLaw sigma x.1).toMeasure
  have hQ := (Resolvent.killed_openCube_domain z r).isOpen
  have hExit := brownian_cube_exitTime_lintegral_lt_top hd z hr sigma x
  obtain ⟨u, w, hwc, hwcpt, hwzero, hwval, hw, hu⟩ :=
    brownianDirichletRep_exists_zeroExtension hd z hr sigma hlam f
  obtain ⟨C, hC⟩ := hwc.bounded_above_of_compact_support hwcpt
  let M := max C ‖f‖
  have hM : 0 ≤ M := (norm_nonneg f).trans (le_max_right _ _)
  have hwM y : ‖w y‖ ≤ M := (hC y).trans (le_max_left _ _)
  have hfM y : ‖F y‖ ≤ M := (abs_extendCubeDatum_le_norm z r f y).trans (le_max_right _ _)
  have hfm : Measurable F := measurable_extendCubeDatum z r f
  have hT := brownian_exitTimeTrunc_integral_tendsto sigma hQ x hExit.ne hwc.measurable hfm
    hwzero hM hwM hfM hlam
  rw [← hwval x.1 x.2]
  refine (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hT).trans ?_
  · exact Eventually.of_forall fun n => brownian_weak_stopped_cube z hr sigma hlam hwc hfm
      (brownianCubeData_continuousOn z r f) hM hwM hfM u.toH1Function hu hw (n : NNReal) x
  · apply integral_congr_ae
    filter_upwards [ae_lt_top (ContinuousPath.measurable_exitTime Q hQ) hExit.ne] with p hp
    exact (brownian_occupationIntegral_eq_interval lam F p hp.ne).symm

/-- The constant-coefficient resolvent of Section 9 is the killed occupation
of the Brownian path law at the deterministic effective diffusivity. -/
theorem homogenizedDirichlet_eq_brownian_occupation (hd : 2 ≤ d) {gamma cstar : ℝ}
    (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (nu : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : openCube (0 : Vec d) ((3 : ℝ) ^ m) →ᵇ ℝ)
    (x : openCube (0 : Vec d) ((3 : ℝ) ^ m)) :
    brownianDirichletRep hd 0 (zpow_pos (by norm_num : 0 < (3 : ℝ)) m)
      (effectiveDiffusivity P hP m nu) hlam (brownianCubeLoad 0 ((3 : ℝ) ^ m) f)
      (brownianCubeLoad_memLp_top 0 ((3 : ℝ) ^ m) f) ⟨x.1, subset_closure x.2⟩ =
      ∫ p, cubeOccupation (openCube (0 : Vec d) ((3 : ℝ) ^ m)) lam f p
        ∂(homogenizedBrownianPathLaw P hP m nu x.1).toMeasure :=
  brownianDirichlet_eq_brownian_occupation hd 0 _ _ hlam f x

end SpontaneousStochasticity.Brown
