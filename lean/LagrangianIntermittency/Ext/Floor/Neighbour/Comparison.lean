module

public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
import LagrangianIntermittency.Ext.Floor.Neighbour.IndicatorComparison
import LagrangianIntermittency.Ext.Floor.Neighbour.DirichletTransport
import LagrangianIntermittency.Ext.Floor.Neighbour.Minimum
import SpontaneousStochasticity.Gridholder.ABK

/-! # Comparison on neighbouring cubes

Lemma 9.2 (`sections/06-floor.tex:128–142`), on the almost-everywhere Sobolev carriers. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support
open AnomalousScaling SpontaneousStochasticity
open DivergenceFormProcess.Form
open scoped ENNReal

namespace LagrangianIntermittency

/-- Good-cube comparison with a calibration valid for any positive input
`Cgood`, so the same calibration can be used in the bad-scale estimate. -/
theorem floor_neighbourComparison (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (Cgood : ℝ) (hCgood : 0 < Cgood) :
    ∃ γLocal a₀ δ₀ cnb : ℝ, ∃ ha₀ : 0 < a₀,
    0 < γLocal ∧ γLocal ≤ 1 / 32 ∧
    ∃ hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4),
    0 < cnb ∧ cnb < 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    (∀ i m : ℤ, i ≤ m → ∀ (z : Vec d) (ω : Cutoff.CutoffSample d),
      IsFloorGood M Cgood a₀ δ₀ hCgood ha₀ hδ₀ i z ω →
    ∀ u : H1Function (cube z i), IsDivFormWeakSolutionOn (coeffField M.nu m ω.1) (cube z i) u 0 →
      (∀ᵐ x ∂volume.restrict (cube z i), 0 ≤ u x) →
    ∀ t : ℝ, 0 < t → ∀ E : Set (Vec d), MeasurableSet E →
      E ⊆ {x | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} →
      volume {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 18} ≤ 2 * volume E →
      (∀ᵐ x ∂volume.restrict E, t ≤ u x) →
      ∀ᵐ x ∂volume.restrict {x : Vec d | ∀ a, |x a - z a| ≤ (3 : ℝ) ^ i / 3}, cnb * t ≤ u x) := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γLocal, a₀, C₁, hγLocal, hγ32, ha₀, hC₁, hIndicator⟩ :=
    floor_indicator_poisson_of_charge_majorant d hd cstar hcstar.1 Cgood hCgood
  obtain ⟨β, hβ, hPoisson⟩ := Floor.Neighbour.indicator_poisson_bounds d hd
  let δ₀ := min (1 / 4 : ℝ) (min (β / (2 * C₁)) C₁⁻¹)
  have hδ₀ : δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) :=
    ⟨lt_min (by norm_num) (lt_min (by positivity) (inv_pos.mpr hC₁)), min_le_left _ _⟩
  let cnb := min (4 / 9 * β) (1 / 2 : ℝ)
  refine ⟨γLocal, a₀, δ₀, cnb, ha₀, hγLocal, hγ32, hδ₀,
    lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have herr₁ : C₁ * δ₀ ≤ β / 2 := by
    have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_left (β / (2 * C₁)) C₁⁻¹) : δ₀ ≤ β / (2 * C₁)) hC₁.le
    rwa [show C₁ * (β / (2 * C₁)) = β / 2 by field_simp] at h
  have herr₂ : C₁ * δ₀ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_right (β / (2 * C₁)) C₁⁻¹) : δ₀ ≤ C₁⁻¹) hC₁.le
    rwa [mul_inv_cancel₀ hC₁.ne'] at h
  intro γ hγ hγle M hM _ i m him z ω hg
  have hc : cube z i = cubeSetAt z i := rfl
  rw [hc]
  intro u hu hu₀ t ht E hE hsub hvol htE
  let U := cubeSetAt z i
  let r : ℝ := (3 : ℝ) ^ i
  have hr : 0 < r := zpow_pos (by norm_num) _
  let σ : ℝ := Annealed.sigmaBar M i
  have hσ : 0 < σ := Algsuperdiff.Section3.Provider.Orlicz.sigmaBar_pos M i
  let K := σ * (r ^ 2)⁻¹
  let f := E.indicator (fun _ => K)
  obtain ⟨w, v, hw, hv, hwv⟩ := hIndicator γ hγ hγle M hM δ₀ hδ₀ i z ω hg.1
    (fun j => floorCharge M i j.1 j.2 z ω.1) (fun _ => le_rfl) hg.2 m him E hE
  have hclosed (a : ℝ) (ha : 0 ≤ a) :
      {x : Vec d | ∀ k, |x k - z k| ≤ a} = Metric.closedBall z a := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_pi_le_iff ha, Real.dist_eq]
  rw [hclosed _ (by positivity)] at hsub hvol
  rw [hclosed _ (by positivity)]
  have heU : U = openCube z r := Gridholder.gridholder_cubeSetAt_eq_openCube z i
  have hP (A : Set (Vec d)) (h : A = openCube z r)
      (p : H10Function A) (hp : IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d))
        A f p.toH1Function) :
      (∀ᵐ x ∂volume.restrict A, p.toH1Function x ≤ 1 / 8) ∧
        ∀ᵐ x ∂volume.restrict (Metric.closedBall z (r / 3)), β ≤ p.toH1Function x := by
    subst A
    exact hPoisson z hr hσ E hE hsub hvol p hp
  obtain ⟨hvUpper, hvLower⟩ := hP U heU v hv
  have hWsub : Metric.closedBall z (r / 3) ⊆ U := by
    change Metric.closedBall z (r / 3) ⊆ cubeSetAt z i
    rw [cubeSetAt_eq_ball]
    exact Metric.closedBall_subset_ball (by change r / 3 < 1 / 2 * r; linarith only [hr])
  have hEsub : E ⊆ U :=
    hsub.trans ((Metric.closedBall_subset_closedBall (by linarith only [hr])).trans hWsub)
  have hae : ∀ᵐ x ∂volume.restrict U, |w.toH1Function x - v.toH1Function x| ≤ C₁ * δ₀ := by
    have hm := w.toH1Function.memL2.aestronglyMeasurable.sub v.toH1Function.memL2.aestronglyMeasurable
    have he := (ae_le_eLpNormEssSup (f := fun x => w.toH1Function x - v.toH1Function x)
      (μ := volume.restrict U)).mono fun x hx => hx.trans
        ((eLpNorm_exponent_top hm).symm.trans_le hwv)
    filter_upwards [he] with x hx
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC₁.le hδ₀.1.le))
  have hwUpper : ∀ᵐ x ∂volume.restrict U, w.toH1Function x ≤ 9 / 8 := by
    filter_upwards [hae, hvUpper] with x hx hx'
    linarith only [(abs_le.mp hx).2, hx', herr₂]
  have hwLower : ∀ᵐ x ∂volume.restrict (Metric.closedBall z (r / 3)), β / 2 ≤ w.toH1Function x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWsub hae, hvLower] with x hx hx'
    linarith only [(abs_le.mp hx).1, hx', herr₁]
  let s := (8 / 9 : ℝ) * t
  have hs : 0 < s := by dsimp [s]; positivity
  let w' : H10Function U := s • w
  have hw'val (x : Vec d) : w'.toH1Function x = s * w.toH1Function x := rfl
  have hw'grad (x : Vec d) : w'.toH1Function.grad x = s • w.toH1Function.grad x := rfl
  let a : CoeffField d := (coeffField M.nu m ω.1).toFun
  let g := E.indicator (fun _ => s * K)
  have hgval (x : Vec d) : g x = s * f x := by
    by_cases h : x ∈ E
    · simp only [g, f, Set.indicator_of_mem h]
    · simp only [g, f, Set.indicator_of_notMem h, mul_zero]
  have hscaled : IsScalarForcedWeakSolution a U g w'.toH1Function := by
    have hfun : g = fun x => s * f x := funext hgval
    rw [hfun]
    refine ⟨hw.1.const_mul s, fun φ => ?_⟩
    simp only [hw'grad, matVecMul_smul, vecDot_smul_left, mul_assoc, integral_const_mul]
    exact congrArg (fun q : ℝ => s * q) (hw.2 φ)
  have hu' : IsScalarForcedWeakSolution a U (fun _ => 0) u := by
    refine ⟨MemLp.zero, fun φ => ?_⟩
    simpa only [a, U, Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero, zero_mul] using
      (isDivFormWeakSolutionOn_def.mp hu) φ
  have hU := isOpenBoundedConvexDomain_cubeSetAt z i
  obtain ⟨j, hj⟩ := exists_cubeSetAt_subset_openCubeSet z i
  have hEll := (Cutoff.isEllipticFieldOn_coefficientCutoff_cube M m ω (originCube d j)).mono
    hU.isOpen.measurableSet hj
  rw [← liabk5_coeffField_eq] at hEll
  have hdiff : IsScalarForcedWeakSolution a U g (w'.toH1Function - u) := by
    simpa only [a, U, sub_zero] using hscaled.sub hEll hu'
  have ha : a = fun x => M.nu • (1 : Mat d) + Cutoff.cutoff m ω x := by
    funext x
    rw [show a x = coeffField M.nu m ω.1 x from rfl, liabk5_coeffField_eq,
      Cutoff.coefficientCutoff_apply]
  rw [ha] at hdiff
  have hleE : ∀ᵐ x ∂volume.restrict E, w'.toH1Function x ≤ u x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hEsub hwUpper, htE] with x hx hx'
    rw [hw'val]
    calc
      s * w.toH1Function x ≤ s * (9 / 8) := mul_le_mul_of_nonneg_left hx hs.le
      _ = t := by dsimp [s]; ring
      _ ≤ u x := hx'
  have hcomp := Floor.Neighbour.indicator_le hU (cubeSetAt_nonempty z i) M.nu_pos
    (Filter.Eventually.of_forall (Cutoff.cutoff_skew m ω)) u w' hu₀ hE hleE (s * K) hdiff
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hWsub hcomp, hwLower] with x hx hx'
  rw [hw'val] at hx
  calc
    cnb * t ≤ (4 / 9 * β) * t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le
    _ = s * (β / 2) := by dsimp [s]; ring
    _ ≤ s * w.toH1Function x := mul_le_mul_of_nonneg_left hx' hs.le
    _ ≤ u x := hx

end LagrangianIntermittency
