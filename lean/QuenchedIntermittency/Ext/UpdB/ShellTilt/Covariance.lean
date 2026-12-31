module

public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Moments
public import QuenchedIntermittency.Frozen.Defs.integratedCovariance
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.ShellFields
import IntermittentField.Second.Spectrum.Basic
import IntermittentField.Second.Spectrum.Cov
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import QuenchedIntermittency.Ext.UpdB.Covariance.Spec

/-! # The covariance of the shell with the observable of a site

Step D2(d) of `sections/13-bshells.tex` (line 203): by Fubini's theorem, stationarity and the range
of dependence, `∫_{C_z} E[𝐣₀(x) X_z] dx = σ₀² A_z`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ} {M : ABKModel d}

theorem measurableSet_siteCell (z : Fin d → ℤ) : MeasurableSet (siteCell z) := by
  have e : siteCell z = Set.univ.pi fun i ↦
      Set.Ico (site z i - (spacing d : ℝ) / 2) (site z i + (spacing d : ℝ) / 2) := by
    ext x
    simp [siteCell]
  rw [e]
  exact .univ_pi fun _ ↦ measurableSet_Ico

theorem siteCell_subset_closedBall (z : Fin d → ℤ) :
    siteCell z ⊆ Metric.closedBall (site z) ((spacing d : ℝ) / 2) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact norm_sub_site_le_of_mem_siteCell hx

theorem volume_siteCell_lt_top (z : Fin d → ℤ) : volume (siteCell z) < ⊤ :=
  (measure_mono (siteCell_subset_closedBall z)).trans_lt measure_closedBall_lt_top

theorem volumeReal_siteCell_le (z : Fin d → ℤ) :
    volume.real (siteCell z) ≤ (spacing d : ℝ) ^ d := by
  refine (measureReal_mono (siteCell_subset_closedBall z) measure_closedBall_lt_top.ne).trans_eq ?_
  rw [Measure.real, Real.volume_pi_closedBall _ (by positivity),
    ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
  ring

theorem volumeReal_siteCube (z : Fin d → ℤ) : volume.real (siteCube z) = 1 := by
  rw [Measure.real, siteCube, volume_cube, cubeVolume_eq_pow_scale]
  simp [originCube]

/-- The matrix `M` with `M : B = B_{ab}` for antisymmetric `B`. -/
@[expose] noncomputable def skewUnit (a b : Fin d) : Mat d := fun l c ↦
  ((if l = a then 1 else 0) * (if c = b then 1 else 0) -
    (if l = b then 1 else 0) * (if c = a then 1 else 0)) / 2

theorem skewUnit_transpose (a b : Fin d) : (skewUnit a b).transpose = -skewUnit a b :=
  Matrix.ext fun l c ↦ by
    simp only [Matrix.transpose_apply, Matrix.neg_apply, skewUnit]
    ring

theorem matInner_skewUnit (a b : Fin d) {B : Mat d} (hB : B.transpose = -B) :
    matInner (skewUnit a b) B = B a b := by
  have h : B b a = -B a b := congrFun (congrFun hB a) b
  rw [FirstOrder.dec_matInner_eq]
  simp only [skewUnit, sub_div, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite,
    mul_zero]
  rw [h]
  ring

/-- The matrices `(e_a ⊗ e_b - e_b ⊗ e_a) / 2` are admitted in the observables. -/
theorem isTiltMatrix_skewUnit (a b : Fin d) : IsTiltMatrix (skewUnit a b) :=
  ⟨skewUnit_transpose a b, fun B hB ↦ by
    rw [matInner_skewUnit a b hB]
    exact abs_entry_le_matrixOperatorNorm B a b⟩

/-- The covariance of an entry of the shell with `A : 𝐣₀(0)`. -/
private noncomputable def entryCov (M : ABKModel d) (A : Mat d) (a b : Fin d) (u : Vec d) : ℝ :=
  ∑ l, ∑ c, A l c * sospecK (ShellField.zeroShellLaw M.P).toMeasure a b l c u

private theorem integral_entry_mul_matInner (M : ABKModel d) (A : Mat d) (a b : Fin d)
    (x y : Vec d) :
    ∫ j : ShellField d, j x a b * matInner A (j y) ∂(ShellField.zeroShellLaw M.P).toMeasure =
      entryCov M A a b (x - y) := by
  have hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = (ShellField.zeroShellLaw M.P).toMeasure := rfl
  have hi (l c : Fin d) := (sospec_integrable_mul hlaw x y a b l c).const_mul (A l c)
  have e (j : ShellField d) : j x a b * matInner A (j y) =
      ∑ l, ∑ c, A l c * (j x a b * j y l c) := by
    rw [FirstOrder.dec_matInner_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ mul_left_comm _ _ _
  simp only [e, entryCov]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun c _ ↦ hi l c]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ hi l c]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_const_mul, sospec_cov_translate hlaw]

private theorem continuous_entryCov (M : ABKModel d) (A : Mat d) (a b : Fin d) :
    Continuous (entryCov M A a b) :=
  continuous_finsetSum _ fun l _ ↦ continuous_finsetSum _ fun c _ ↦
    continuous_const.mul (sospec_K_continuous rfl a b l c)

private theorem entryCov_eq_zero (hs : PointRangeDependence M) (A : Mat d) (a b : Fin d)
    {u : Vec d} (hu : Real.sqrt d ≤ vecNorm u) : entryCov M A a b u = 0 :=
  Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun c _ ↦ by
    rw [sospec_K_support (M := M) (μ₀ := (ShellField.zeroShellLaw M.P).toMeasure) rfl hu hs,
      mul_zero]

private theorem abs_matInner_le (A B : Mat d) :
    |matInner A B| ≤ (∑ l, ∑ c, |A l c|) * matrixOperatorNorm B := by
  rw [FirstOrder.dec_matInner_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_entry_le_matrixOperatorNorm _ l c) (abs_nonneg _)

private theorem measurable_matInner_pair (A : Mat d) :
    Measurable fun p : ShellField d × Vec d ↦ matInner A (p.1 p.2) := by
  have h : Measurable (Function.uncurry fun (y : Vec d) (j : ShellField d) ↦
      matInner A (j y)) := by
    refine measurable_uncurry_of_continuous_of_measurable (continuous_matInner_shell A) fun y ↦ ?_
    simp only [FirstOrder.dec_matInner_eq]
    exact Finset.measurable_fun_sum _ fun l _ ↦ Finset.measurable_fun_sum _ fun c _ ↦
      (ShellField.measurable_eval_entry y l c).const_mul _
  exact h.comp measurable_swap

private theorem isFiniteMeasure_siteCube (z : Fin d → ℤ) :
    IsFiniteMeasure (volume.restrict (siteCube z)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact volume_cube_lt_top _ _⟩

private theorem integrable_entry_mul_pair (M : ABKModel d) (A : Mat d) (z : Fin d → ℤ)
    (a b : Fin d) (x : Vec d) :
    Integrable (fun p : ShellField d × Vec d ↦ p.1 x a b * matInner A (p.1 p.2))
      ((ShellField.zeroShellLaw M.P).toMeasure.prod (volume.restrict (siteCube z))) := by
  have := isFiniteMeasure_siteCube z
  obtain ⟨G, hG, hb⟩ := sospec_dominator M (max ‖x‖ (‖site z‖ + 1))
  have hGG : Integrable (fun j ↦ G j * G j) (ShellField.zeroShellLaw M.P).toMeasure :=
    hG.integrable_mul hG
  have hm : Measurable fun p : ShellField d × Vec d ↦ p.1 x a b * matInner A (p.1 p.2) :=
    ((ShellField.measurable_eval_entry x a b).comp measurable_fst).mul (measurable_matInner_pair A)
  refine ((hGG.const_mul (∑ l, ∑ c, |A l c|)).comp_fst _).mono' hm.aestronglyMeasurable ?_
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := (ShellField.zeroShellLaw M.P).toMeasure)
    (ν := volume.restrict (siteCube z))).ae hb
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := (ShellField.zeroShellLaw M.P).toMeasure)
    (ν := volume.restrict (siteCube z))).ae (ae_restrict_mem (measurableSet_siteCube z))
  filter_upwards [h₁, h₂] with p hp hy
  have hy' : ‖p.2‖ ≤ max ‖x‖ (‖site z‖ + 1) := by
    refine le_max_of_le_right ?_
    have := norm_le_norm_add_norm_sub' p.2 (site z)
    linarith [mem_siteCube.1 hy]
  have hx := (abs_entry_le_matrixOperatorNorm _ a b).trans (hp x (le_max_left _ _)).1
  have hA := (abs_matInner_le A (p.1 p.2)).trans (mul_le_mul_of_nonneg_left (hp p.2 hy').1
    (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun c _ ↦ abs_nonneg (A l c)))
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul hx hA (abs_nonneg _) ((abs_nonneg _).trans hx)).trans_eq
    (mul_left_comm _ _ _)

/-- Fubini's theorem for the shell and the points of a unit cube. -/
private theorem integral_entry_mul_siteObs (M : ABKModel d) (A : Mat d) (z : Fin d → ℤ)
    (a b : Fin d) (x : Vec d) :
    ∫ j : ShellField d, j x a b * siteObs A z j ∂(ShellField.zeroShellLaw M.P).toMeasure =
      ∫ y in siteCube z, entryCov M A a b (x - y) := by
  have := isFiniteMeasure_siteCube z
  have e (j : ShellField d) : j x a b * siteObs A z j =
      ∫ y in siteCube z, j x a b * matInner A (j y) := (integral_const_mul _ _).symm
  simp only [e]
  rw [integral_integral_swap (integrable_entry_mul_pair M A z a b x)]
  exact integral_congr_ae (.of_forall fun y ↦ integral_entry_mul_matInner M A a b x y)

/-- The integral over the cell of the covariance with the observable is the full integral. -/
private theorem setIntegral_siteCell_entryCov (hs : PointRangeDependence M) (A : Mat d)
    (z : Fin d → ℤ) (a b : Fin d) :
    ∫ x in siteCell z, ∫ y in siteCube z, entryCov M A a b (x - y) = ∫ u, entryCov M A a b u := by
  have hc := continuous_entryCov M A a b
  have hcs : HasCompactSupport (entryCov M A a b) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (Real.sqrt d)) fun u hu ↦
      entryCov_eq_zero hs A a b (by
        rw [mem_closedBall_zero_iff, not_le] at hu
        exact hu.le.trans (sospec_norm_le_vecNorm u))
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc
  have f₁ := isFiniteMeasure_siteCube z
  have f₂ : IsFiniteMeasure (volume.restrict (siteCell z)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_siteCell_lt_top _⟩
  rw [integral_integral_swap (f := fun x y ↦ entryCov M A a b (x - y))
    (.of_bound (hc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable B
      (.of_forall fun p ↦ hB _))]
  have h : ∀ y ∈ siteCube z, ∫ x in siteCell z, entryCov M A a b (x - y) =
      ∫ u, entryCov M A a b u := fun y hy ↦ by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub_right_eq_self]
    exact fun x hx ↦ entryCov_eq_zero hs A a b
      (le_vecNorm_sub_of_notMem (fun h ↦ hx (siteBlock_subset_siteCell z h)) hy)
  rw [setIntegral_congr_fun (measurableSet_siteCube z) h, setIntegral_const, volumeReal_siteCube,
    one_smul]

/-- `∫_{C_z} E[𝐣₀(x) X_z] dx = σ₀² A_z`, entry by entry. -/
theorem setIntegral_covariance_siteObs (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ) (hγ₁ : γ ≤ 1 / 4)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) {A : Mat d}
    (hA : A.transpose = -A) (z : Fin d → ℤ) (a b : Fin d) :
    ∫ x in siteCell z, ∫ j : ShellField d, j x a b * siteObs A z j
        ∂(ShellField.zeroShellLaw M.P).toMeasure =
      integratedCovariance (ShellField.zeroShellLaw M.P)
        (⟨hcstar, M, ⟨rfl, hM.2⟩, hRot, rfl⟩ : IsModelZeroShellLaw cstar _) * A a b := by
  obtain ⟨_, -, hspec⟩ := integratedCovariance_spec d hd
  have h := ((hspec cstar hcstar γ hγ hγ₁ M hM hRot).2.2.2.2.2.1 (skewUnit a b) A
    (skewUnit_transpose a b) hA).2.2
  rw [← matInner_skewUnit a b hA]
  refine Eq.trans ?_ h
  simp only [integral_entry_mul_siteObs]
  rw [setIntegral_siteCell_entryCov hM.2.2]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have hu := integral_entry_mul_matInner M A a b u 0
  rw [sub_zero] at hu
  exact hu.symm.trans (integral_congr_ae (.of_forall fun j ↦
    congrArg (· * matInner A (j 0)) (matInner_skewUnit a b (shell_transpose j u)).symm))

end QuenchedIntermittency.ShellTilt
