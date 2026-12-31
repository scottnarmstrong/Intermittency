module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Fresh.AppShell.PointwiseScaling
import AZCondensed.Fresh.AppShell.PointLaw
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.Scaling

/-! Rescaling spatial averages of the finite shell tensor. -/

public section

open MeasureTheory Homogenization Book.Ch02 Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem covariance_shell_average_measurable (m : ℤ)
    {U : Set (Vec d)} (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube (0 : Vec d) m) :
    Measurable (fun j : ShellField d ↦ volumeAverageMat U (oneShellTensor 0 m j)) := by
  let V := toMeasurable volume U ∩ cube (0 : Vec d) m
  have hV : MeasurableSet V := (measurableSet_toMeasurable _ _).inter (Model.cube_isDomain 0 m).1.measurableSet
  have hVU : V =ᵐ[volume] U := by
    filter_upwards [hU.toMeasurable_ae_eq] with x hx
    exact propext ⟨fun h ↦ hx.mp h.1, fun h ↦ ⟨hx.mpr h, hUQ h⟩⟩
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro l
  have hm : Measurable (fun j : ShellField d ↦
      (volume V).toReal⁻¹ * ∫ y in V, oneShellTensor 0 m j y i l) := measurable_const.mul
    (continuous_one_shell_column_integral 0 m hV (inter_subset_right (s := toMeasurable volume U))
      i l).measurable
  simpa only [volumeAverageMat, volumeAverage, measure_congr hVU,
    Measure.restrict_congr_set hVU] using hm

/-- Lemma 4.3 (scale averages). After rescaling, the normalized shell average has the law of the
unit-shell average. The Euclidean diameter rescales by the same spatial factor. -/
theorem one_shell_average_rescale (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (m k : ℤ) {U : Set (Vec d)}
    (hU : NullMeasurableSet U volume) (hUQ : U ⊆ cube (0 : Vec d) m) :
    let V := (3 : ℝ) ^ (-k) • U
    Measure.map (fun ω : ℤ → ShellField d ↦
        (3 : ℝ) ^ (-γ * (k : ℝ)) • volumeAverageMat U (oneShellTensor 0 m (ω k))) M.P.toMeasure =
      Measure.map (fun ω : ℤ → ShellField d ↦
        volumeAverageMat V (oneShellTensor 0 (m - k) (ω 0))) M.P.toMeasure ∧
    Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' V) =
      (3 : ℝ) ^ (-k) * Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) := by
  intro V
  let r := (3 : ℝ) ^ k
  let s := (3 : ℝ) ^ (-k)
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s = r⁻¹ := zpow_neg _ _
  have hVU : r • V = U := by
    change r • (s • U) = U
    rw [smul_smul, hsr, mul_inv_cancel₀ hr.ne', one_smul]
  have hVQ : V ⊆ cube (0 : Vec d) (m - k) := by
    rw [← zpow_smul_cube_zero m k]
    exact smul_set_mono hUQ
  have hV : NullMeasurableSet V volume := by
    rw [show V = (fun x : Vec d ↦ r • x) ⁻¹' U from by
      ext x
      rw [mem_preimage, ← hVU, Set.smul_mem_smul_set_iff₀ hr.ne']]
    have hmp : Measure.QuasiMeasurePreserving (fun x : Vec d ↦ r • x) volume volume :=
      (Measure.quasiMeasurePreserving_smul (volume : Measure (Vec d)) hr.ne')
    exact hU.preimage hmp
  have hmeas : Measurable (fun j : ShellField d ↦ volumeAverageMat V (oneShellTensor 0 (m - k) j)) :=
    covariance_shell_average_measurable (m - k) hV hVQ
  refine ⟨?_, ?_⟩
  · have h (j : ShellField d) :
        c • volumeAverageMat U (oneShellTensor 0 m j) =
          volumeAverageMat V (oneShellTensor 0 (m - k) (ShellField.rescale c r j)) := by
      ext i l
      let f (y : Vec d) := oneShellTensor 0 m j y i l
      let g (y : Vec d) := oneShellTensor 0 (m - k) (ShellField.rescale c r j) y i l
      let z' := s • (0 : Vec d)
      have hres' : (fun y ↦ c * f (r • y)) =ᵐ[volume.restrict (cube z' (m - k))]
          (fun y ↦ oneShellTensor z' (m - k) (ShellField.rescale c r j) y i l) := by
        filter_upwards [one_shell_gradient_rescale_ae (0 : Vec d) m k c j (Pi.single l 1)]
          with y hy
        simpa only [f, z', r, s, one_shell_tensor_entry, Pi.smul_apply, smul_eq_mul] using congrFun hy i
      have hz : z' = 0 := smul_zero s
      rw [hz] at hres'
      have hfg : (fun y ↦ c * f (r • y)) =ᵐ[volume.restrict V] g :=
        ae_restrict_of_ae_restrict_of_subset hVQ hres'
      have hav := (average_comp_dilation_and_diam volume hr V (fun y ↦ c * f y)).1
      rw [hVU, average_congr hfg] at hav
      simp only [average_eq, measureReal_def, Measure.restrict_apply_univ,
        smul_eq_mul, integral_const_mul] at hav
      change c * ((volume U).toReal⁻¹ * ∫ y in U, f y) =
        (volume V).toReal⁻¹ * ∫ y in V, g y
      rw [hav]
      ring
    have he : (fun ω : ℤ → ShellField d ↦
        c • volumeAverageMat U (oneShellTensor 0 m (ω k))) =
        fun ω ↦ volumeAverageMat V (oneShellTensor 0 (m - k) (ShellField.rescale c r (ω k))) :=
      funext fun ω ↦ h (ω k)
    change Measure.map (fun ω : ℤ → ShellField d ↦
      c • volumeAverageMat U (oneShellTensor 0 m (ω k))) _ = _
    rw [he]
    exact map_normalized_shell_readout_eq M γ cstar hM k hmeas
  · have h : (WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' V =
        s • ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) := by
      calc
        _ = (fun x : Vec d ↦ WithLp.toLp 2 (s • x)) '' U := by
          rw [show V = s • U from rfl, ← Set.image_smul, Set.image_image]
        _ = _ := by
          rw [← Set.image_smul, Set.image_image]
          rfl
    rw [h, diam_smul₀, Real.norm_of_nonneg hs.le]

end AZCondensed
