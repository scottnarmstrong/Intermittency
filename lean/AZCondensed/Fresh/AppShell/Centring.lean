module

public import AZCondensed.Fresh.AppShell.PointwiseScaling
public import AZCondensed.Fresh.AppShell.UnitMoments
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Measurability and centring of pointwise one-shell responses. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem one_shell_tensor_at_unit_integrable_entry (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (z : Vec d) (m : ℤ) (hm : 0 ≤ m) (x : cube z m) (i k : Fin d) :
    Integrable (fun w : ℤ → ShellField d ↦ oneShellTensorAt z m (w 0) x i k) M.P.toMeasure := by
  obtain ⟨C, A, _, _, h⟩ := one_shell_tensor_at_unit_entry_moment d M.shellPrefix.dimension
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Model.cube_isDomain z m).1 x.1 x.2
  let b := min r 1
  have hb : 0 < b := lt_min hr one_pos
  have hb' : b ≤ 1 := min_le_right _ _
  have hbQ : euclideanBall x.1 (b * (3 / 32)) ⊆ cube z m :=
    (euclideanBall_subset_metricBall (by positivity)).trans
      ((Metric.ball_subset_ball (by have := min_le_left r 1; dsimp [b]; linarith)).trans hball)
  lift m to ℕ using hm
  have hi := (h M γ cstar hM z m x b hb hb' hbQ i k 1 le_rfl).1
  exact memLp_one_iff_integrable.1 (by simpa only [ENNReal.ofReal_one] using hi)

/-- Lemma 4.2 (centred measurable). The pointwise Dirichlet response is an integrable measurable
function of its supplying shell and is centred by sign symmetry. -/
theorem one_shell_tensor_at_centered_measurable (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (z : Vec d) (m k : ℤ) (hkm : k ≤ m) (x : cube z m) :
    Measurable (fun j : ShellField d ↦ oneShellTensorAt z m j x) ∧
      Integrable (fun w : ℤ → ShellField d ↦ oneShellTensorAt z m (w k) x) M.P.toMeasure ∧
      (∫ w : ℤ → ShellField d, oneShellTensorAt z m (w k) x ∂M.P.toMeasure) = 0 := by
  let μ := M.P.toMeasure
  let z' := (3 : ℝ) ^ (-k) • z
  let x' : cube z' (m - k) := ⟨(3 : ℝ) ^ (-k) • x.1, zpow_smul_mem_cube z m k x⟩
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let R (w : ℤ → ShellField d) := ShellField.rescale c ((3 : ℝ) ^ k) (w k)
  have hR : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  let X (w : ℤ → ShellField d) := oneShellTensorAt z m (w k) x
  have hI (i l : Fin d) : Integrable (fun w ↦ X w i l) μ := by
    let F (j : ShellField d) := oneShellTensorAt z' (m - k) j x' i l
    have hF : Measurable F := (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
      (measurable_one_shell_tensor_at z' (m - k) x'))
    have hLaw : IdentDistrib (F ∘ R) (fun w : ℤ → ShellField d ↦ F (w 0)) μ μ :=
      ⟨(hF.comp hR).aemeasurable, (hF.comp (ShellField.measurable_shellCoordinate 0)).aemeasurable,
        map_normalized_shell_readout_eq M γ cstar hM k hF⟩
    have h := hLaw.symm.integrable_snd
      (one_shell_tensor_at_unit_integrable_entry M γ cstar hM z' (m - k) (sub_nonneg.2 hkm) x' i l)
    have he (w : ℤ → ShellField d) : (F ∘ R) w = c * X w i l :=
      congrFun (congrFun (one_shell_tensor_at_rescale z m k c (w k) x) i) l
    have hEq : (fun w ↦ X w i l) = fun w ↦ c⁻¹ * (F ∘ R) w := by
      funext w
      rw [he, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hEq]
    exact h.const_mul _
  have hRow (i : Fin d) : Integrable (fun w ↦ X w i) μ := Integrable.of_eval (hI i)
  have hX : Integrable X μ := Integrable.of_eval hRow
  refine ⟨measurable_one_shell_tensor_at z m x, hX, ?_⟩
  have hneg : Measure.map (ShellField.negateSequence (d := d)) μ = μ :=
    congrArg ProbabilityMeasure.toMeasure M.J3.negation
  have he (i l : Fin d) : IdentDistrib (fun w ↦ X w i l) (fun w ↦ -X w i l) μ μ := by
    have h : Measurable (fun w ↦ X w i l) := (measurable_pi_apply l).comp ((measurable_pi_apply i).comp
      ((measurable_one_shell_tensor_at z m x).comp (ShellField.measurable_shellCoordinate k)))
    have hEq : (fun w : ℤ → ShellField d ↦ X (ShellField.negateSequence w) i l) = fun w ↦ -X w i l := by
      funext w
      exact congrFun (congrFun (one_shell_tensor_at_negate z m (w k) x) i) l
    refine ⟨h.aemeasurable, h.neg.aemeasurable, ?_⟩
    rw [← hEq]
    change Measure.map (fun w ↦ X w i l) μ =
      Measure.map ((fun w ↦ X w i l) ∘ ShellField.negateSequence) μ
    rw [← Measure.map_map h ShellField.measurable_negateSequence, hneg]
  ext i l
  change (∫ w, X w ∂μ) i l = 0
  let L : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i l).toContinuousLinearMap
  change L (∫ w, X w ∂μ) = 0
  refine (L.integral_comp_comm hX).symm.trans ?_
  change (∫ w, X w i l ∂μ) = 0
  have h := (he i l).integral_eq
  rw [integral_neg] at h
  linarith

end AZCondensed
