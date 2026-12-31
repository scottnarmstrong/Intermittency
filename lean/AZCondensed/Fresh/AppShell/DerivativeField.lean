module

public import AZCondensed.Fresh.AppShell.DerivativeRepresentative
public import AZCondensed.Fresh.AppShell.PointLaw
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import AZCondensed.Fresh.Real.Mollifier

/-! Spatial derivative of the continuous one-shell tensor and its measurable readout. -/

public section

open MeasureTheory Homogenization Set Filter
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

/-- The spatial derivative of the shrinking-average representative of the one-shell tensor. -/
@[expose] noncomputable def oneShellTensorDerivative (z : Vec d) (m : ℤ) (j : ShellField d)
    (x : Vec d) : ShellField.MatrixDerivative d :=
  fderiv ℝ (fun y i k ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i k) y) x

theorem one_shell_tensor_derivative_apply (z : Vec d) (m : ℤ) (j : ShellField d) (x v : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) (i k : Fin d) :
    oneShellTensorDerivative z m j x v i k =
      fderiv ℝ (shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i k)) x v := by
  let D (a b : Fin d) := fderiv ℝ (shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t a b)) x
  have h (a b : Fin d) : HasFDerivAt (shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t a b))
      (D a b) x := (one_shell_tensor_at_representation z m j x a b hx).2.1.differentiableAt.hasFDerivAt
  have hc : HasFDerivAt (fun y a b ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t a b) y)
      (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.pi (D a)) x :=
    hasFDerivAt_pi.2 (fun a ↦ hasFDerivAt_pi.2 (h a))
  exact congrArg (fun L : ShellField.MatrixDerivative d ↦ L v i k) hc.fderiv

theorem hasFDerivAt_one_shell_tensor (z : Vec d) (m : ℤ) (j : ShellField d) (x : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) :
    HasFDerivAt (fun y i k ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i k) y)
      (oneShellTensorDerivative z m j x) x := by
  apply DifferentiableAt.hasFDerivAt
  apply differentiableAt_pi.2
  intro i
  apply differentiableAt_pi.2
  intro k
  exact (one_shell_tensor_at_representation z m j x i k hx).2.1.differentiableAt

private theorem measurable_shell_tensor_directional_entry (z : Vec d) (m : ℤ) (x v : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) (i k : Fin d) :
    Measurable (fun j : ShellField d ↦ oneShellTensorDerivative z m j x v i k) := by
  classical
  let Q := cube z m
  let hQ := (Model.cube_isDomain z m).1
  have hxQ : x ∈ Q := hx (center_mem_euclideanBall x (by norm_num))
  let U (y : Vec d) (j : ShellField d) : ℝ :=
    if hy : y ∈ Q then oneShellTensorAt z m j ⟨y, hy⟩ i k else 0
  have hU (y : Vec d) : Measurable (U y) := by
    by_cases hy : y ∈ Q
    · rw [show U y = (fun j ↦ oneShellTensorAt z m j ⟨y, hy⟩ i k) by
        funext j; exact dite_eq_left hy]
      exact (measurable_pi_apply k).comp
        ((measurable_pi_apply i).comp (measurable_one_shell_tensor_at z m ⟨y, hy⟩))
    · simp [U, hy]
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let A (n : ℕ) (j : ShellField d) := (r n)⁻¹ * (U (x + r n • v) j - U x j)
  have hA (n : ℕ) : Measurable (A n) := measurable_const.mul ((hU _).sub (hU _))
  refine measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.2 fun j ↦ ?_)
  let f (y : Vec d) := shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i k) y
  have hf := (one_shell_tensor_at_representation z m j x i k hx).2.1.differentiableAt.hasFDerivAt
  have hL : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf
    exact hf'.comp_hasDerivAt (0 : ℝ) hl
  have hr : Tendsto r atTop (𝓝 (0 : ℝ)) := by
    simpa only [r, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr' : Tendsto r atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨hr, .of_forall fun n ↦ show r n ≠ 0 from (by dsimp [r]; positivity)⟩
  rw [one_shell_tensor_derivative_apply z m j x v hx i k]
  refine (hL.tendsto_slope_zero.comp hr').congr' ?_
  have hnear : ∀ᶠ n in atTop, x + r n • v ∈ Q := by
    have ht : Tendsto (fun n ↦ x + r n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (hr.smul (tendsto_const_nhds (x := v)))
    exact ht.eventually (hQ.mem_nhds hxQ)
  filter_upwards [hnear] with n hn
  simp only [Function.comp_apply, A, U, dite_eq_left hn, dite_eq_left hxQ, oneShellTensorAt, f, zero_smul, add_zero, zero_add, smul_eq_mul]

/-- The derivative is measurable in the supplying shell at every point where
the unit-shell representation applies. -/
theorem measurable_one_shell_tensor_derivative (z : Vec d) (m : ℤ) (x : Vec d)
    (hx : euclideanBall x (1 / 8) ⊆ cube z m) :
    @Measurable _ _ _ (borel (ShellField.MatrixDerivative d))
      (fun j : ShellField d ↦ oneShellTensorDerivative z m j x) := by
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
  let P (l : Fin d) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) l
  let D (j : ShellField d) := oneShellTensorDerivative z m j x
  have he (j : ShellField d) : D j = ∑ l : Fin d, (P l).smulRight (D j (Pi.single l 1)) := by
    ext v i k
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, P,
      ContinuousLinearMap.proj_apply, ← map_smul, ← map_sum]
    rw [show (∑ l : Fin d, v l • (Pi.single l 1 : Vec d)) = v by
      ext a
      simp [Pi.single_apply]]
  have h (l : Fin d) : Measurable (fun j ↦ D j (Pi.single l 1)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun k ↦
      measurable_shell_tensor_directional_entry z m x (Pi.single l 1) hx i k
  have hs (l : Fin d) : Continuous (fun A : Mat d ↦ (P l).smulRight A) :=
    ((ContinuousLinearMap.smulRightL ℝ (Vec d) (Mat d)) (P l)).continuous
  let G (A : Fin d → Mat d) := ∑ l : Fin d, (P l).smulRight (A l)
  have hG : Continuous G := continuous_finsetSum _ fun l _ ↦ (hs l).comp (continuous_apply l)
  change Measurable D
  rw [funext he]
  exact hG.measurable.comp (Measurable.of_eval h)

omit [NeZero d] in
/-- The induced first-derivative norm is bounded by the sum of its coordinate matrices' norms. -/
theorem shell_matrixDerivativeNorm_le_sum (D : ShellField.MatrixDerivative d) :
    ShellField.matrixDerivativeNorm D ≤ ∑ l : Fin d, matrixOperatorNorm (D (Pi.single l 1)) := by
  apply csSup_le (show (ShellField.matrixDerivativeNormValueSet D).Nonempty from ⟨0, none, rfl⟩)
  rintro a ⟨u, rfl⟩
  cases u with
  | none => exact Finset.sum_nonneg fun _ _ ↦ matrixOperatorNorm_nonneg _
  | some v =>
    change matrixOperatorNorm (D v.1) ≤ _
    have he : (∑ l : Fin d, v.1 l • (Pi.single l 1 : Vec d)) = v.1 := by
      ext a
      simp [Pi.single_apply]
    have h (l : Fin d) : |v.1 l| ≤ 1 := by
      have H : |v.1 l| ≤ ‖v.1‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.1 l
      exact H.trans ((Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.norm_le_norm_toEuc v.1).trans v.2)
    nth_rw 1 [← he]
    simp only [matrixOperatorNorm, map_sum, map_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (h l)

/-- Each directional derivative entry is continuous on the region admitting the unit test ball. -/
theorem continuousOn_shell_tensor_derivative_entry (z : Vec d) (m : ℤ) (j : ShellField d)
    (v : Vec d) (i k : Fin d) :
    ContinuousOn (fun x ↦ oneShellTensorDerivative z m j x v i k)
      {x | euclideanBall x (1 / 8) ⊆ cube z m} := by
  intro x hx
  let φ := radialKernelScaled d (1 / 16)
  let ψ := AZCondensed.Fresh.RealMoment.radialMollifierPrimitive φ
  let V := fun y ↦ oneShellTensor z m j y i k
  let F := fun y ↦ ∑ l : Fin d, euclideanCoordSecondDeriv l i
    (fun t ↦ matVecMul (j t) (Pi.single k 1) l) y
  let E := (toEuc (d := d)).toContinuousLinearMap
  let D (t : Vec d) := (∫ y in cube z m, V y • (fderiv ℝ φ (toEuc (t - y))).comp E) +
    ∫ r in (0 : ℝ)..1, ∫ w : Vec d, F (t - r • w) • (fderiv ℝ ψ (toEuc w)).comp E
  have hD : Continuous D := (one_shell_tensor_at_representation z m j x i k hx).2.2.2
  have he (y : Vec d) (hy : euclideanBall y (1 / 8) ⊆ cube z m) :
      D y v = oneShellTensorDerivative z m j y v i k :=
    (congrArg (fun L : Vec d →L[ℝ] ℝ ↦ L v)
      (one_shell_tensor_at_representation z m j y i k hy).2.1.fderiv).symm.trans
        (one_shell_tensor_derivative_apply z m j y v hy i k).symm
  exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hD).continuousWithinAt.congr (fun y hy ↦ (he y hy).symm) (he x hx).symm

end AZCondensed
