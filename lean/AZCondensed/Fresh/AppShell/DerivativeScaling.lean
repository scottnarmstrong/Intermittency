module

public import AZCondensed.Fresh.AppShell.DerivativeMoments
public import AZCondensed.Fresh.AppShell.ValueMoments
import AZCondensed.Fresh.AppShell.NormMoment
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Spatial derivative moments at unit scale and after triadic dilation. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Set Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem shell_matrixDerivativeNorm_smul_pos (c : ℝ) (hc : 0 < c)
    (D : ShellField.MatrixDerivative d) :
    ShellField.matrixDerivativeNorm (c • D) = c * ShellField.matrixDerivativeNorm D := by
  have h (s : ℝ) (hs : 0 ≤ s) (A : ShellField.MatrixDerivative d) :
      ShellField.matrixDerivativeNorm (s • A) ≤ s * ShellField.matrixDerivativeNorm A := by
    apply csSup_le (show (ShellField.matrixDerivativeNormValueSet (s • A)).Nonempty from ⟨0, none, rfl⟩)
    rintro a ⟨u, rfl⟩
    cases u with
    | none => exact mul_nonneg hs (ShellField.matrixDerivativeNorm_nonneg _)
    | some v =>
      change matrixOperatorNorm (s • A v.1) ≤ _
      rw [shell_matrix_operator_smul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ v.2) hs
  refine le_antisymm (h c hc.le D) ?_
  have he := mul_le_mul_of_nonneg_left (h c⁻¹ (inv_nonneg.2 hc.le) (c • D)) hc.le
  have hInv : (c⁻¹ • (c • D) : ShellField.MatrixDerivative d) = D := by
    ext v i k
    change c⁻¹ * (c * D v i k) = D v i k
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rw [hInv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at he
  exact he

private theorem shell_derivative_unit_moment :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
    ∀ (z : Vec d) (m : ℕ) (x : Vec d), euclideanBall x (1 / 8) ⊆ cube z (m : ℤ) →
    ∀ (q : ℝ), 1 ≤ q →
    let X := fun w : ℤ → ShellField d ↦ ShellField.matrixDerivativeNorm (oneShellTensorDerivative z (m : ℤ) (w 0) x)
    MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
      eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun γ cstar M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨C, hC, h⟩ := one_shell_tensor_at_unit_derivative_entry_moment d hd
  refine ⟨(d : ℝ) * (d : ℝ) ^ 2 * C, by positivity, ?_⟩
  intro γ cstar M hM z m x hx q hq X
  let ν := M.P.toMeasure
  let p := ENNReal.ofReal q
  let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
  let D (w : ℤ → ShellField d) := oneShellTensorDerivative z (m : ℤ) (w 0) x
  let Y (l : Fin d) (w : ℤ → ShellField d) := matrixOperatorNorm (D w (Pi.single l 1))
  have hp : 1 ≤ p := by simpa only [p, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have hD : Measurable D := (measurable_one_shell_tensor_derivative z (m : ℤ) x hx).comp
    (ShellField.measurable_shellCoordinate 0)
  have hm (l : Fin d) : Measurable (fun w : ℤ → ShellField d ↦ D w (Pi.single l 1)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    let L : ShellField.MatrixDerivative d →L[ℝ] ℝ :=
      (Matrix.entryLinearMap ℝ ℝ i k).toContinuousLinearMap.comp
        (ContinuousLinearMap.apply ℝ (Mat d) (Pi.single l 1))
    exact L.continuous.measurable.comp hD
  have hY (l : Fin d) := shell_matrix_operator_moment_of_entries (μ := ν)
    (T := fun w ↦ D w (Pi.single l 1)) hp (hm l) (fun i k ↦ h M γ cstar hM z m x hx l i k q hq)
  have hXm : AEStronglyMeasurable X ν :=
    (ShellField.matrixDerivativeNorm_continuous.measurable.comp hD).aestronglyMeasurable
  have hle (w : ℤ → ShellField d) : ‖X w‖ ≤ (∑ l : Fin d, Y l) w := by
    rw [show X w = ShellField.matrixDerivativeNorm (D w) from rfl, Real.norm_of_nonneg (ShellField.matrixDerivativeNorm_nonneg _)]
    simpa only [Y, Finset.sum_apply] using shell_matrixDerivativeNorm_le_sum (D w)
  refine ⟨(memLp_finsetSum' _ fun l _ ↦ (hY l).1).mono' hXm (.of_forall hle),
    ((eLpNorm_mono_real hXm hle).trans (eLpNorm_sum_le hp)).trans ?_⟩
  refine (Finset.sum_le_sum fun l _ ↦ (hY l).2).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  congr 1
  ring

/-- Equation (4.18). The zeroth and first spatial derivative moments on a unit shell are bounded by
the same dimension-only constant times the square root of the exponent. -/
theorem one_shell_tensor_unit_pointwise_moments :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
    ∀ (z : Vec d) (m : ℕ) (x : cube z (m : ℤ)), euclideanBall x.1 (1 / 8) ⊆ cube z (m : ℤ) →
    ∀ (q : ℝ), 1 ≤ q →
      let X := fun w : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z (m : ℤ) (w 0) x)
      let D := fun w : ℤ → ShellField d ↦ ShellField.matrixDerivativeNorm (oneShellTensorDerivative z (m : ℤ) (w 0) x.1)
      MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧ eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) ∧
      MemLp D (ENNReal.ofReal q) M.P.toMeasure ∧ eLpNorm D (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q) := by
  by_cases hd : 2 ≤ d
  swap
  · exact ⟨1, one_pos, fun γ cstar M _ ↦ (hd M.shellPrefix.dimension).elim⟩
  obtain ⟨A, hA, ha⟩ := unit_shell_operator_moment d hd
  obtain ⟨B, hB, hb⟩ := shell_derivative_unit_moment (d := d)
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro γ cstar M hM z m x hx q hq X D
  obtain ⟨hX, hXb⟩ := ha M γ cstar hM z m x hx q hq
  obtain ⟨hD, hDb⟩ := hb γ cstar M hM z m x.1 hx q hq
  exact ⟨hX, hXb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (Real.sqrt_nonneg q))), hD,
    hDb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg q)))⟩

private theorem hasFDerivAt_shell_tensor_dilation (z : Vec d) (m k : ℤ) (c : ℝ) (hc : c ≠ 0)
    (j : ShellField d) (x : cube z m)
    (hx' : euclideanBall ((3 : ℝ) ^ (-k) • x.1) (1 / 8) ⊆ cube ((3 : ℝ) ^ (-k) • z) (m - k)) :
    HasFDerivAt (fun y i l ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i l) y)
      ((c⁻¹ * (3 : ℝ) ^ (-k)) • oneShellTensorDerivative ((3 : ℝ) ^ (-k) • z) (m - k)
        (ShellField.rescale c ((3 : ℝ) ^ k) j) ((3 : ℝ) ^ (-k) • x.1)) x.1 := by
  let r := (3 : ℝ) ^ (-k)
  let J := ShellField.rescale c ((3 : ℝ) ^ k) j
  let F (y : Vec d) : Mat d := fun i l ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor z m j t i l) y
  let G (y : Vec d) : Mat d := fun i l ↦ shrinkingAverageLimit (fun t ↦ oneShellTensor (r • z) (m - k) J t i l) y
  have hG := ((hasFDerivAt_one_shell_tensor (r • z) (m - k) J (r • x.1) hx').comp x.1
    ((hasFDerivAt_id x.1).const_smul r)).const_smul c⁻¹
  have hEq : (fun y ↦ c⁻¹ • G (r • y)) =ᶠ[𝓝 x.1] F := by
    filter_upwards [(Model.cube_isDomain z m).1.mem_nhds x.2] with y hy
    have H : G (r • y) = c • F y := one_shell_tensor_at_rescale z m k c j ⟨y, hy⟩
    rw [H, inv_smul_smul₀ hc]
  refine (hG.congr_of_eventuallyEq hEq.symm).congr_fderiv ?_
  ext v i l
  let D := oneShellTensorDerivative (r • z) (m - k) J (r • x.1)
  change c⁻¹ * D (r • v) i l = (c⁻¹ * r) * D v i l
  have he := congrFun (congrFun (D.map_smul r v) i) l
  change D (r • v) i l = r * D v i l at he
  rw [he, mul_assoc]

private theorem shell_tensor_derivative_dilation (z : Vec d) (m k : ℤ) (c : ℝ) (hc : c ≠ 0)
    (j : ShellField d) (x : cube z m)
    (hx' : euclideanBall ((3 : ℝ) ^ (-k) • x.1) (1 / 8) ⊆ cube ((3 : ℝ) ^ (-k) • z) (m - k)) :
    oneShellTensorDerivative z m j x.1 =
      (c⁻¹ * (3 : ℝ) ^ (-k)) • oneShellTensorDerivative ((3 : ℝ) ^ (-k) • z) (m - k)
        (ShellField.rescale c ((3 : ℝ) ^ k) j) ((3 : ℝ) ^ (-k) • x.1) := by
  exact HasFDerivAt.fderiv (F := Mat d) (hasFDerivAt_shell_tensor_dilation z m k c hc j x hx')

/-- Equation (4.19). The zeroth and first spatial derivative moments scale with powers γk and γk −
k, respectively. -/
theorem one_shell_tensor_scaled_pointwise_moments :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m k : ℤ), k ≤ m →
    ∀ x : cube z m,
    (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x.1 - a)) →
    ∀ q : ℝ, 1 ≤ q →
      let X := fun w : ℤ → ShellField d ↦ matrixOperatorNorm (oneShellTensorAt z m (w k) x)
      let D := fun w : ℤ → ShellField d ↦ ShellField.matrixDerivativeNorm (oneShellTensorDerivative z m (w k) x.1)
      eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k)) ∧
      MemLp D (ENNReal.ofReal q) M.P.toMeasure ∧ eLpNorm D (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k - k)) := by
  obtain ⟨A, hA, hA'⟩ := eLpNorm_one_shell_tensor_le (d := d)
  obtain ⟨B, hB, hB'⟩ := shell_derivative_unit_moment (d := d)
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro γ cstar M hM hR z m k hkm x hx q hq X D
  have hX := (hA' γ cstar M hM hR z m k hkm x hx q hq).2
  refine ⟨hX.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _)), ?_⟩
  let z' := (3 : ℝ) ^ (-k) • z
  let x' := (3 : ℝ) ^ (-k) • x.1
  let c := (3 : ℝ) ^ (-γ * (k : ℝ))
  let a := c⁻¹ * (3 : ℝ) ^ (-k)
  have hc : 0 < c := by dsimp [c]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  let R (w : ℤ → ShellField d) := ShellField.rescale c ((3 : ℝ) ^ k) (w k)
  have hx' := shell_scaled_point_interior z m k hkm x hx
  let F (j : ShellField d) := ShellField.matrixDerivativeNorm (oneShellTensorDerivative z' (m - k) j x')
  let : MeasurableSpace (ShellField.MatrixDerivative d) := borel _
  let : BorelSpace (ShellField.MatrixDerivative d) := ⟨rfl⟩
  have hm : Measurable F := ShellField.matrixDerivativeNorm_continuous.measurable.comp
    (measurable_one_shell_tensor_derivative z' (m - k) x' hx')
  have hRm : Measurable R := (ShellField.continuous_rescale _ _).measurable.comp
    (ShellField.measurable_shellCoordinate k)
  have hLaw : IdentDistrib (F ∘ R) (fun w : ℤ → ShellField d ↦ F (w 0))
      M.P.toMeasure M.P.toMeasure :=
    ⟨(hm.comp hRm).aemeasurable, (hm.comp (ShellField.measurable_shellCoordinate 0)).aemeasurable,
      map_normalized_shell_readout_eq M γ cstar hM k hm⟩
  have he : D = a • (F ∘ R) := by
    funext w
    have hd := shell_tensor_derivative_dilation z m k c hc.ne' (w k) x hx'
    change oneShellTensorDerivative z m (w k) x.1 = a • oneShellTensorDerivative z' (m - k) (R w) x' at hd
    change ShellField.matrixDerivativeNorm (oneShellTensorDerivative z m (w k) x.1) = a * (F ∘ R) w
    rw [hd, shell_matrixDerivativeNorm_smul_pos a ha]
    rfl
  have hunit (l : ℤ) (hl : 0 ≤ l) (hxl : euclideanBall x' (1 / 8) ⊆ cube z' l) :
      let G := fun w : ℤ → ShellField d ↦ ShellField.matrixDerivativeNorm (oneShellTensorDerivative z' l (w 0) x')
      MemLp G (ENNReal.ofReal q) M.P.toMeasure ∧
      eLpNorm G (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (B * Real.sqrt q) := by
    lift l to ℕ using hl
    exact hB' γ cstar M hM z' l x' hxl q hq
  obtain ⟨hu, hub⟩ := hunit (m - k) (sub_nonneg.2 hkm) hx'
  rw [he]
  refine ⟨(hLaw.symm.memLp_snd hu).const_smul a, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg ha.le, hLaw.eLpNorm_eq]
  refine (mul_le_mul_right hub (ENNReal.ofReal a)).trans ?_
  rw [← ENNReal.ofReal_mul ha.le]
  have ha' : a = (3 : ℝ) ^ (γ * k - k) := by
    dsimp only [a, c]
    rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_inv, ← Real.rpow_intCast,
      Int.cast_neg, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), sub_eq_add_neg]
  rw [ha', mul_comm ((3 : ℝ) ^ (γ * (k : ℝ) - (k : ℝ)))]
  exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)

end AZCondensed
