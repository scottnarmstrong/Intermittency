module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Root.Defs.Shell
public import Mathlib.MeasureTheory.Function.L2Space
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Exports.ShellPolish
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration

/-! # The Cameron–Martin field of a shell (`08-separation.tex:46`)

For `Y ∈ L²` of the shell law, the covariance `x ↦ E[j_k(x) Y]` of the shell `j_k` with `Y` is
again a shell field (`C²` and skew), obtained by differentiating under the integral, with the global
bound `|f| + 3^k |∇f| + 3^{2k} |∇²f| ≤ C 3^{γk} ‖Y‖_{L²}` (`qicm_exists_covField`).  At shell `0`
it vanishes at distance `√d` from a set `U` such that `Y` depends only on the values of `j_0` on `U`
(`qicm_integral_shell_mul_eq_zero`). -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3 Algsuperdiff.Section5.Support AnomalousScaling AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

-- On the operator spaces of the shell derivatives, instance search does not find the normed
-- structures that `ShellField` uses; they are named here.
private noncomputable local instance : ContinuousENorm (MatrixDerivative d) :=
  SeminormedAddGroup.toContinuousENorm

private noncomputable local instance : ContinuousENorm (MatrixSecondDerivative d) :=
  SeminormedAddGroup.toContinuousENorm

private noncomputable local instance : NormedSpace ℝ (MatrixSecondDerivative d) :=
  ContinuousLinearMap.toNormedSpace

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y b : Ω → ℝ}

private theorem qicm_linearMap_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (T : Mat d →ₗ[ℝ] F) {A : Ω → Mat d} (hA : Integrable A P) :
    T (∫ ω, A ω ∂P) = ∫ ω, T (A ω) ∂P :=
  ((LinearMap.toContinuousLinearMap T).integral_comp_comm hA).symm

private theorem qicm_opNorm_integral_le {A : Ω → Mat d} (hint : Integrable (fun ω ↦ Y ω • A ω) P)
    (hb : Integrable (fun ω ↦ |Y ω| * b ω) P) (h : ∀ᵐ ω ∂P, matrixOperatorNorm (A ω) ≤ b ω) :
    matrixOperatorNorm (∫ ω, Y ω • A ω ∂P) ≤ ∫ ω, |Y ω| * b ω ∂P := by
  let T : Mat d →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hT : ∀ B : Mat d, matrixOperatorNorm B = ‖T B‖ := fun _ ↦ rfl
  rw [hT, qicm_linearMap_integral T hint]
  refine norm_integral_le_of_norm_le hb ?_
  filter_upwards [h] with ω hω
  rw [map_smul, norm_smul, Real.norm_eq_abs, ← hT]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

private theorem qicm_derivNorm_integral_le {D : Ω → MatrixDerivative d}
    (hint : Integrable (fun ω ↦ Y ω • D ω) P) (hb0 : ∀ ω, 0 ≤ b ω)
    (hb : Integrable (fun ω ↦ |Y ω| * b ω) P) (h : ∀ᵐ ω ∂P, matrixDerivativeNorm (D ω) ≤ b ω) :
    matrixDerivativeNorm (∫ ω, Y ω • D ω ∂P) ≤ ∫ ω, |Y ω| * b ω ∂P := by
  refine csSup_le ⟨0, none, rfl⟩ ?_
  rintro r ⟨_ | u, rfl⟩
  · exact integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (hb0 ω)
  have e : (∫ ω, Y ω • D ω ∂P) u.1 = ∫ ω, Y ω • D ω u.1 ∂P :=
    ContinuousLinearMap.integral_apply hint u.1
  change matrixOperatorNorm ((∫ ω, Y ω • D ω ∂P) u.1) ≤ _
  rw [e]
  refine qicm_opNorm_integral_le ?_ hb ?_
  · exact (ContinuousLinearMap.apply ℝ (Mat d) u.1).integrable_comp hint
  · filter_upwards [h] with ω hω
    exact (matrixOperatorNorm_apply_le_matrixDerivativeNorm _ _ u.2).trans hω

private theorem qicm_secondNorm_integral_le {H : Ω → MatrixSecondDerivative d}
    (hint : Integrable (fun ω ↦ Y ω • H ω) P) (hb0 : ∀ ω, 0 ≤ b ω)
    (hb : Integrable (fun ω ↦ |Y ω| * b ω) P)
    (h : ∀ᵐ ω ∂P, matrixSecondDerivativeNorm (H ω) ≤ b ω) :
    matrixSecondDerivativeNorm (∫ ω, Y ω • H ω ∂P) ≤ ∫ ω, |Y ω| * b ω ∂P := by
  refine (matrixSecondDerivativeNorm_le_iff _ _).2
    ⟨integral_nonneg fun ω ↦ mul_nonneg (abs_nonneg _) (hb0 ω), fun u hu ↦ ?_⟩
  have e : (∫ ω, Y ω • H ω ∂P) u = ∫ ω, Y ω • H ω u ∂P :=
    ContinuousLinearMap.integral_apply hint u
  rw [e]
  refine qicm_derivNorm_integral_le ?_ hb0 hb ?_
  · exact (ContinuousLinearMap.apply ℝ (MatrixDerivative d) u).integrable_comp hint
  · filter_upwards [h] with ω hω
    exact (matrixDerivativeNorm_apply_le_matrixSecondDerivativeNorm _ _ hu).trans hω

private theorem qicm_integral_entry {A : Ω → Mat d} (hA : Integrable A P) (i j : Fin d) :
    (∫ ω, A ω ∂P) i j = ∫ ω, A ω i j ∂P :=
  qicm_linearMap_integral (Matrix.entryLinearMap ℝ ℝ i j) hA

end Integral

/-- The size `3^{γk} M_k(x + □_k)` of the shell `k` near `x` is bounded in `L²`, uniformly. -/
private theorem qicm_exists_envelope :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (k : ℤ) (x : Vec d),
      ∃ B : (ℤ → ShellField d) → ℝ, MemLp B 2 M.P.toMeasure ∧ (∀ ω, 0 ≤ B ω) ∧
        (∫ ω, B ω ^ 2 ∂M.P.toMeasure) ≤ (C * (3 : ℝ) ^ (M.gamma * k)) ^ 2 ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ cube x k, shellWeight k (ω k) y ≤ B ω := by
  obtain ⟨C₀, hC₀, h⟩ := eLpNorm_shellSize_le
  set C₁ : ℝ := C₀ * (Real.sqrt 2 + Real.sqrt (Real.log (1 + (1 : ℕ)))) with hC₁
  refine ⟨max C₁ 1, le_max_right _ _, fun d M k x ↦ ?_⟩
  have hsub : cube x k ⊆ ⋃ _i : Fin 1, closure (cube x k) :=
    subset_closure.trans (Set.subset_iUnion (fun _ : Fin 1 ↦ closure (cube x k)) 0)
  set S : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ shellSize M.gamma k (cube x k) (ω k) with hS
  have hSm : Measurable S := (measurable_shellSize _ _ _).comp (measurable_pi_apply k)
  have hS2 : eLpNorm S 2 M.P.toMeasure ≤ ENNReal.ofReal C₁ := by
    have := h d M k (cube x k) 1 (fun _ ↦ x) hsub 2 (by norm_num)
    rwa [ENNReal.ofReal_ofNat] at this
  have hfin : ∀ᵐ ω ∂M.P.toMeasure, S ω < ⊤ := by
    have h2 : ∫⁻ ω, S ω ^ (2 : ℝ) ∂M.P.toMeasure < ⊤ := by
      have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (two_ne_zero) (by norm_num)
        (hS2.trans_lt ENNReal.ofReal_lt_top)
      simpa using this
    filter_upwards [ae_lt_top (hSm.pow_const _) h2.ne] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 hω
  set a : ℝ := (3 : ℝ) ^ (M.gamma * k) with ha
  have ha0 : 0 < a := by positivity
  have htoReal : eLpNorm (fun ω ↦ (S ω).toReal) 2 M.P.toMeasure ≤ ENNReal.ofReal C₁ := by
    refine le_trans (eLpNorm_mono_enorm hSm.ennreal_toReal.aestronglyMeasurable fun ω ↦ ?_) hS2
    rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  have hm : MemLp (fun ω ↦ (S ω).toReal) 2 M.P.toMeasure :=
    htoReal.trans_lt ENNReal.ofReal_lt_top
  have hC₁0 : 0 ≤ C₁ := mul_nonneg (zero_le_one.trans hC₀) (by positivity)
  have hsq : ∫ ω, (S ω).toReal ^ 2 ∂M.P.toMeasure ≤ C₁ ^ 2 := by
    have h1 := ENNReal.toReal_le_of_le_ofReal hC₁0 htoReal
    rw [← Lp.norm_toLp _ hm] at h1
    have h2 : ∫ ω, (S ω).toReal ^ 2 ∂M.P.toMeasure = ‖hm.toLp _‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with ω hω
      simp [hω, pow_two]
    rw [h2]
    gcongr
  refine ⟨fun ω ↦ a * (S ω).toReal, hm.const_mul a,
    fun ω ↦ mul_nonneg ha0.le ENNReal.toReal_nonneg, ?_, ?_⟩
  · simp_rw [mul_pow]
    rw [integral_const_mul, mul_comm (max C₁ 1 ^ 2)]
    exact mul_le_mul_of_nonneg_left (hsq.trans (pow_le_pow_left₀ hC₁0 (le_max_left _ _) 2))
      (sq_nonneg _)
  · filter_upwards [hfin] with ω hω y hy
    have h1 : ENNReal.ofReal ((3 : ℝ) ^ (-(M.gamma * k)) * shellWeight k (ω k) y) ≤ S ω := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_right (le_iSup₂ (f := fun z (_ : z ∈ cube x k) ↦
        ENNReal.ofReal (shellWeight k (ω k) z)) y hy) _
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 h1
    rw [Real.rpow_neg zero_le_three, ← ha, inv_mul_le_iff₀ ha0] at h2
    exact h2

/-- **The covariance field of a shell.** For `Y ∈ L²` of the shell law, `x ↦ E[j_k(x) Y]` is a
shell field; its derivatives are the covariances of the derivatives of `j_k` with `Y`, and
`|f| + 3^k |∇f| + 3^{2k} |∇²f| ≤ C 3^{γk} ‖Y‖_{L²}` everywhere, with `C` universal. -/
theorem qicm_exists_covField :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : ℕ) (M : ABKModel d) (k : ℤ) (Y : (ℤ → ShellField d) → ℝ),
      MemLp Y 2 M.P.toMeasure →
      ∃ f : ShellField d,
        (∀ x i j, f x i j = ∫ ω, ω k x i j * Y ω ∂M.P.toMeasure) ∧
        (∀ x v i j, deriv f x v i j = ∫ ω, deriv (ω k) x v i j * Y ω ∂M.P.toMeasure) ∧
        (∀ x v w i j, secondDeriv f x v w i j
          = ∫ ω, secondDeriv (ω k) x v w i j * Y ω ∂M.P.toMeasure) ∧
        ∀ x, shellWeight k f x
          ≤ C * (3 : ℝ) ^ (M.gamma * k) * Real.sqrt (∫ ω, Y ω ^ 2 ∂M.P.toMeasure) := by
  obtain ⟨C, hC, henv⟩ := qicm_exists_envelope
  refine ⟨3 * C, by linarith, fun d M k Y hY ↦ ?_⟩
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; lia⟩
  set P := M.P.toMeasure with hP
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos k
  have h6 : (0 : ℝ) < (3 : ℝ) ^ (2 * k) := zpow_pos three_pos _
  have hjm : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ ω k) P :=
    (measurable_pi_apply k).aestronglyMeasurable
  have m0 : ∀ y, AEStronglyMeasurable (fun ω ↦ Y ω • ω k y) P := fun y ↦
    hY.aestronglyMeasurable.smul ((ShellField.continuous_eval y).comp_aestronglyMeasurable hjm)
  have m1 : ∀ y, AEStronglyMeasurable (fun ω ↦ Y ω • deriv (ω k) y) P := fun y ↦
    hY.aestronglyMeasurable.smul
      ((ShellField.continuous_eval_deriv y).comp_aestronglyMeasurable hjm)
  have m2 : ∀ y, AEStronglyMeasurable (fun ω ↦ Y ω • secondDeriv (ω k) y) P := fun y ↦
    hY.aestronglyMeasurable.smul
      ((ShellField.continuous_eval_secondDeriv y).comp_aestronglyMeasurable hjm)
  -- the pointwise bounds of the three derivatives by the envelope near `x`
  have key : ∀ x, ∃ B : (ℤ → ShellField d) → ℝ, MemLp B 2 P ∧ (∀ ω, 0 ≤ B ω) ∧
      (∫ ω, B ω ^ 2 ∂P) ≤ (C * (3 : ℝ) ^ (M.gamma * k)) ^ 2 ∧
      (∀ᵐ ω ∂P, ∀ y ∈ cube x k, shellWeight k (ω k) y ≤ B ω ∧
        matrixOperatorNorm (ω k y) ≤ B ω ∧
        matrixDerivativeNorm (deriv (ω k) y) ≤ ((3 : ℝ) ^ k)⁻¹ * B ω ∧
        matrixSecondDerivativeNorm (secondDeriv (ω k) y) ≤ ((3 : ℝ) ^ (2 * k))⁻¹ * B ω) := by
    intro x
    obtain ⟨B, hB, hB0, hB2, hBw⟩ := henv d M k x
    refine ⟨B, hB, hB0, hB2, ?_⟩
    filter_upwards [hBw] with ω hω y hy
    have h := hω y hy
    have a := matrixOperatorNorm_nonneg (ω k y)
    have b := mul_nonneg h3.le (matrixDerivativeNorm_nonneg (deriv (ω k) y))
    have c := mul_nonneg h6.le (matrixSecondDerivativeNorm_nonneg (secondDeriv (ω k) y))
    have h' := h
    unfold shellWeight at h'
    refine ⟨h, by linarith, ?_, ?_⟩
    · rw [le_inv_mul_iff₀ h3]; linarith
    · rw [le_inv_mul_iff₀ h6]; linarith
  have hYB : ∀ {B : (ℤ → ShellField d) → ℝ}, MemLp B 2 P →
      Integrable (fun ω ↦ |Y ω| * B ω) P := fun hB ↦ by
    simpa only [Real.norm_eq_abs] using! hY.norm.integrable_mul hB
  have hbound : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : (ℤ → ShellField d) → E)
      (B : (ℤ → ShellField d) → ℝ) (ω) (c : ℝ), ‖F ω‖ ≤ c * B ω →
      ‖Y ω • F ω‖ ≤ c * (|Y ω| * B ω) := by
    intro E _ _ F B ω c h
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  -- integrability of the three integrands
  have b0 : ∀ x, ∃ B : (ℤ → ShellField d) → ℝ, MemLp B 2 P ∧ ∀ᵐ ω ∂P, ∀ y ∈ cube x k,
      ‖Y ω • ω k y‖ ≤ 1 * (|Y ω| * B ω) ∧
      ‖Y ω • deriv (ω k) y‖ ≤ (d * ((3 : ℝ) ^ k)⁻¹) * (|Y ω| * B ω) ∧
      ‖Y ω • secondDeriv (ω k) y‖ ≤ (d * ((3 : ℝ) ^ (2 * k))⁻¹) * (|Y ω| * B ω) := by
    intro x
    obtain ⟨B, hB, -, -, h⟩ := key x
    refine ⟨B, hB, ?_⟩
    filter_upwards [h] with ω hω y hy
    obtain ⟨-, e0, e1, e2⟩ := hω y hy
    refine ⟨hbound (fun ω ↦ ω k y) B ω _ ?_,
      hbound (fun ω ↦ deriv (ω k) y) B ω _ ?_,
      hbound (fun ω ↦ secondDeriv (ω k) y) B ω _ ?_⟩
    · rw [one_mul]; exact (norm_le_matrixOperatorNorm _).trans e0
    · rw [mul_assoc]
      exact (norm_le_dim_mul_matrixDerivativeNorm _).trans
        (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg d))
    · rw [mul_assoc]
      exact (norm_le_dim_mul_matrixSecondDerivativeNorm _).trans
        (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg d))
  have hxc : ∀ x : Vec d, x ∈ cube x k := fun x ↦
    ⟨0, by
      rw [mem_openCubeSet_originCube_iff]
      intro i
      rw [Pi.zero_apply]
      constructor <;> linarith, add_zero x⟩
  have hopen : ∀ x : Vec d, cube x k ∈ 𝓝 x := fun x ↦
    ((isOpen_openCubeSet (originCube d k)).vadd x).mem_nhds (hxc x)
  have i0 : ∀ x, Integrable (fun ω ↦ Y ω • ω k x) P := fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    exact ((hYB hB).const_mul 1).mono' (m0 x) (h.mono fun ω hω ↦ (hω x (hxc x)).1)
  have i1 : ∀ x, Integrable (fun ω ↦ Y ω • deriv (ω k) x) P := fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    exact ((hYB hB).const_mul _).mono' (m1 x) (h.mono fun ω hω ↦ (hω x (hxc x)).2.1)
  have i2 : ∀ x, Integrable (fun ω ↦ Y ω • secondDeriv (ω k) x) P := fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    exact ((hYB hB).const_mul _).mono' (m2 x) (h.mono fun ω hω ↦ (hω x (hxc x)).2.2)
  set v : Vec d → Mat d := fun x ↦ ∫ ω, Y ω • ω k x ∂P with hv
  set D : Vec d → MatrixDerivative d := fun x ↦ ∫ ω, Y ω • deriv (ω k) x ∂P with hD
  set H : Vec d → MatrixSecondDerivative d :=
    fun x ↦ ∫ ω, Y ω • secondDeriv (ω k) x ∂P with hH
  have dv : ∀ x, HasFDerivAt v (D x) x := fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y ω ↦ Y ω • ω k y) (F' := fun y ω ↦ Y ω • deriv (ω k) y) (hopen x)
      (.of_forall m0) (i0 x) (m1 x) (h.mono fun ω hω y hy ↦ (hω y hy).2.1)
      ((hYB hB).const_mul _) (.of_forall fun ω y _ ↦ ((ω k).hasFDerivAt y).const_smul (Y ω))
  have dD : ∀ x, HasFDerivAt D (H x) x := fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun y ω ↦ Y ω • deriv (ω k) y) (F' := fun y ω ↦ Y ω • secondDeriv (ω k) y) (hopen x)
      (.of_forall m1) (i1 x) (m2 x) (h.mono fun ω hω y hy ↦ (hω y hy).2.2)
      ((hYB hB).const_mul _)
      (.of_forall fun ω y _ ↦
        (ContinuousLinearMap.lsmul ℝ ℝ (E := MatrixDerivative d) (Y ω)).hasFDerivAt.comp y
          ((ω k).deriv_hasFDerivAt y))
  have cH : Continuous H := continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨B, hB, h⟩ := b0 x
    refine continuousAt_of_dominated (.of_forall m2) (bound := fun ω ↦
      (d * ((3 : ℝ) ^ (2 * k))⁻¹) * (|Y ω| * B ω)) ?_ ((hYB hB).const_mul _)
      (.of_forall fun ω ↦ ((secondDeriv (ω k)).continuous.const_smul (Y ω)).continuousAt)
    filter_upwards [hopen x] with y hy
    exact h.mono fun ω hω ↦ (hω y hy).2.2
  have e0 : ∀ x i j, v x i j = ∫ ω, ω k x i j * Y ω ∂P := fun x i j ↦
    (qicm_integral_entry (i0 x) i j).trans
      (integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
  have skew : ∀ x i j, v x i j = -v x j i := fun x i j ↦ by
    rw [e0, e0, ← integral_neg]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      change ω k x i j * Y ω = -(ω k x j i * Y ω)
      rw [(ω k).skew_entry x i j, neg_mul])
  let f : ShellField d :=
    ⟨(⟨v, continuous_iff_continuousAt.2 fun x ↦ (dv x).continuousAt⟩,
      ⟨D, continuous_iff_continuousAt.2 fun x ↦ (dD x).continuousAt⟩, ⟨H, cH⟩), dv, dD, skew⟩
  have fv : ∀ x, f x = v x := fun _ ↦ rfl
  have fD : ∀ x, deriv f x = D x := fun _ ↦ rfl
  have fH : ∀ x, secondDeriv f x = H x := fun _ ↦ rfl
  refine ⟨f, e0, fun x u i j ↦ ?_, fun x u w i j ↦ ?_, fun x ↦ ?_⟩
  · have h2 : Integrable (fun ω ↦ Y ω • deriv (ω k) x u) P :=
      (ContinuousLinearMap.apply ℝ (Mat d) u).integrable_comp (i1 x)
    have h1 : D x u = ∫ ω, Y ω • deriv (ω k) x u ∂P :=
      ContinuousLinearMap.integral_apply (i1 x) u
    rw [fD, h1]
    exact (qicm_integral_entry h2 i j).trans
      (integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
  · have h2 : Integrable (fun ω ↦ Y ω • secondDeriv (ω k) x u) P :=
      (ContinuousLinearMap.apply ℝ (MatrixDerivative d) u).integrable_comp (i2 x)
    have h1 : H x u = ∫ ω, Y ω • secondDeriv (ω k) x u ∂P :=
      ContinuousLinearMap.integral_apply (i2 x) u
    have h5 : Integrable (fun ω ↦ Y ω • secondDeriv (ω k) x u w) P :=
      (ContinuousLinearMap.apply ℝ (Mat d) w).integrable_comp h2
    have h4 : H x u w = ∫ ω, Y ω • secondDeriv (ω k) x u w ∂P := by
      rw [h1]
      exact ContinuousLinearMap.integral_apply h2 w
    rw [fH, h4]
    exact (qicm_integral_entry h5 i j).trans
      (integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _))
  obtain ⟨B, hB, hB0, hB2, h⟩ := key x
  have hx := h.mono fun ω hω ↦ hω x (hxc x)
  have s0 := qicm_opNorm_integral_le (i0 x) (hYB hB) (hx.mono fun ω hω ↦ hω.2.1)
  have s1 := qicm_derivNorm_integral_le (b := fun ω ↦ ((3 : ℝ) ^ k)⁻¹ * B ω) (i1 x)
    (fun ω ↦ mul_nonneg (inv_nonneg.2 h3.le) (hB0 ω))
    (by simpa only [mul_left_comm] using! (hYB hB).const_mul ((3 : ℝ) ^ k)⁻¹)
    (hx.mono fun ω hω ↦ hω.2.2.1)
  have s2 := qicm_secondNorm_integral_le (b := fun ω ↦ ((3 : ℝ) ^ (2 * k))⁻¹ * B ω) (i2 x)
    (fun ω ↦ mul_nonneg (inv_nonneg.2 h6.le) (hB0 ω))
    (by simpa only [mul_left_comm] using! (hYB hB).const_mul ((3 : ℝ) ^ (2 * k))⁻¹)
    (hx.mono fun ω hω ↦ hω.2.2.2)
  simp_rw [mul_left_comm (|Y _|), integral_const_mul] at s1 s2
  rw [le_inv_mul_iff₀ h3] at s1
  rw [le_inv_mul_iff₀ h6] at s2
  have s : shellWeight k f x ≤ 3 * ∫ ω, |Y ω| * B ω ∂P := by
    unfold shellWeight
    rw [fv, fD, fH]
    linarith
  have hCS : ∫ ω, |Y ω| * B ω ∂P
      ≤ Real.sqrt (∫ ω, Y ω ^ 2 ∂P) * Real.sqrt (∫ ω, B ω ^ 2 ∂P) := by
    have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P) (f := fun ω ↦ |Y ω|) (g := B)
      Real.HolderConjugate.two_two (.of_forall fun ω ↦ abs_nonneg _) (.of_forall hB0)
      (by simpa [Real.norm_eq_abs] using! hY.norm) (by simpa using hB)
    simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using this
  have hB' : Real.sqrt (∫ ω, B ω ^ 2 ∂P) ≤ C * (3 : ℝ) ^ (M.gamma * k) :=
    (Real.sqrt_le_sqrt hB2).trans_eq (Real.sqrt_sq (by positivity))
  calc shellWeight k f x
      ≤ 3 * (Real.sqrt (∫ ω, Y ω ^ 2 ∂P) * (C * (3 : ℝ) ^ (M.gamma * k))) :=
        s.trans <| mul_le_mul_of_nonneg_left
          (hCS.trans (mul_le_mul_of_nonneg_left hB' (Real.sqrt_nonneg _))) zero_le_three
    _ = 3 * C * (3 : ℝ) ^ (M.gamma * k) * Real.sqrt (∫ ω, Y ω ^ 2 ∂P) := by ring

/-- At shell `0` the covariance with `Y` vanishes at distance `√d` from `U` if `Y` depends only on
the values of the shell on `U` (finite range of dependence). -/
theorem qicm_integral_shell_mul_eq_zero (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) {U : Set (Vec d)} (hU : MeasurableSet U)
    {Y : (ℤ → ShellField d) → ℝ}
    (hY : Measurable[⨆ y ∈ U, MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y)
      inferInstance] Y) {x : Vec d} (hx : ∀ y ∈ U, Real.sqrt d ≤ vecNorm (x - y)) (i j : Fin d) :
    ∫ ω, ω 0 x i j * Y ω ∂M.P.toMeasure = 0 := by
  have hind := hM.2.2 {x} U (measurableSet_singleton x) hU fun a ha y hy ↦ by
    rw [Set.mem_singleton_iff.1 ha]
    exact hx y hy
  rw [iSup_singleton] at hind
  have hent : Measurable[MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 x) inferInstance]
      fun ω : ℤ → ShellField d ↦ ω 0 x i j := by
    have h1 : Measurable fun A : Mat d ↦ A i j :=
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact h1.comp (comap_measurable _)
  have hfun : IndepFun (fun ω : ℤ → ShellField d ↦ ω 0 x i j) Y M.P.toMeasure :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind hY.comap_le) hent.comap_le)
  have hYm : Measurable Y := hY.mono (iSup₂_le fun y _ ↦
    ((ShellField.measurable_eval y).comp (measurable_pi_apply 0)).comap_le) le_rfl
  have h0 : ∫ ω, ω 0 x i j ∂M.P.toMeasure = 0 := by
    rw [← qicm_integral_entry (M.J1.integrable x), M.J1.mean_zero x]
    rfl
  rw [hfun.integral_fun_mul_eq_mul_integral
    ((ShellField.measurable_eval_entry x i j).comp (measurable_pi_apply 0)).aestronglyMeasurable
    hYm.aestronglyMeasurable, h0, zero_mul]

end QuenchedIntermittency.Separation
