module

public import IntermittentField.Corollaries.Separations.Psi
import IntermittentField.Exponents.Second.Pass2.Limit

/-! # `ψ` is Lipschitz in the cell matrices (09:6)

`zsep_psi_lipschitz`: for bounded Lipschitz `Φ_i` and a unit vector `ξ` there is `K` with
`|ψ(B) − ψ(B')| ≤ K δ` whenever `‖B_i − B'_i‖ ≤ δ` for every `i`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal NNReal

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

private theorem zsep_prod_sub_le {C : ℝ} (hC : 1 ≤ C) (a b : Fin r → ℝ) (s : Finset (Fin r))
    (ha : ∀ c, |a c| ≤ C) (hb : ∀ c, |b c| ≤ C) :
    |∏ c ∈ s, a c - ∏ c ∈ s, b c| ≤ C ^ s.card * ∑ c ∈ s, |a c - b c| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.prod_insert hc, Finset.sum_insert hc,
      Finset.card_insert_of_notMem hc]
    have hp : |∏ c ∈ s, a c| ≤ C ^ s.card := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun c _ ↦ ha c).trans (by simp)
    have e : a c * ∏ c ∈ s, a c - b c * ∏ c ∈ s, b c =
        (a c - b c) * ∏ c ∈ s, a c + b c * (∏ c ∈ s, a c - ∏ c ∈ s, b c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 : 0 ≤ C ^ s.card := by positivity
    have h1 := mul_le_mul_of_nonneg_left hp (abs_nonneg (a c - b c))
    have h2 := mul_le_mul (hb c) ih (abs_nonneg _) (by linarith)
    have h3 : 0 ≤ ∑ c ∈ s, |a c - b c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h4 : |a c - b c| * C ^ s.card ≤ C ^ s.card * C * |a c - b c| := by
      nlinarith [mul_nonneg h0 (abs_nonneg (a c - b c))]
    rw [pow_succ]
    nlinarith

private theorem zsep_integral_abs_le : ∫ z, |z| ∂gaussianReal 0 1 ≤ 1 := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hi : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := h2.integrable_sq
  have hv : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simpa [id, integral_id_gaussianReal] using this
  calc ∫ z, |z| ∂gaussianReal 0 1 ≤ ∫ z, (1 + z ^ 2) / 2 ∂gaussianReal 0 1 :=
        integral_mono (h2.integrable one_le_two).abs ((integrable_const _).add hi |>.div_const _)
          fun z ↦ by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const _) hi, hv]; simp

theorem zsep_psi_lipschitz [NeZero d] {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ} {LΦ : ℝ≥0}
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦl : ∀ i, LipschitzWith LΦ (Φ i)) {ξ : Vec d}
    (hξ : vecNorm ξ = 1) :
    ∃ K : ℝ, ∀ (B B' : Fin r → Mat d) (δ : ℝ), (∀ i, matrixOperatorNorm (B i - B' i) ≤ δ) →
      |crsepnPsi Φ ξ B - crsepnPsi Φ ξ B'| ≤ K * δ := by
  set C : ℝ := max 1 |CΦ| with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCb : ∀ i x, |Φ i x| ≤ C := fun i x ↦ (hΦb i x).trans ((le_abs_self _).trans (le_max_right _ _))
  refine ⟨r * (C ^ r * (LΦ * Real.sqrt 2)), fun B B' δ h ↦ ?_⟩
  set π : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ gaussianReal 0 1
  set F : (Fin r → Mat d) → (Fin r → ℝ) → ℝ := fun B Z ↦
    ∏ i, Φ i (Real.sqrt 2 * vecNorm (matVecMul (B i) ξ) * Z i) with hF
  have hn : Continuous fun (A : Mat d) ↦ vecNorm (matVecMul A ξ) := by
    unfold vecNorm matVecMul
    fun_prop
  have hFi : ∀ B, Integrable (F B) π := fun B ↦ Integrable.of_bound
    (continuous_finsetProd _ fun i _ ↦ (hΦl i).continuous.comp
      ((continuous_const.mul continuous_const).mul (continuous_apply i))).aestronglyMeasurable
    (C ^ r) (Filter.Eventually.of_forall fun Z ↦ by
      rw [Real.norm_eq_abs, hF, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hCb i _).trans (by simp))
  have habs : ∀ i, Integrable (fun Z : Fin r → ℝ ↦ |Z i|) π := fun i ↦
    integrable_comp_eval (μ := fun _ : Fin r ↦ gaussianReal 0 1) (i := i) (f := fun z : ℝ ↦ |z|)
      ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hpt : ∀ Z, |F B Z - F B' Z| ≤ C ^ r * ∑ i, (LΦ * Real.sqrt 2 * δ) * |Z i| := fun Z ↦ by
    refine (zsep_prod_sub_le hC1 _ _ Finset.univ (fun i ↦ hCb i _) (fun i ↦ hCb i _)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have h1 := (hΦl i).dist_le_mul (Real.sqrt 2 * vecNorm (matVecMul (B i) ξ) * Z i)
      (Real.sqrt 2 * vecNorm (matVecMul (B' i) ξ) * Z i)
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : |Real.sqrt 2 * vecNorm (matVecMul (B i) ξ) * Z i -
        Real.sqrt 2 * vecNorm (matVecMul (B' i) ξ) * Z i| ≤ Real.sqrt 2 * δ * |Z i| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      gcongr
      exact (extwo_abs_vecNorm_sub_le (B i) (B' i) hξ).trans (h i)
    calc _ ≤ _ := h1
      _ ≤ LΦ * (Real.sqrt 2 * δ * |Z i|) := by gcongr
      _ = _ := by ring
  have hnn : ∀ i, 0 ≤ δ := fun i ↦ (matrixOperatorNorm_nonneg _).trans (h i)
  have hm : ∀ i, ∫ Z, |Z i| ∂π ≤ 1 := fun i ↦ by
    rw [integral_comp_eval (μ := fun _ : Fin r ↦ gaussianReal 0 1) (i := i) (f := fun z : ℝ ↦ |z|)
      continuous_abs.aestronglyMeasurable]
    exact zsep_integral_abs_le
  calc |crsepnPsi Φ ξ B - crsepnPsi Φ ξ B'| = |∫ Z, (F B Z - F B' Z) ∂π| := by
        rw [integral_sub (hFi B) (hFi B')]; rfl
    _ ≤ ∫ Z, |F B Z - F B' Z| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ Z, C ^ r * ∑ i, (LΦ * Real.sqrt 2 * δ) * |Z i| ∂π :=
        integral_mono ((hFi B).sub (hFi B')).abs (((integrable_finsetSum _ fun i _ ↦
          (habs i).const_mul _).const_mul _)) hpt
    _ = C ^ r * ∑ i, (LΦ * Real.sqrt 2 * δ) * ∫ Z, |Z i| ∂π := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (habs i).const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ C ^ r * ∑ _i : Fin r, (LΦ * Real.sqrt 2 * δ) * 1 := by
        gcongr with i
        · exact mul_nonneg (mul_nonneg LΦ.coe_nonneg (Real.sqrt_nonneg 2)) (hnn i)
        · exact hm i
    _ = _ := by simp; ring

end

end IntermittentField
