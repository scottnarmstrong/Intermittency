module

public import MatrixChaos.Composition.Double.Cells.Back
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.NvJacobian.Entry

/-! # The Jacobians of the backward scheme at two nearby positions

`E|(𝒥_N(x))ᵗ - (𝒥_N(x'))ᵗ|_F² ≤ C γ (1 + R²)` if `e^u |x - x'| ≤ R`
(`sections/07-pf-composition.tex:73`): each column `𝒥_N e_i` is within `C γ` of the frozen-position
product `𝒩_N e_i` at the same position (`IsCompNoise.exists_coupleBack_vec`), and the frozen
products at `x`, `x'` are within `C γ R²` of each other (`IsCompNoise.exists_coupleBack_sub_vec`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem cells_norm_sq_add3 {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add₃_le).trans (le_of_eq rfl)
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, sq_nonneg (‖a‖ - ‖b‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖), pow_le_pow_left₀ (norm_nonneg _) h 2]

/-- **The Jacobians of the backward scheme at two positions.** -/
theorem IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_two_le (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ u : ℝ≥0, ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ N : ℕ, 0 < N → (u : ℝ) ≤ N → ∑ j ∈ range N, g (j * u / N) * ((u : ℝ) / N) ≤ Λ →
      ∀ (x x' : EuclideanSpace ℝ (Fin d)) (R : ℝ), Real.exp u * ‖x - x'‖ ≤ R →
      Integrable (fun ω => frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        (jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x')ᵀ) ^ 2) P ∧
      ∫ ω, frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        (jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x')ᵀ) ^ 2 ∂P ≤
        C * γ * (1 + R ^ 2) := by
  obtain ⟨C1, hC1, J1⟩ := IsCompNoise.exists_coupleBack_vec hd hQ Λ
  obtain ⟨C2, hC2, J2⟩ := IsCompNoise.exists_coupleBack_sub_vec hd hQ Λ
  refine ⟨d * (3 * (2 * C1 + C2)), fun {Ω} _ P _ W hW u γ hγ g hg N hN hu1 hΛ x x' R hR => ?_⟩
  set Nv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun y v ω => coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a')))
      (fun k : ℕ => (k : ℝ≥0) * u / N) y v N ω with hNv
  set Jv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d) :=
    fun y v ω => fderiv ℝ (compEulerBack W g 0 u N ω) y v with hJv
  have hpt (ω : Ω) : frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
      (jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x')ᵀ) ^ 2 =
      ∑ i, ‖Jv x (EuclideanSpace.single i 1) ω - Jv x' (EuclideanSpace.single i 1) ω‖ ^ 2 := by
    rw [frobNorm_sq_eq_sum_entries]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.sub_apply, nvJac_apply_fderiv, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, hJv]
  have e1 (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) := J1 P W hW u γ hγ g hg N hN hu1 hΛ y
    (EuclideanSpace.single i 1) (by simp)
  have e2 (i : Fin d) := J2 P W hW u γ hγ g hg N hN hu1 hΛ x x' (EuclideanSpace.single i 1) R hR
  have hdec (i : Fin d) (ω : Ω) : Jv x (EuclideanSpace.single i 1) ω - Jv x' (EuclideanSpace.single i 1) ω =
      (Jv x (EuclideanSpace.single i 1) ω - Nv x (EuclideanSpace.single i 1) ω) +
      (Nv x (EuclideanSpace.single i 1) ω - Nv x' (EuclideanSpace.single i 1) ω) +
      (Nv x' (EuclideanSpace.single i 1) ω - Jv x' (EuclideanSpace.single i 1) ω) := by abel
  have hm3 (i : Fin d) : MemLp (fun ω => Nv x' (EuclideanSpace.single i 1) ω -
      Jv x' (EuclideanSpace.single i 1) ω) 2 P := by
    have := (e1 x' i).1.neg
    convert this using 1
    funext ω
    simp [Nv, Jv]
  have hmem (i : Fin d) : MemLp (fun ω => Jv x (EuclideanSpace.single i 1) ω -
      Jv x' (EuclideanSpace.single i 1) ω) 2 P := by
    have := (((e1 x i).1).add (e2 i).1).add (hm3 i)
    convert this using 1
    funext ω
    simp only [Pi.add_apply]
    exact hdec i ω
  have hint (i : Fin d) := (hmem i).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simp only [hpt]
  refine ⟨integrable_finsetSum _ fun i _ => hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  have hbound (i : Fin d) : ∫ ω, ‖Jv x (EuclideanSpace.single i 1) ω -
      Jv x' (EuclideanSpace.single i 1) ω‖ ^ 2 ∂P ≤ 3 * (2 * C1 + C2) * γ * (1 + R ^ 2) := by
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1 with he
    have h1 : Integrable (fun ω => ‖Jv x e ω - Nv x e ω‖ ^ 2) P :=
      (e1 x i).1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have h2 : Integrable (fun ω => ‖Nv x e ω - Nv x' e ω‖ ^ 2) P :=
      (e2 i).1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have h3 : Integrable (fun ω => ‖Nv x' e ω - Jv x' e ω‖ ^ 2) P :=
      (hm3 i).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have b1 : ∫ ω, ‖Jv x e ω - Nv x e ω‖ ^ 2 ∂P ≤ C1 * γ := by
      simpa [he] using (e1 x i).2
    have b3 : ∫ ω, ‖Nv x' e ω - Jv x' e ω‖ ^ 2 ∂P ≤ C1 * γ := by
      have : ∫ ω, ‖Jv x' e ω - Nv x' e ω‖ ^ 2 ∂P ≤ C1 * γ := by simpa [he] using (e1 x' i).2
      refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ω => ?_)) this
      simp only [norm_sub_rev]
    have b2 : ∫ ω, ‖Nv x e ω - Nv x' e ω‖ ^ 2 ∂P ≤ C2 * γ * R ^ 2 := by
      simpa [he] using (e2 i).2
    calc _ ≤ ∫ ω, 3 * (‖Jv x e ω - Nv x e ω‖ ^ 2 + ‖Nv x e ω - Nv x' e ω‖ ^ 2 +
          ‖Nv x' e ω - Jv x' e ω‖ ^ 2) ∂P :=
          integral_mono (hint i) ((h1.add h2 |>.add h3).const_mul 3) fun ω => by
            simp only [hdec i ω]; exact cells_norm_sq_add3 _ _ _
      _ = 3 * (∫ ω, ‖Jv x e ω - Nv x e ω‖ ^ 2 ∂P + ∫ ω, ‖Nv x e ω - Nv x' e ω‖ ^ 2 ∂P +
          ∫ ω, ‖Nv x' e ω - Jv x' e ω‖ ^ 2 ∂P) := by
          rw [integral_const_mul]
          exact congrArg (3 * ·) ((integral_add (h1.add h2) h3).trans
            (congrArg (· + _) (integral_add h1 h2)))
      _ ≤ 3 * (C1 * γ + C2 * γ * R ^ 2 + C1 * γ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC2 hγ.le, mul_nonneg hC1 hγ.le,
          mul_nonneg (mul_nonneg hC2 hγ.le) (sq_nonneg R)]
  calc ∑ i, ∫ ω, ‖Jv x (EuclideanSpace.single i 1) ω - Jv x' (EuclideanSpace.single i 1) ω‖ ^ 2 ∂P
      ≤ ∑ _i : Fin d, 3 * (2 * C1 + C2) * γ * (1 + R ^ 2) := sum_le_sum fun i _ => hbound i
    _ = _ := by simp; ring

end MatrixChaos
