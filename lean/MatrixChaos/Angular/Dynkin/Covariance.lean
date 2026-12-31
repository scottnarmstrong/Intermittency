module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.euclidNorm
import MatrixChaos.Angular.SmallTime.Expansion

/-! # The finite-dimensional covariance contraction for the Dynkin expansion -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem angularDynkin_bilinear_sum
    (B : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) (v : Fin d → ℝ) :
    B v v = ∑ i, ∑ j, B (Pi.single i 1) (Pi.single j 1) * (v i * v j) := by
  conv_lhs =>
    arg 1
    arg 2
    rw [pi_eq_sum_univ' v]
  conv_lhs =>
    arg 2
    rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The expected Hessian term at an arbitrary starting point, with the second-moment
error from the Euler limit. -/
theorem angularDynkin_quadratic_bound (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : ℝ≥0), s ≤ 1 → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      let Δ := fun ω => (brownianSL hG s ω - 1) *ᵥ y
      let B := fderiv ℝ (fderiv ℝ g) y
      Integrable (fun ω => B (Δ ω) (Δ ω) / 2) P ∧
        |(∫ ω, B (Δ ω) (Δ ω) / 2 ∂P) - (s : ℝ) * angularGenerator g y| ≤
          K * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 2 *
            (∑ i, ∑ j, |B (Pi.single i 1) (Pi.single j 1)|) := by
  obtain ⟨K, hK, hcov⟩ := abs_integral_vecMulVec_brownianSL_sub_le hd hG
  refine ⟨K / 2, by positivity, ?_⟩
  intro s hs g y Δ B
  classical
  let A : Matrix (Fin d) (Fin d) ℝ := (1 / (((d : ℝ) - 1) * (d + 2))) •
    ((((d : ℝ) + 1) * (y ⬝ᵥ y)) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      (2 : ℝ) • vecMulVec y y)
  let b (i j : Fin d) := B (Pi.single i 1) (Pi.single j 1)
  let Q (i j : Fin d) := (∫ ω, Δ ω i * Δ ω j ∂P) - (s : ℝ) * A i j
  have hI (i j : Fin d) : Integrable (fun ω => b i j * (Δ ω i * Δ ω j)) P := by
    exact ((hcov s hs y i j).1).const_mul _
  have hb (i j : Fin d) :
      |Q i j| ≤ K * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 2 := (hcov s hs y i j).2
  have hrow (i : Fin d) : Integrable (fun ω => ∑ j, b i j * (Δ ω i * Δ ω j)) P :=
    integrable_finsetSum _ fun j _ => hI i j
  simp_rw [angularDynkin_bilinear_sum B (Δ _)]
  refine ⟨(integrable_finsetSum _ fun i _ => hrow i).div_const 2, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hrow i)]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j), integral_const_mul]
  have hcontract : (∑ i, ∑ j, b i j * ((s : ℝ) * A i j)) / 2 =
      (s : ℝ) * angularGenerator g y := by
    let c : ℝ := 1 / (((d : ℝ) - 1) * (d + 2))
    have hentry (i j : Fin d) : b i j * ((s : ℝ) * A i j) =
        ((s : ℝ) * c * (((d : ℝ) + 1) * (y ⬝ᵥ y))) * (if i = j then b i j else 0) -
        ((s : ℝ) * c * 2) * (b i j * (y i * y j)) := by
      simp only [A, c, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, one_apply, vecMulVec_apply]
      split_ifs <;> ring
    simp only [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    change (((s : ℝ) * c * (((d : ℝ) + 1) * (y ⬝ᵥ y))) * (∑ i, b i i) -
      ((s : ℝ) * c * 2) * (∑ i, ∑ j, b i j * (y i * y j))) / 2 = _
    rw [← angularDynkin_bilinear_sum B y, angularGenerator]
    rw [show (2 * ((d : ℝ) - 1) * ((d : ℝ) + 2)) =
      2 * (((d : ℝ) - 1) * ((d : ℝ) + 2)) by ring]
    simp only [c, b, B, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [← hcontract, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heq : (∑ i, ∑ j, b i j * (∫ ω, Δ ω i * Δ ω j ∂P)) -
      (∑ i, ∑ j, b i j * ((s : ℝ) * A i j)) = ∑ i, ∑ j, b i j * Q i j := by
    simp only [Q, mul_sub, Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ (∑ i, ∑ j, |b i j| * (K * (s : ℝ) ^ ((3 : ℝ) / 2) * euclidNorm y ^ 2)) / 2 := by
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb i j) (abs_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul, b]; ring

end MatrixChaos
