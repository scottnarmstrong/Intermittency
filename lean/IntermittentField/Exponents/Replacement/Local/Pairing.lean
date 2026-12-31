module

public import AnomalousScaling.Block.Potential.Pairing
public import IntermittentField.Exponents.Replacement.Local.Product

/-!
# Local estimates for Lemma 8.3: the per-cube pairing bound

Step 1 of the proof of Lemma 8.3 (sections/08-exponents.tex:119–122): decomposing `φ = b ψ` and `g = F`
along the projections `P_0` and `P_{j+1} - P_j`, from the Homogenization pairing identity
`cubeBesovPairing_projection_eq_cubeAverage_mul_cubeAverage_add_sum` and the bound
`abs_cubeAverage_mul_projection_succ_projectionResidual_le_mul_cubeBesovCircDepthAverage`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem exrepl_loc_circ_zero (Q : TriadicCube d) (g : Vec d → ℝ) :
    √(cubeBesovCircDepthAverage Q 2 g 0) = |cubeAverage Q g| := by
  unfold cubeBesovCircDepthAverage descendantsAverage
  simp [descendantsAtDepth, Real.sqrt_sq_eq_abs]

private theorem exrepl_loc_residual_norm (Q : TriadicCube d) {φ : Vec d → ℝ}
    (hφ : MemLp φ 2 (normalizedCubeMeasure Q)) (N : ℕ) :
    cubeLpNorm Q 2 (cubeProjectionResidual Q N φ) = √(cubeBesovDepthAverage Q 2 φ N) := by
  have hr : MemLp (cubeProjectionResidual Q N φ) 2 (normalizedCubeMeasure Q) :=
    hφ.sub (cubeProjection_memLp Q N 2 φ)
  rw [cubeBesovDepthAverage_eq_descendantsAverage_projectionResidual]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [exrepl_loc_avg_lp_sq Q hr N, Real.sqrt_sq (cubeLpNorm_nonneg _ _ _)]

/-- Step 1 of Lemma 8.3 (finite form): on a cube `Q` with projections `P_j`, for every `N`,
`|⨍_Q φ g| ≤ ‖φ‖ ‖P_0 g‖ + ∑_{j<N} ‖(1-P_j)φ‖ ‖P_{j+1} g‖ + ‖(1-P_N)φ‖ ‖g‖`. -/
theorem exrepl_cube_pairing_finite (Q : TriadicCube d) {φ g : Vec d → ℝ}
    (hφ : MemLp φ 2 (normalizedCubeMeasure Q)) (hg : MemLp g 2 (normalizedCubeMeasure Q))
    (N : ℕ) :
    |cubeAverage Q fun x ↦ φ x * g x| ≤
      cubeLpNorm Q 2 φ * √(cubeBesovCircDepthAverage Q 2 g 0) +
        ∑ j ∈ Finset.range N,
          √(cubeBesovDepthAverage Q 2 φ j) * √(cubeBesovCircDepthAverage Q 2 g (j + 1)) +
        √(cubeBesovDepthAverage Q 2 φ N) * cubeLpNorm Q 2 g := by
  have hconj : cubeBesovConjExponent (2 : ℝ≥0∞) = 2 := by
    simpa only [cubeBesovConjExponent] using
      (ENNReal.HolderConjugate.conjExponent_eq (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)))
  have hgi := integrableOn_of_integrable_normalizedCubeMeasure (Q := Q) (hg.integrable (by norm_num))
  have hφi := integrableOn_of_integrable_normalizedCubeMeasure (Q := Q) (hφ.integrable (by norm_num))
  have hfl j (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      MemLp (cubeFluctuation R φ) 2 (normalizedCubeMeasure R) :=
    (memLp_on_descendant_of_memLp hR hφ).sub (memLp_const _)
  have hproj j R (hR : R ∈ descendantsAtDepth Q j) :
      MemLp (cubeProjection Q (j + 1) g) (cubeBesovConjExponent 2) (normalizedCubeMeasure R) :=
    cubeProjection_succ_memLp_of_mem_descendantsAtDepth _ g hR
  have hexpand := cubeBesovPairing_projection_eq_cubeAverage_mul_cubeAverage_add_sum
    Q 2 φ g N hgi (fun j _ ↦ hfl j) (fun j _ ↦ hproj j) (by norm_num)
  let r := cubeProjectionResidual Q N φ
  have hr : MemLp r 2 (normalizedCubeMeasure Q) := hφ.sub (cubeProjection_memLp Q N 2 φ)
  have hsplit : cubeAverage Q (fun x ↦ φ x * g x) =
      cubeBesovPairing Q φ (cubeProjection Q N g) + cubeAverage Q (fun x ↦ g x * r x) := by
    rw [← cubeBesovPairing_projection_comm Q N φ g hφi hgi]
    unfold cubeBesovPairing
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
    have h₁ : Integrable (fun x ↦ cubeProjection Q N φ x * g x) (normalizedCubeMeasure Q) :=
      (cubeProjection_memLp Q N 2 φ).integrable_mul hg
    have h₂ : Integrable (fun x ↦ g x * r x) (normalizedCubeMeasure Q) := hg.integrable_mul hr
    rw [← integral_add h₁ h₂]
    congr 1
    funext x
    dsimp [r, cubeProjectionResidual]
    ring
  have hres : |cubeAverage Q (fun x ↦ g x * r x)| ≤
      √(cubeBesovDepthAverage Q 2 φ N) * cubeLpNorm Q 2 g := by
    refine (abs_cubeAverage_mul_le_mul_cubeLpNorm_of_holderConjugate Q 2 2 _ _ hg hr).trans ?_
    rw [exrepl_loc_residual_norm Q hφ N, mul_comm]
  have hterm (j : ℕ) :
      |cubeAverage Q (fun x ↦ cubeProjection Q (j + 1) g x * cubeProjectionResidual Q j φ x)| ≤
        √(cubeBesovDepthAverage Q 2 φ j) * √(cubeBesovCircDepthAverage Q 2 g (j + 1)) := by
    have h := abs_cubeAverage_mul_projection_succ_projectionResidual_le_mul_cubeBesovCircDepthAverage
      Q 2 φ g j (by norm_num) (by norm_num) (by norm_num) (by rw [hconj]; norm_num) (hfl j)
      (hproj j)
    simp only [hconj, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow] at h
    exact h.trans_eq (mul_comm _ _)
  have hmean : |cubeAverage Q φ * cubeAverage Q g| ≤
      cubeLpNorm Q 2 φ * √(cubeBesovCircDepthAverage Q 2 g 0) := by
    rw [exrepl_loc_circ_zero, abs_mul]
    exact mul_le_mul_of_nonneg_right (exrepl_loc_abs_avg_le Q hφ) (abs_nonneg _)
  rw [hsplit, hexpand]
  refine (abs_add_le _ _).trans ?_
  have hsum := (abs_add_le _ _).trans (add_le_add hmean
    ((Finset.abs_sum_le_sum_abs _ (Finset.range N)).trans (Finset.sum_le_sum fun j _ ↦ hterm j)))
  linarith [hsum, hres]


end IntermittentField
