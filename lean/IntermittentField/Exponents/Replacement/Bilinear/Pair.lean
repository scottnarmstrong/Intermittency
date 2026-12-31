module

public import IntermittentField.Exponents.Replacement.Local.Pairing

/-!
# The per-cube pairing bound of Lemma 8.3, Step 1

Combining the pairing identity (`exrepl_cube_pairing_finite`) with the product estimate
(`exrepl_product_projection`) and geometric bounds on the projections of `ψ` and of `G`
(08:119–128): the sums over `j` converge geometrically.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem exrepl_bil_rpow_pow (c : ℝ) (j : ℕ) : ((3 : ℝ) ^ c) ^ j = (3 : ℝ) ^ (c * j) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- A bounded Lipschitz multiplier keeps `L²`. -/
theorem exrepl_bil_memLp (Q : TriadicCube d) {ψ b : Vec d → ℝ}
    (hψ : MemLp ψ 2 (normalizedCubeMeasure Q)) {M L : ℝ} (hL0 : 0 ≤ L) (hM : ∀ x, |b x| ≤ M)
    (hL : ∀ x y, |b x - b y| ≤ L * ‖x - y‖) : MemLp (fun x ↦ b x * ψ x) 2 (normalizedCubeMeasure Q) := by
  have hbm : Measurable b := by
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ ?_).continuous.measurable
    simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal L hL0] using hL x y
  exact hψ.of_le_mul (c := M) (hbm.aestronglyMeasurable.mul hψ.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simpa [norm_mul, abs_mul] using
      mul_le_mul_of_nonneg_right (hM x) (norm_nonneg (ψ x)))

/-- `|⨍_Q bψG| ≤ M‖ψ‖ B + (M A + L 3^ℓ ‖ψ‖) B 3^{1/4} (1 - 3^{-1/4})⁻¹` when
`‖(1-P_j)ψ‖ ≤ A 3^{-3j/4}` and `‖P_j G‖ ≤ B 3^{j/4}`. -/
theorem exrepl_bil_pair (Q : TriadicCube d) {ψ b G : Vec d → ℝ}
    (hψ : MemLp ψ 2 (normalizedCubeMeasure Q)) (hG : MemLp G 2 (normalizedCubeMeasure Q))
    {M L A B : ℝ} (hL0 : 0 ≤ L) (hM : ∀ x, |b x| ≤ M) (hL : ∀ x y, |b x - b y| ≤ L * ‖x - y‖)
    (hA : ∀ j : ℕ, √(cubeBesovDepthAverage Q 2 ψ j) ≤ A * (3 : ℝ) ^ (-(3 / 4 : ℝ) * j))
    (hB : ∀ j : ℕ, √(cubeBesovCircDepthAverage Q 2 G j) ≤ B * (3 : ℝ) ^ ((1 / 4 : ℝ) * j)) :
    |cubeAverage Q fun x ↦ b x * ψ x * G x| ≤
      M * cubeLpNorm Q 2 ψ * B + (M * A + L * (cubeScaleFactor Q * cubeLpNorm Q 2 ψ)) * B *
        (3 : ℝ) ^ (1 / 4 : ℝ) * (1 - (3 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hA0 : 0 ≤ A := by simpa using (Real.sqrt_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := by simpa using (Real.sqrt_nonneg _).trans (hB 0)
  have hψ0 := cubeLpNorm_nonneg Q 2 ψ
  have hsf : 0 ≤ cubeScaleFactor Q := (zpow_pos (by norm_num) _).le
  have hφ := exrepl_bil_memLp Q hψ hL0 hM hL
  set E := M * A + L * (cubeScaleFactor Q * cubeLpNorm Q 2 ψ) with hE
  have hE0 : 0 ≤ E := by positivity
  set ρ : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ)) with hρ
  set κ : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hκ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by norm_num) _
  have hκ1 : κ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  -- the projections of `bψ`
  have hr : ∀ j : ℕ, √(cubeBesovDepthAverage Q 2 (fun x ↦ b x * ψ x) j) ≤ E * κ ^ j := by
    intro j
    refine (exrepl_product_projection Q hψ hL0 hM hL j).trans ?_
    have h1 : (3 : ℝ) ^ (-(3 / 4 : ℝ) * j) ≤ κ ^ j := by
      rw [hκ, exrepl_bil_rpow_pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    have h2 : ((3 : ℝ) ^ j)⁻¹ ≤ κ ^ j := by
      rw [hκ, exrepl_bil_rpow_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    calc _ ≤ M * (A * (3 : ℝ) ^ (-(3 / 4 : ℝ) * j)) + L * (cubeScaleFactor Q / (3 : ℝ) ^ j) *
          cubeLpNorm Q 2 ψ := add_le_add (mul_le_mul_of_nonneg_left (hA j) hM0) le_rfl
      _ ≤ M * (A * κ ^ j) + L * (cubeScaleFactor Q * cubeLpNorm Q 2 ψ) * κ ^ j := by
        refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA0) hM0) ?_
        rw [div_eq_mul_inv, show L * (cubeScaleFactor Q * ((3 : ℝ) ^ j)⁻¹) * cubeLpNorm Q 2 ψ =
          L * (cubeScaleFactor Q * cubeLpNorm Q 2 ψ) * ((3 : ℝ) ^ j)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = E * κ ^ j := by rw [hE]; ring
  -- the terms of the series
  have ht : ∀ j : ℕ, √(cubeBesovDepthAverage Q 2 (fun x ↦ b x * ψ x) j) *
      √(cubeBesovCircDepthAverage Q 2 G (j + 1)) ≤ E * B * (3 : ℝ) ^ (1 / 4 : ℝ) * ρ ^ j := by
    intro j
    have h3 : κ ^ j * (3 : ℝ) ^ ((1 / 4 : ℝ) * j) = ρ ^ j := by
      rw [hκ, hρ, exrepl_bil_rpow_pow, exrepl_bil_rpow_pow, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h4 : (3 : ℝ) ^ ((1 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ)) = (3 : ℝ) ^ (1 / 4 : ℝ) *
        (3 : ℝ) ^ ((1 / 4 : ℝ) * j) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
    calc _ ≤ (E * κ ^ j) * (B * (3 : ℝ) ^ ((1 / 4 : ℝ) * ((j + 1 : ℕ) : ℝ))) :=
          mul_le_mul (hr j) (hB (j + 1)) (Real.sqrt_nonneg _) (by positivity)
      _ = E * B * (3 : ℝ) ^ (1 / 4 : ℝ) * (κ ^ j * (3 : ℝ) ^ ((1 / 4 : ℝ) * j)) := by
          rw [h4]; ring
      _ = _ := by rw [h3]
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, √(cubeBesovDepthAverage Q 2 (fun x ↦ b x * ψ x) j) *
      √(cubeBesovCircDepthAverage Q 2 G (j + 1)) ≤
        E * B * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 - ρ)⁻¹ := by
    intro N
    refine (Finset.sum_le_sum fun j _ ↦ ht j).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
    exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun j _ ↦ by positivity
  have hnorm : cubeLpNorm Q 2 (fun x ↦ b x * ψ x) ≤ M * cubeLpNorm Q 2 ψ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [exrepl_loc_sq_eq Q hφ, mul_pow, exrepl_loc_sq_eq Q hψ, ← integral_const_mul]
    have : IsProbabilityMeasure (normalizedCubeMeasure Q) := ⟨normalizedCubeMeasure_apply_univ Q⟩
    refine integral_mono hφ.integrable_sq (hψ.integrable_sq.const_mul _) fun x ↦ ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_le.1 (hM x)]) (abs_le.1 (hM x)).2)
      (sq_nonneg _)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ M * cubeLpNorm Q 2 ψ * B +
      E * B * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 - ρ)⁻¹ + E * κ ^ N * cubeLpNorm Q 2 G) Filter.atTop
      (nhds (M * cubeLpNorm Q 2 ψ * B + E * B * (3 : ℝ) ^ (1 / 4 : ℝ) * (1 - ρ)⁻¹ +
        E * 0 * cubeLpNorm Q 2 G)) :=
    tendsto_const_nhds.add (((tendsto_pow_atTop_nhds_zero_of_lt_one hκ0.le hκ1).const_mul E).mul_const _)
  rw [mul_zero, zero_mul, add_zero] at hlim
  refine ge_of_tendsto' hlim fun N ↦ ?_
  refine (exrepl_cube_pairing_finite Q hφ hG N).trans ?_
  have h0 : √(cubeBesovCircDepthAverage Q 2 G 0) ≤ B := by simpa using hB 0
  have := hsum N
  have h5 := mul_le_mul (hnorm) h0 (Real.sqrt_nonneg _) (by positivity)
  have h6 := mul_le_mul_of_nonneg_right (hr N) (cubeLpNorm_nonneg Q 2 G)
  linarith [h5, h6]

end IntermittentField
