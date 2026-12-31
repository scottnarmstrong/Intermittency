module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
import QuenchedIntermittency.Flat.Gram.Quad
import QuenchedIntermittency.Flat.Gram.Zero
import QuenchedIntermittency.Flat.Gram.Cube
import QuenchedIntermittency.Flat.Gram.Norm
import Mathlib.Analysis.Matrix.Spectrum

/-! # The Gram matrix of fields close to the coordinates (`07-flat.tex:16-20`, Lemma 9.1(c))

On the cube `Q = ball x₀ (ℓ/2)`: if `∑_a ‖U_a - ℓ_{e_a}‖_{L²(Q)} ≤ (4√3)⁻¹ ℓ^{1+d/2}` then
`ξ · G_Q(U) ξ ≥ ℓ²/48` for every `ξ` with `∑ ξ_a² = 1`. The hypothesis is on `L²(Q)`, which is
weaker than the printed one on `L²(D)` for `Q ⊆ D` (restriction of the measure). -/

public section

namespace QuenchedIntermittency.Flat

open MeasureTheory

variable {d : ℕ}

private theorem rpow_sq_aux {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (ℓ ^ (1 + (d : ℝ) / 2)) ^ 2 = ℓ ^ 2 * ℓ ^ d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hℓ.le, ← Real.rpow_natCast ℓ 2,
    ← Real.rpow_natCast ℓ d, ← Real.rpow_add hℓ]
  congr 1
  push_cast
  ring

/-- Lemma 9.1(c), quadratic form: if `U` is `L²(Q)`-close to the coordinates, then
`ξ · G_Q(U) ξ ≥ ℓ²/48` for all `ξ` with `∑ ξ_a² = 1`. -/
theorem qigram_quad_ge (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {U : Fin d → (Fin d → ℝ) → ℝ}
    (hS : ∑ a, eLpNorm (fun x ↦ U a x - x a) 2 (volume.restrict (Metric.ball x₀ (ℓ / 2))) ≤
      ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2)))
    {ξ : Fin d → ℝ} (hξ : ∑ a, ξ a ^ 2 = 1) :
    ℓ ^ 2 / 48 ≤ ξ ⬝ᵥ (qigramMatrix (Metric.ball x₀ (ℓ / 2)) U).mulVec ξ := by
  set Q := Metric.ball x₀ (ℓ / 2) with hQdef
  have hr : 0 < ℓ / 2 := by positivity
  have hQ : volume Q ≠ ⊤ := qigram_cube_volume_ne_top x₀ hr
  have hm : (volume Q).toReal = ℓ ^ d := by
    rw [qigram_cube_volume x₀ hr]; congr 1; ring
  have hm0 : volume Q ≠ 0 := (Metric.measure_ball_pos volume x₀ hr).ne'
  have hmpos : 0 < (volume Q).toReal := by rw [hm]; positivity
  have := qigram_isFinite hQ
  set θ := (4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθsq : θ ^ 2 = ℓ ^ 2 * ℓ ^ d / 48 := by
    rw [hθ, mul_pow, rpow_sq_aux hℓ, inv_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp
    norm_num
  set V : Fin d → (Fin d → ℝ) → ℝ := fun a x ↦ U a x - x a with hV
  set L : Fin d → (Fin d → ℝ) → ℝ := fun a x ↦ x a with hL
  have hVm : ∀ a, MemLp (V a) 2 (volume.restrict Q) := fun a ↦
    lt_of_le_of_lt (le_trans (Finset.single_le_sum
      (f := fun a ↦ eLpNorm (V a) 2 (volume.restrict Q)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ a)) hS) ENNReal.ofReal_lt_top
  have hLm : ∀ a, MemLp (L a) 2 (volume.restrict Q) := qigram_cube_memLp x₀ hr
  have hUV : ∀ a, U a = fun x ↦ V a x + L a x := fun a ↦ by ext x; simp [hV, hL]
  have hUm : ∀ a, MemLp (U a) 2 (volume.restrict Q) := fun a ↦ by
    rw [hUV a]; exact (hVm a).add (hLm a)
  -- splitting `U = L + V`
  have hsplit : ∀ x, qigramComb Q U ξ x = qigramComb Q L ξ x + qigramComb Q V ξ x := by
    intro x
    simp only [qigramComb, qigramOsc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have : ⨍ y in Q, U a y = (⨍ y in Q, L a y) + ⨍ y in Q, V a y := by
      simp only [setAverage_eq, ← smul_add]
      congr 1
      rw [← integral_add ((hLm a).integrable one_le_two) ((hVm a).integrable one_le_two)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [hV, hL]
    rw [this]
    simp only [hV, hL]
    ring
  have hLeq : qigramComb Q L ξ = qigramComb Q U ξ - qigramComb Q V ξ := by
    ext x; simp [hsplit x]
  -- the norm of `∑ ξ_a (V_a - avg)`
  have hg : MemLp (fun x ↦ ∑ a, ξ a * V a x) 2 (volume.restrict Q) :=
    memLp_finsetSum _ fun a _ ↦ (hVm a).const_mul (ξ a)
  have hξ1 : ∀ a, ‖ξ a‖ ≤ 1 := fun a ↦ by
    have : ξ a ^ 2 ≤ 1 := hξ ▸ Finset.single_le_sum (f := fun i ↦ ξ i ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ a)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hgθ : (eLpNorm (fun x ↦ ∑ a, ξ a * V a x) 2 (volume.restrict Q)).toReal ≤ θ := by
    refine ENNReal.toReal_le_of_le_ofReal hθ0 ?_
    refine le_trans ?_ hS
    calc eLpNorm (fun x ↦ ∑ a, ξ a * V a x) 2 (volume.restrict Q)
        = eLpNorm (∑ a, fun x ↦ ξ a * V a x) 2 (volume.restrict Q) := by
          congr 1; ext x; simp
      _ ≤ ∑ a, eLpNorm (fun x ↦ ξ a * V a x) 2 (volume.restrict Q) :=
          eLpNorm_sum_le one_le_two
      _ ≤ ∑ a, eLpNorm (V a) 2 (volume.restrict Q) := by
          refine Finset.sum_le_sum fun a _ ↦
            eLpNorm_mono ((hVm a).const_mul (ξ a)).aestronglyMeasurable fun x ↦ ?_
          simp only [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hξ1 a)
  have hVθ : (eLpNorm (qigramComb Q V ξ) 2 (volume.restrict Q)).toReal ≤ θ := by
    have e : qigramComb Q V ξ = fun x ↦ (∑ a, ξ a * V a x) - ⨍ y in Q, ∑ a, ξ a * V a y := by
      ext x; exact qigram_comb_eq hQ hVm ξ x
    rw [e]
    exact (qigram_eLpNorm_sub_average_le Q hm0 hQ _ hg).trans hgθ
  -- the norm of the linear part
  have hLsq : (eLpNorm (qigramComb Q L ξ) 2 (volume.restrict Q)).toReal = 2 * θ := by
    have h1 := qigram_eLpNorm_sq _ (qigram_memLp_comb hQ hLm ξ)
    have h2 := qigram_quad hQ hLm ξ
    have h3 : qigramMatrix Q L = (ℓ ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      qigram_cube_matrix x₀ hℓ
    rw [h3] at h2
    have h4 : ξ ⬝ᵥ ((ℓ ^ 2 / 12) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec ξ = ℓ ^ 2 / 12 := by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have : ξ ⬝ᵥ ξ = 1 := by simpa [dotProduct, sq] using hξ
      rw [this, mul_one]
    rw [h4, hm] at h2
    have h5 : ∫ x in Q, qigramComb Q L ξ x ^ 2 = ℓ ^ 2 * ℓ ^ d / 12 := by
      have : (volume Q).toReal * (ℓ ^ 2 / 12) = ((volume Q).toReal)⁻¹ ⁻¹ * (ℓ ^ 2 / 12) := by simp
      rw [hm] at *
      field_simp at h2
      linarith
    refine (sq_eq_sq₀ ENNReal.toReal_nonneg (by positivity)).1 ?_
    rw [h1, h5]
    nlinarith [hθsq]
  -- the lower bound
  have hUθ : θ ≤ (eLpNorm (qigramComb Q U ξ) 2 (volume.restrict Q)).toReal := by
    have := qigram_eLpNorm_sub_le (qigramComb Q U ξ) (qigramComb Q V ξ)
      (qigram_memLp_comb hQ hUm ξ) (qigram_memLp_comb hQ hVm ξ)
    rw [← hLeq] at this
    linarith
  have h1 := qigram_eLpNorm_sq _ (qigram_memLp_comb hQ hUm ξ)
  rw [qigram_quad hQ hUm, hm]
  have h2 : θ ^ 2 ≤ ∫ x in Q, qigramComb Q U ξ x ^ 2 := by
    rw [← h1]; exact pow_le_pow_left₀ hθ0 hUθ 2
  rw [hθsq] at h2
  have hℓd : 0 < ℓ ^ d := by positivity
  calc ℓ ^ 2 / 48 = (ℓ ^ d)⁻¹ * (ℓ ^ 2 * ℓ ^ d / 48) := by field_simp
    _ ≤ (ℓ ^ d)⁻¹ * ∫ x in Q, qigramComb Q U ξ x ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hℓd.le)

/-- Lemma 9.1(c), determinant: under the hypothesis of `qigram_quad_ge`, `det G_Q(U) ≥ (ℓ²/48)^d`
(in particular `det G_Q(U) ≠ 0`). -/
theorem qigram_det_ge (x₀ : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {U : Fin d → (Fin d → ℝ) → ℝ}
    (hS : ∑ a, eLpNorm (fun x ↦ U a x - x a) 2 (volume.restrict (Metric.ball x₀ (ℓ / 2))) ≤
      ENNReal.ofReal ((4 * Real.sqrt 3)⁻¹ * ℓ ^ (1 + (d : ℝ) / 2))) :
    (ℓ ^ 2 / 48) ^ d ≤ (qigramMatrix (Metric.ball x₀ (ℓ / 2)) U).det := by
  have hH : (qigramMatrix (Metric.ball x₀ (ℓ / 2)) U).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, qigramMatrix, mul_comm]
  rw [hH.det_eq_prod_eigenvalues]
  calc (ℓ ^ 2 / 48) ^ d = ∏ _i : Fin d, ℓ ^ 2 / 48 := by rw [Finset.prod_const]; simp
    _ ≤ ∏ i, ((hH.eigenvalues i : ℝ) : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
        rw [hH.eigenvalues_eq i]
        have hn := (hH.eigenvectorBasis).orthonormal.1 i
        have h1 : ∑ a, (hH.eigenvectorBasis i) a ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i)
          simpa [hn] using this.symm
        simpa using qigram_quad_ge x₀ hℓ hS h1

end QuenchedIntermittency.Flat
