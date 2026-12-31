module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Response
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Count.Perturbation
import AnomalousScaling.Prelim.Perturb.CubeResponse

/-! # The response after adding shells and a constant matrix

Section 11, Step 6d (`12-order.tex:316`): if a skew field `K` and a constant skew matrix `H` are
added to a field `a` on a cube `Q`, and the comparator is changed from `σ` to `σ'`, then the
response of the new field is bounded by the error of `a`, the size of `K` on `Q`, the size of `H`
and the ratio of the comparators. The bound keeps the powers of the size of the shells, so that it
can be used with the constant `T₀` of the good event.
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open AnomalousScaling

namespace QuenchedIntermittency.OrderTiltEvent

variable {d : ℕ}

/-- The arithmetic of the two perturbations: the error is linear in the small factor `α`. -/
private theorem shift_arith {c K α P F E B J Y S : ℝ} (hc : 0 < c) (hK : 1 ≤ K) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hP : 1 ≤ P) (hF : 1 ≤ F) (hE0 : 0 ≤ E) (hB0 : 0 ≤ B) (hJ : 0 ≤ J)
    (hE : E ≤ α * P) (hB : B ≤ K * (α * P)) (hY : Y ≤ K * (α * P * F))
    (hJB : Real.sqrt J ≤ c * (1 + E + B) ^ 2 * (E + B))
    (hS : S ≤ 2 * (Real.sqrt J + Y * Real.sqrt (1 + J))) :
    S ≤ 2 * (c * (1 + 2 * K) ^ 3 + K * (1 + c * (1 + 2 * K) ^ 3)) * (α * (P ^ 4 * F)) := by
  set R := c * (1 + 2 * K) ^ 3 with hR
  have hR0 : 0 ≤ R := by positivity
  have hαP : α * P ≤ P := mul_le_of_le_one_left (by linarith) hα1
  have hsum : E + B ≤ (1 + 2 * K) * (α * P) := by
    nlinarith only [hE, hB, mul_nonneg hα (zero_le_one.trans hP), hK]
  have hone : 1 + E + B ≤ (1 + 2 * K) * P := by
    nlinarith only [hE, hB, hαP, hP, mul_le_mul_of_nonneg_left hαP (zero_le_one.trans hK), hK]
  have hs : Real.sqrt J ≤ R * (α * P ^ 3) := by
    refine hJB.trans ?_
    calc c * (1 + E + B) ^ 2 * (E + B)
        ≤ c * ((1 + 2 * K) * P) ^ 2 * ((1 + 2 * K) * (α * P)) := by gcongr
      _ = R * (α * P ^ 3) := by rw [hR]; ring
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have h1 : Real.sqrt (1 + J) ≤ (1 + R) * P ^ 3 := by
    have h2 : Real.sqrt (1 + J) ≤ 1 + Real.sqrt J := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt hJ, Real.sqrt_nonneg J]
    have h3 : R * (α * P ^ 3) ≤ R * P ^ 3 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hα1) hR0
    linarith only [h2, hs, h3, hP3]
  have h4 : Y * Real.sqrt (1 + J) ≤ K * (α * P * F) * ((1 + R) * P ^ 3) :=
    mul_le_mul hY h1 (Real.sqrt_nonneg _) (by positivity)
  have h5 : R * (α * P ^ 3) ≤ R * (α * (P ^ 4 * F)) := by
    have : P ^ 3 ≤ P ^ 4 * F := by
      calc P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
        _ ≤ P ^ 4 * F := le_mul_of_one_le_right (by positivity) hF
    gcongr
  calc S ≤ _ := hS
    _ ≤ 2 * (R * (α * (P ^ 4 * F)) + K * (α * P * F) * ((1 + R) * P ^ 3)) := by
      linarith only [hs, h4, h5]
    _ = _ := by ring

/-- **The response after a perturbation.** On a cube `Q = y + □_j`, let the error of `a` be at most
`α P`, the size of the skew field `K` at most `K₀ α P`, and `|σ'/σ - 1| + σ⁻¹|H| ≤ K₀ α P F` with
`σ ≤ 4 σ'`, `α ≤ 1 ≤ P, F`. Then `𝔍(Q; a + K - (K)_Q + H, σ') ≤ C α² (P⁴ F)²`. -/
theorem exists_coarseJ_shift_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (K₀ : ℝ) (hK₀ : 1 ≤ K₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {y : Vec d} {j : ℤ} {a : CoeffField d}, IsUniformlyElliptic (cube y j) a →
      ∀ {K : Vec d → Mat d}, IsSkewW2Infty (cube y j) K → ∀ {H : Mat d}, matTranspose H = -H →
      ∀ {σ σ' α P F : ℝ}, 0 < σ → 0 < σ' → σ ≤ 4 * σ' → 0 ≤ α → α ≤ 1 → 1 ≤ P → 1 ≤ F →
      homogErrorS (1 / 256) 1 y j a σ ≤ α * P →
      (skewSize σ j (cube y j) K).toReal ≤ K₀ * (α * P) →
      |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H ≤ K₀ * (α * P * F) →
      coarseJ (cube y j) (fun z ↦ a z + (K z - volumeAverageMat (cube y j) K) + H) σ' ≤
        C * (α * (P ^ 4 * F)) ^ 2 := by
  obtain ⟨c, hc, hp⟩ := pre_count_centered_perturbation hd
  set C₁ : ℝ := 2 * (c * (1 + 2 * K₀) ^ 3 + K₀ * (1 + c * (1 + 2 * K₀) ^ 3))
  have hC₁ : 1 ≤ C₁ := by
    have : 0 ≤ c * (1 + 2 * K₀) ^ 3 := by positivity
    simp only [C₁]
    nlinarith only [this, hK₀, mul_nonneg (zero_le_one.trans hK₀) this]
  refine ⟨C₁ ^ 2, one_le_pow₀ hC₁, ?_⟩
  intro y j a ha K hK H hH σ σ' α P F hσ hσ' hσσ hα hα1 hP hF hE hB hY
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hb := hp hR (y := y) (k := j) (a := a) (by rwa [compare_rotCube_one]) (K := K)
    (by rwa [compare_rotCube_one]) hσ
  simp only [compare_rotCube_one] at hb
  obtain ⟨hb₀, hjb⟩ := hb
  set b₀ : CoeffField d := fun z ↦ a z + (K z - volumeAverageMat (cube y j) K)
  have hconst := coarseJ_sqrt_add_constant_skew hR (x := y) (l := j) (a := b₀)
    (by rwa [compare_rotCube_one]) hH hσ hσ'
  simp only [compare_rotCube_one] at hconst
  have hfac : Real.sqrt σ / Real.sqrt σ' ≤ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hσ')]
    calc Real.sqrt σ ≤ Real.sqrt (4 * σ') := Real.sqrt_le_sqrt hσσ
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
  have hD0 : 0 ≤ |σ' / σ - 1| + σ⁻¹ * matrixOperatorNorm H :=
    add_nonneg (abs_nonneg _) (mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg _))
  have h := shift_arith hc hK₀ hα hα1 hP hF (homogErrorS_nonneg (by norm_num) ..)
    ENNReal.toReal_nonneg (coarseJ_nonneg ..) hE hB hY hjb
    (hconst.trans (mul_le_mul_of_nonneg_right hfac
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hD0 (Real.sqrt_nonneg _)))))
  have h2 := (Real.sqrt_le_left (by positivity)).1 h
  exact h2.trans_eq (by ring)

end QuenchedIntermittency.OrderTiltEvent
