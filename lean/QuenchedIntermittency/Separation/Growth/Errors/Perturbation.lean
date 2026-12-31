module

public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Shared.CubePerturb
import AnomalousScaling.Prelim.Shared.CubeFamily
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Perturb.Weighted

/-!
# The cost of adding a smooth shift and a constant skew matrix

The centered smooth perturbation and the subsequent mean correction in
Step 1(ii)–(iii) of Proposition 10.3 (`08-separation.tex:89–91`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling AnomalousScaling.FirstOrder

namespace QuenchedIntermittency.Separation

/-- At exponent `1/64`, adding a centered smooth shift and then a constant
skew correction costs at most a fixed multiple of the sum of the three
budgets. The correction may be the mean of the entire shift or the mean of
the single shell whose index lies at or below the observation scale. -/
theorem qigrowA_perturbation (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (r : ℤ) (σ : ℝ), 0 < σ →
      ∀ (a : CoeffField d) (K : Vec d → Mat d) (H : Mat d),
        let W := cube x r
        let aK := fun y ↦ a y + (K y - volumeAverageMat W K)
        IsUniformlyElliptic W a → IsUniformlyElliptic W aK →
        IsSkewW2Infty W K → matTranspose H = -H →
        let E := homogErrorS (1 / 64) 1 x r a σ
        let B := (skewSize σ r W K).toReal
        let δ := σ⁻¹ * matrixOperatorNorm H
        E + B ≤ 1 → δ ≤ 1 →
        homogErrorS (1 / 64) 1 x r (fun y ↦ aK y + H) σ ≤ C * (E + B + δ) := by
  obtain ⟨A, hA, hsmooth⟩ := LocalStability.exists_homogErrorS_add_smooth_skew_le d hd
  refine ⟨6 * (256 * A) + 3, by positivity, ?_⟩
  intro x r σ hσ a K H W aK ha haK hK hH E B δ hsmall hδ
  have ht : (0 : ℝ) < 1 / 64 := by norm_num
  have hE : 0 ≤ E := homogErrorS_nonneg ht ..
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hδ₀ : 0 ≤ δ := mul_nonneg (inv_nonneg.mpr hσ.le) (matrixOperatorNorm_nonneg _)
  have hc : homogErrorS (1 / 64) 1 x r aK σ ≤ (256 * A) * (E + B) := by
    have := hsmooth x r (1 / 64) σ ht (by norm_num) hσ a K ha hK haK
    change homogErrorS (1 / 64) 1 x r aK σ ≤ A * (1 / 64 : ℝ)⁻¹ * (1 + E + B) ^ 2 * (E + B) at this
    refine this.trans ?_
    have hs : (1 + E + B) ^ 2 ≤ (2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hE, hB]) (by linarith only [hsmall]) _
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A * (1 / 64 : ℝ)⁻¹)) (add_nonneg hE hB)
    exact h.trans_eq (by ring)
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hrot := compare_rotCube_one x r
  have haK' : IsUniformlyElliptic (rotCube 1 x r) aK := hrot ▸ haK
  have hsub : ∀ k, ∀ Q ∈ subcubeFamily (1 : Mat d) x r k, Q ⊆ rotCube 1 x r := by
    intro k Q hQ
    unfold subcubeFamily at hQ
    split_ifs at hQ with hk
    · obtain ⟨z, hz, rfl⟩ := hQ
      exact perturb_subcube_subset 1 x hk hz
    · exact hQ.elim
  have hstep := familyError_add_constant_skew haK' (foFamily_isWeighted ht x r) hsub hH hσ hσ
    (ϑ := 0) (by rw [div_self hσ.ne', sub_self, abs_zero]) (by norm_num)
  have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) x r)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hR x r).2.1.measure_lt_top.ne
  rw [(foScaleWeight_hasSum ht r).tsum_eq, ← homogErrorS_eq_familyError hR haK' ht hσ,
    ← homogErrorS_eq_familyError hR (haK'.add_constant_skew hH) ht hσ,
    Real.sqrt_one, mul_zero, add_zero, one_mul] at hstep
  have hroot : Real.sqrt (5 : ℝ) ≤ 3 := (Real.sqrt_le_iff).2 (by norm_num)
  have h2 : Real.sqrt 5 * (1 + δ) ≤ 6 :=
    (mul_le_mul hroot (by linarith only [hδ] : 1 + δ ≤ 2)
      (by positivity : 0 ≤ 1 + δ) (by norm_num)).trans_eq (by norm_num)
  refine hstep.trans ?_
  have hP : (0 : ℝ) ≤ Real.sqrt 5 * (1 + δ) := by positivity
  have hu := mul_le_mul_of_nonneg_left hc hP
  have hv := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 256 * A * (E + B))
  have hw := mul_le_mul_of_nonneg_right hroot hδ₀
  change Real.sqrt 5 * (1 + δ) * homogErrorS (1 / 64) 1 x r aK σ + Real.sqrt 5 * δ ≤ _
  refine (add_le_add (hu.trans hv) hw).trans ?_
  calc
    6 * (256 * A * (E + B)) + 3 * δ = 6 * (256 * A) * (E + B) + 3 * δ := by ring
    _ ≤ 6 * (256 * A) * (E + B + δ) + 3 * (E + B + δ) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ₀) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hE hB)) (by norm_num))
    _ = _ := by ring

end QuenchedIntermittency.Separation
