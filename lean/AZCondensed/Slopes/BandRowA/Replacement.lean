module

public import AZCondensed.Frozen.Defs.observationTilt
public import AZCondensed.Frozen.Defs.topObservationA
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import AZCondensed.Slopes.BandRowA.WeightedHolder
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Slopes.Real.RadialDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! The pointwise, observation-weighted part of the fresh matrix replacement estimate. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem norm_radial_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) (x y : E) :
    ‖‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y‖ ≤
      p * (‖x‖ + ‖x - y‖) ^ (p - 2) * ‖x - y‖ := by
  let R := ‖x‖ + ‖x - y‖
  have hx : x ∈ Metric.closedBall (0 : E) R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, R] using le_add_of_nonneg_right (norm_nonneg (x - y))
  have hy : y ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
      _ ≤ R := (norm_add_le _ _).trans_eq (norm_sub_rev y x ▸ rfl)
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun u : E ↦ ‖u‖ ^ (p - 2) • u)
    (C := p * R ^ (p - 2))
    (fun u _ ↦ (norm_fderiv_radial_rpow_smul_le hp u).1)
    (fun u hu ↦ by
      have huu : ‖u‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
      exact (norm_fderiv_radial_rpow_smul_le hp u).2.trans
        (mul_le_mul (by linarith only [hp]) (Real.rpow_le_rpow (norm_nonneg _) huu (sub_nonneg.mpr hp))
          (Real.rpow_nonneg (norm_nonneg _) _) (by linarith only [hp])))
    (convex_closedBall (0 : E) R) hy hx
  exact he

private theorem abs_radial_pair_sub_le [NeZero d] {p : ℝ} (hp : 2 ≤ p)
    (P Q Θ : Mat d) (v : Vec d) :
    let a := matVecMul P.transpose v
    let b := matVecMul Q.transpose v
    |vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b)
        (matVecMul Θ.transpose v)| ≤
      p * (1 + matrixOperatorNorm (P - 1) + matrixOperatorNorm (P - Q)) ^ (p - 2) *
        matrixOperatorNorm (P - Q) * matrixOperatorNorm Θ * vecNorm v ^ p := by
  intro a b
  let R := 1 + matrixOperatorNorm (P - 1) + matrixOperatorNorm (P - Q)
  let A := matrixOperatorNorm (P - Q)
  let B := matrixOperatorNorm Θ
  let t := vecNorm v
  have ht : 0 ≤ t := vecNorm_nonneg _
  have hA : 0 ≤ A := matrixOperatorNorm_nonneg _
  have hB : 0 ≤ B := matrixOperatorNorm_nonneg _
  have htrans (D : Mat d) : vecNorm (matVecMul D.transpose v) ≤ matrixOperatorNorm D * t := by
    have he : matrixOperatorNorm D.transpose = matrixOperatorNorm D := by
      rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
        show D.transpose = D.conjTranspose by ext i j; rfl, Matrix.l2_opNorm_conjTranspose]
    simpa only [he] using vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm D.transpose v
  have hsub : vecNorm (a - b) ≤ A * t := by
    change vecNorm (P.transpose.mulVec v - Q.transpose.mulVec v) ≤ _
    rw [← Matrix.sub_mulVec, ← Matrix.transpose_sub]
    exact htrans (P - Q)
  have hP : matrixOperatorNorm P ≤ 1 + matrixOperatorNorm (P - 1) := by
    simpa only [matrixOperatorNorm_one] using
      matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub P (1 : Mat d)
  have hR : vecNorm a + vecNorm (a - b) ≤ R * t := by
    rw [add_mul]
    exact add_le_add ((htrans P).trans (mul_le_mul_of_nonneg_right hP ht)) hsub
  have hpow : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hr := norm_radial_sub_le hp
    (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 b)
  change vecNorm (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) ≤
    p * (vecNorm a + vecNorm (a - b)) ^ (p - 2) * vecNorm (a - b) at hr
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hR0 : 0 ≤ R := add_nonneg
    (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)) hA
  have hpR := Real.rpow_nonneg (mul_nonneg hR0 ht) (p - 2)
  have hbound := hr.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
      hR hpow) hp0) hsub (vecNorm_nonneg _) (mul_nonneg hp0 hpR))
  calc
    _ ≤ vecNorm (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) *
          vecNorm (matVecMul Θ.transpose v) := abs_vecDot_le_vecNorm_mul_vecNorm _ _
    _ ≤ (p * (R * t) ^ (p - 2) * (A * t)) * (B * t) :=
      mul_le_mul hbound (htrans Θ) (vecNorm_nonneg _) (mul_nonneg (mul_nonneg hp0 hpR) (mul_nonneg hA ht))
    _ = _ := by
      rw [Real.mul_rpow hR0 ht,
        show t ^ p = t ^ (p - 2) * t ^ (2 : ℝ) by
          rw [← Real.rpow_add_of_nonneg ht hpow (by norm_num)]; congr 1; ring,
        Real.rpow_two]
      ring

/-- The domination by the fine observation weight in the matrix replacement
argument in the proof of Proposition 8.4. It applies pointwise to every replacement matrix. -/
theorem abs_band_row_replacement_le_tilt [NeZero d]
    (M : ABKModel d) (n : ℤ) (e' : Vec d) (obs : Observation d n)
    (p : ℝ) (hp : 2 ≤ p) (z z' : Vec d) (m L c : ℤ) (hc : n + 2 ≤ c)
    (ω : ℤ → ShellField d) (Q Θ : Mat d) :
    let P := topFreshProduct M z z' m L c ω
    let S := (observationMoment M n e' obs p c 0).toReal
    |latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      let b := matVecMul Q.transpose v
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b)
        (matVecMul Θ.transpose v))| / S ≤
      p * (1 + matrixOperatorNorm (P - 1) + matrixOperatorNorm (P - Q)) ^ (p - 2) *
        matrixOperatorNorm (P - Q) * matrixOperatorNorm Θ *
        observationTilt M n e' obs p z' c ω := by
  classical
  intro P S
  have hf : (cellIndex d n (c - 2)).Finite := Set.finite_of_ncard_ne_zero (by
    rw [Prelim.ncard_cellIndex (by omega : n ≤ c - 2)]
    positivity)
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hcard : (0 : ℝ) ≤ (cellIndex d n (c - 2)).ncard := Nat.cast_nonneg _
  unfold observationTilt latticeAverage
  dsimp only
  simp only [finsum_mem_eq_finite_toFinset_sum _ hf, abs_div, abs_of_nonneg hcard]
  rw [← mul_div_assoc, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hS
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  exact abs_radial_pair_sub_le hp P Q Θ _

/-- The signed expectation version of the weighted Hölder step in the proof of Proposition 8.4.
Finiteness of the right-hand side gives integrability for a measurable integrand. -/
theorem band_row_integral_of_weighted_dom {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (hmean : (∫⁻ ω, Z ω ∂μ) = 1)
    {A D T F : Ω → ℝ} (hA : Measurable A) (hD : Measurable D) (hT : Measurable T)
    (hiA : IndepFun Z A μ) (hiD : IndepFun Z D μ) (K : ℝ≥0∞)
    (hdom : ∀ ω, ‖F ω‖ₑ ≤ K * (Z ω * ‖A ω * D ω * T ω‖ₑ)) :
    let B := K * (eLpNorm A 3 μ * eLpNorm D 6 μ * eLpNorm T 2 (μ.withDensity Z))
    ‖∫ ω, F ω ∂μ‖ₑ ≤ B ∧ (AEStronglyMeasurable F μ → B < ⊤ → Integrable F μ) := by
  intro B
  have hm : Measurable (fun ω ↦ Z ω * ‖A ω * D ω * T ω‖ₑ) :=
    hZ.mul ((hA.mul hD).mul hT).enorm
  have hfin : (∫⁻ ω, ‖F ω‖ₑ ∂μ) ≤ B := calc
    _ ≤ _ := lintegral_mono hdom
    _ = _ := lintegral_const_mul K hm
    _ ≤ B := by
      dsimp only [B]
      gcongr
      exact lintegral_band_row_holder hZ hmean hA hD hT hiA hiD
  exact ⟨(enorm_integral_le_lintegral_enorm F).trans hfin,
    fun hF hB ↦ ⟨hF, hasFiniteIntegral_iff_enorm.2 (hfin.trans_lt hB)⟩⟩

end
end AZCondensed.Slopes
