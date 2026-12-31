module

public import AZCondensed.Slopes.BandRowA.Replacement
import AZCondensed.Fresh.Real.Binomial
import AZCondensed.Slopes.Conditional.Density
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The power moment and weighted Hölder estimate for a matrix replacement. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Slopes

/-- The order-three moment of the radial derivative majorant follows from the
binomial estimate, with the exponent (3(p-2)) in the weighted Hölder step. -/
theorem exists_band_row_radial_power_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ℝ), 2 ≤ p → ∀ X : Ω → ℝ, Measurable X → (∀ ω, 0 ≤ X ω) →
      (∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
        eLpNorm X (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt q / p)) →
      eLpNorm (fun ω ↦ (1 + X ω) ^ (p - 2)) 3 μ ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, H⟩ := Fresh.RealMoment.exists_integral_one_add_abs_rpow_le K
  refine ⟨C ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro Ω _ μ _ p hp X hm hX hmoment
  obtain ⟨hI, hbound⟩ := H μ p hp X fun q hq hqceil ↦ by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : 0 < (q : ℝ) := by linarith
    have hq4 : (q : ℝ) ≤ 4 * p := (Nat.cast_le.2 hqceil).trans
      ((Nat.ceil_lt_add_one (by linarith : 0 ≤ 3 * p)).le.trans (by linarith))
    have h := hmoment q hq1 hq4
    have hLp : MemLp X (ENNReal.ofReal (q : ℝ)) μ := h.trans_lt ENNReal.ofReal_lt_top
    have hn : ENNReal.ofReal (q : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
    refine ⟨?_, ?_⟩
    · simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le, Real.rpow_natCast] using
        hLp.integrable_norm_rpow hn ENNReal.ofReal_ne_top
    · have hLpRoot := lpNorm_eq_integral_norm_rpow_toReal (μ := μ) hn ENNReal.ofReal_ne_top
        hm.aestronglyMeasurable
      have hRoot := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rw [toReal_eLpNorm, hLpRoot] at hRoot
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le, Real.rpow_natCast, one_div,
        ENNReal.toReal_ofReal (show 0 ≤ K * Real.sqrt (q : ℝ) / p by positivity)]
        using hRoot
  let A (ω : Ω) : ℝ := (1 + X ω) ^ (p - 2)
  have hA (ω : Ω) : 0 ≤ A ω := Real.rpow_nonneg (add_nonneg zero_le_one (hX ω)) _
  have hmA : Measurable A := (hm.const_add 1).pow_const _
  have hE (ω : Ω) : ‖A ω‖ₑ ^ (3 : ℝ) ≤ ENNReal.ofReal ((1 + |X ω|) ^ (3 * p)) := by
    rw [Real.enorm_of_nonneg (hA ω), ENNReal.ofReal_rpow_of_nonneg (hA ω) (by norm_num : (0 : ℝ) ≤ 3)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [A]
    rw [← Real.rpow_mul (add_nonneg zero_le_one (hX ω)), abs_of_nonneg (hX ω)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hX ω]) (by ring_nf; linarith)
  have hIpos (ω : Ω) : 0 ≤ (1 + |X ω|) ^ (3 * p) := by positivity
  change eLpNorm A 3 μ ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hmA.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  exact (lintegral_mono hE).trans ((ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall hIpos)).symm.trans_le (ENNReal.ofReal_le_ofReal hbound))

/-- Weighted Hölder for the signed replacement average. The weighted second
moment may be infinite in the bound. A finite right-hand side gives
integrability of the measurable signed average. -/
theorem band_row_matrix_replacement_le {d : ℕ} [NeZero d] (M : ABKModel d)
    (n : ℤ) (e' : Vec d) (obs : Observation d n) (p : ℝ) (hp : 2 ≤ p)
    (z z' : Vec d) (m L c : ℤ) (hc : n + 2 ≤ c)
    (Q Θ : (ℤ → ShellField d) → Mat d)
    (B : ℝ)
    (hS : 0 < (observationMoment M n e' obs p c 0).toReal) :
    let μ := M.P.toMeasure
    let P := topFreshProduct M z z' m L c
    let Z := fun ω ↦ ENNReal.ofReal (observationTilt M n e' obs p z' c ω)
    let X := fun ω ↦ 1 + matrixOperatorNorm (P ω - 1) + matrixOperatorNorm (P ω - Q ω)
    let D := fun ω ↦ matrixOperatorNorm (P ω - Q ω)
    let T := fun ω ↦ matrixOperatorNorm (Θ ω)
    let S := (observationMoment M n e' obs p c 0).toReal
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) (fun y ↦
      let v := observationVector M n e' obs z' c y ω
      let a := topObservationA M n e' obs m L c z z' y ω
      let b := matVecMul (Q ω).transpose v
      vecDot (vecNorm a ^ (p - 2) • a - vecNorm b ^ (p - 2) • b) (matVecMul (Θ ω).transpose v))
    Measurable Z → (∫⁻ ω, Z ω ∂μ) = 1 →
    Measurable X → Measurable D → Measurable T → AEStronglyMeasurable F μ →
    IndepFun Z X μ → IndepFun Z D μ →
    eLpNorm (fun ω ↦ X ω ^ (p - 2)) 3 μ ≤ ENNReal.ofReal B →
    let W := ENNReal.ofReal (p * B) * (eLpNorm D 6 μ * eLpNorm T 2 (μ.withDensity Z))
    ENNReal.ofReal (|∫ ω, F ω ∂μ| / S) ≤ W ∧
      (W < ⊤ → Integrable F μ) := by
  intro μ P Z X D T S F hZm hZ hX hD hT hF hiX hiD hA W
  let A := fun ω ↦ X ω ^ (p - 2)
  have hnZ (ω : ℤ → ShellField d) : 0 ≤ observationTilt M n e' obs p z' c ω :=
    observationTilt_nonneg M n e' obs p z' c ω
  have hnA (ω : ℤ → ShellField d) : 0 ≤ A ω :=
    Real.rpow_nonneg (add_nonneg (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _))
      (matrixOperatorNorm_nonneg _)) _
  have hp0 : 0 ≤ p := by linarith
  have hdom (ω : ℤ → ShellField d) : ‖F ω / S‖ₑ ≤
      ENNReal.ofReal p * (Z ω * ‖A ω * D ω * T ω‖ₑ) := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (by
      exact mul_nonneg (mul_nonneg (hnA ω) (matrixOperatorNorm_nonneg _)) (matrixOperatorNorm_nonneg _)),
      abs_div, abs_of_nonneg hS.le]
    rw [← ENNReal.ofReal_mul (hnZ ω), ← ENNReal.ofReal_mul hp0]
    apply ENNReal.ofReal_le_ofReal
    exact (abs_band_row_replacement_le_tilt M n e' obs p hp z z' m L c hc ω (Q ω) (Θ ω)).trans_eq
      (by dsimp only [A, X, T, D, P]; ring)
  obtain ⟨H, Hfin⟩ := band_row_integral_of_weighted_dom hZm hZ (hX.pow_const _) hD hT
    (hiX.comp measurable_id (measurable_id.pow_const _)) hiD (ENNReal.ofReal p) hdom
  have hbound : ENNReal.ofReal p *
      (eLpNorm A 3 μ * eLpNorm D 6 μ * eLpNorm T 2 (μ.withDensity Z)) ≤ W := by
    calc
      _ ≤ ENNReal.ofReal p * (ENNReal.ofReal B * (eLpNorm D 6 μ * eLpNorm T 2 (μ.withDensity Z))) :=
        mul_le_mul' le_rfl (by rw [mul_assoc]; exact mul_le_mul' hA le_rfl)
      _ = W := by rw [← mul_assoc, ← ENNReal.ofReal_mul hp0]
  constructor
  · have H' := H.trans hbound
    rw [Real.enorm_eq_ofReal_abs, integral_div, abs_div, abs_of_pos hS] at H'
    exact H'
  · intro hfin
    have hFm : AEStronglyMeasurable (fun ω ↦ F ω / S) μ := by
      simpa only [div_eq_mul_inv] using hF.mul_const S⁻¹
    have hI := Hfin hFm (hbound.trans_lt hfin)
    have hS0 : S ≠ 0 := hS.ne'
    exact (hI.const_mul S).congr (.of_forall fun ω ↦ by
      change S * (F ω / S) = F ω
      rw [mul_div_cancel₀ _ hS0])

end AZCondensed.Slopes
