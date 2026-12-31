module

public import SpontaneousStochasticity.Cellprob.MatrixFactorBound
import SpontaneousStochasticity.Cellprob.MomentAlgebra
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.ABKHomogenization.Size
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The uniform second moment of the normalized full matrix factor -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization MeasureTheory
open Algsuperdiff.Section3 Algsuperdiff.Section3.Observable CoarseObservables
open scoped ENNReal

private theorem comparator_uniform_size {gamma cstar : ℝ} (hg : 0 < gamma)
    (hc : 0 < cstar) (M : ℤ) (nu : {v : ℝ // 0 < v}) (hnu : nu.1 ≤ 1) (sigma : PositiveScalar)
    (hupper : sigma.1 / Real.sqrt (nu.1 ^ 2 + cstar * gamma⁻¹ *
      (3 : ℝ) ^ (2 * gamma * (M : ℝ))) ≤ 2)
    (hlower : (1 / 2) * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (M : ℝ)) ≤ sigma.1) :
    max sigma.1 sigma.1⁻¹ ≤
      2 * Real.sqrt (1 + cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (M : ℝ))) +
      ((1 / 2) * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (M : ℝ)))⁻¹ := by
  let L := (1 / 2 : ℝ) * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (M : ℝ))
  have hL : 0 < L :=
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (div_pos hc hg)))
      (Real.rpow_pos_of_pos (by norm_num) _)
  let a := cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (M : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hprof : 0 < Real.sqrt (nu.1 ^ 2 + a) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos nu.2 2) ha)
  have hlo : sigma.1⁻¹ ≤ L⁻¹ := inv_anti₀ hL hlower
  have hsq : nu.1 ^ 2 ≤ 1 := by nlinarith only [mul_nonneg nu.2.le (sub_nonneg.mpr hnu), hnu]
  have hhi : sigma.1 ≤ 2 * Real.sqrt (1 + a) :=
    ((div_le_iff₀ hprof).1 hupper).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hsq le_rfl)) (by norm_num))
  exact max_le (hhi.trans (le_add_of_nonneg_right (inv_nonneg.mpr hL.le)))
    (hlo.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))

private theorem lintegral_one_add_sq_sq {α : Type*} [MeasurableSpace α] {mu : Measure α}
    [IsProbabilityMeasure mu] {Y : α → ℝ≥0∞} (hY : Measurable Y)
    {q : ℝ} (hq : 4 ≤ q) {B : ℝ≥0∞} (hB : (∫⁻ j, Y j ^ q ∂mu) ≤ B) :
    (∫⁻ j, (1 + Y j ^ (2 : ℕ)) ^ (2 : ℕ) ∂mu) ≤ 4 * (1 + (1 + B)) := by
  have h4 := (cellprob_lintegral_rpow_le_add_higher (mu := mu) (f := Y) (by norm_num) hq).trans
    (add_le_add le_rfl hB)
  have hadd := cellprob_lintegral_add_rpow_le (mu := mu) (f := fun _ => 1)
    (g := fun j => Y j ^ (2 : ℕ)) measurable_const.aemeasurable
    (hY.pow_const (2 : ℕ)).aemeasurable (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two, one_pow, lintegral_const, measure_univ, mul_one] at hadd
  have hpow (j : α) : (Y j ^ (2 : ℕ)) ^ (2 : ℕ) = Y j ^ (4 : ℝ) := by
    rw [← pow_mul]
    norm_num [ENNReal.rpow_natCast]
  simp_rw [hpow] at hadd
  have htwo : (2 : ℝ≥0∞) ^ (2 : ℕ) = 4 := by norm_num
  rw [htwo] at hadd
  exact hadd.trans (mul_le_mul_right (add_le_add le_rfl h4) _)

/-- The normalized two-sign factor at each root has a second moment
uniform for positive viscosity at most one. -/
theorem cellMatrixFactor_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hgamma0Small : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0) (M : ℤ),
        ∃ B : ℝ≥0∞, B < ⊤ ∧
          ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P)
            (nu : {v : ℝ // 0 < v}), nu.1 ≤ 1 →
            (∫⁻ j : OmegaReg d gamma,
              cellMatrixNormalizedFactor ⟨hg, hsmall.trans hgamma0Small⟩ j (originCube d M) nu ^
                (2 : ℕ) ∂Measure.comap Subtype.val P.toMeasure) ≤ B := by
  obtain ⟨g₁, B₀, hg₁, hg₁', _, herror⟩ := cellprob_recenteredError_moment d cstar hcstar
  obtain ⟨g₂, hg₂, _, hsize⟩ := ABKHomogenization.effectiveDiffusivity_size d cstar hcstar
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁', ?_⟩
  intro gamma hg hsmall M
  let Q := originCube d M
  let S := 2 * Real.sqrt (1 + cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (M : ℝ))) +
    ((1 / 2) * Real.sqrt (cstar / gamma) * (3 : ℝ) ^ (gamma * (M : ℝ)))⁻¹
  let C := ENNReal.ofReal (2 * cubeScaleFactor Q ^ (1 / 2 : ℝ) * S /
    (1 - (3 : ℝ) ^ (-1 / 2 : ℝ)))
  let B := ENNReal.ofReal (B₀ * Real.sqrt gamma) ^ (8 * (d : ℝ))
  let D := 4 * (1 + (1 + B))
  have hB : B ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨C ^ (2 : ℕ) * (4 * (D + D)), lt_top_iff_ne_top.mpr ?_, ?_⟩
  · have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
    dsimp only [D]
    finiteness
  intro P hP nu hnu
  let mu := Measure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d) P.toMeasure
  let : IsProbabilityMeasure mu := cellprob_isProbabilityMeasure_regular P hP
  let hgt := hsmall.trans ((min_le_left g₁ g₂).trans hg₁')
  let A := cutoffABKModel P hP nu
  let sigma := Annealed.sigmaBar A M
  have hsize' := hsize gamma hg (hsmall.trans (min_le_right _ _)) P hP M nu
  have hS : max sigma.1 sigma.1⁻¹ ≤ S :=
    comparator_uniform_size hg hcstar M nu hnu sigma hsize'.1.2 hsize'.2.2.1
  let Y (j : OmegaReg d gamma) := ENNReal.ofReal
    (cellRecenteredError ⟨hg, hgt⟩ j Q nu (isotropicComparatorMatrix sigma))
  let W (j : OmegaReg d gamma) := 1 + Y j ^ (2 : ℕ)
  let neg := Gauge.negateOmegaReg (d := d) (gamma := gamma)
  have hneg : MeasurePreserving neg mu mu := cellprob_measurePreserving_negateOmegaReg P hP
  have hY : Measurable Y :=
    (measurable_cellRecenteredError ⟨hg, hgt⟩ Q nu (isotropicComparatorMatrix sigma)).ennreal_ofReal
  have hW : Measurable W := measurable_const.add (hY.pow_const (2 : ℕ))
  have hq : (4 : ℝ) ≤ 8 * (d : ℝ) := by
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    linarith
  have hy : (∫⁻ j, Y j ^ (8 * (d : ℝ)) ∂mu) ≤ B :=
    herror gamma hg (hsmall.trans (min_le_left _ _)) P hP nu M
  have hw : (∫⁻ j, W j ^ (2 : ℕ) ∂mu) ≤ D := lintegral_one_add_sq_sq hY hq hy
  have hw' : (∫⁻ j, W (neg j) ^ (2 : ℕ) ∂mu) ≤ D := by
    exact (hneg.lintegral_comp (hW.pow_const (2 : ℕ))).trans_le hw
  change (∫⁻ j, cellMatrixNormalizedFactor ⟨hg, hgt⟩ j Q nu ^ (2 : ℕ) ∂mu) ≤ _
  calc
    _ ≤ ∫⁻ j, (C * (W j + W (neg j))) ^ (2 : ℕ) ∂mu :=
      lintegral_mono fun j => pow_le_pow_left' (cellMatrixNormalizedFactor_le_recenteredErrors
        ⟨hg, hgt⟩ Q j nu sigma hS) _
    _ = C ^ (2 : ℕ) * ∫⁻ j, (W j + W (neg j)) ^ (2 : ℕ) ∂mu := by
      simp_rw [mul_pow]
      exact lintegral_const_mul'' _ ((hW.add (hW.comp hneg.measurable)).pow_const (2 : ℕ)).aemeasurable
    _ ≤ _ := by
      apply mul_le_mul_right _ _
      have h := cellprob_lintegral_add_rpow_le (mu := mu) (f := W) (g := W ∘ neg) hW.aemeasurable
        (hW.comp hneg.measurable).aemeasurable (p := 2) (by norm_num)
      simp only [ENNReal.rpow_two] at h
      have htwo : (2 : ℝ≥0∞) ^ (2 : ℕ) = 4 := by norm_num
      rw [htwo] at h
      exact h.trans (mul_le_mul_right (add_le_add hw hw') _)

end SpontaneousStochasticity.Cellprob
