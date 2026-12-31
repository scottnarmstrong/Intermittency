module

public import SpontaneousStochasticity.Cellprob.CostFactorMoment
public import SpontaneousStochasticity.Cellprob.MatrixFactorMoment
import SpontaneousStochasticity.Cellprob.DyadicGrowth
import SpontaneousStochasticity.Cellprob.FactorMeasurable
import SpontaneousStochasticity.Cellprob.MomentAlgebra

/-! # The matrix and cost moments on dyadic intervals -/

public section

namespace SpontaneousStochasticity.Cellprob

open Homogenization Homogenization.Book.Ch02 MeasureTheory Filter
open scoped ENNReal

private theorem eta_exponent {d : ℕ} {eta : ℝ} (heta : 0 < eta) :
    ∃ p : ℝ, 2 ≤ p ∧ (d : ℝ) < eta * p := by
  refine ⟨2 + (d : ℝ) / eta, ?_, ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) heta.le)
  · rw [mul_add, mul_div_cancel₀ _ heta.ne']
    linarith

private theorem lintegral_one_add_add_sq {α : Type*} [MeasurableSpace α] {mu : Measure α}
    [IsProbabilityMeasure mu] {F G : α → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {B C : ℝ≥0∞}
    (hB : (∫⁻ x, F x ^ (2 : ℕ) ∂mu) ≤ B) (hC : (∫⁻ x, G x ^ (2 : ℕ) ∂mu) ≤ C) :
    (∫⁻ x, (1 + F x + G x) ^ (2 : ℕ) ∂mu) ≤ 4 * (4 * (1 + B) + C) := by
  have h₁ := cellprob_lintegral_add_rpow_le (mu := mu) (f := fun _ => 1)
    measurable_const.aemeasurable hF.aemeasurable (p := 2) (by norm_num)
  have h1F : Measurable (fun x => 1 + F x) := measurable_const.add hF
  have h₂ := cellprob_lintegral_add_rpow_le (mu := mu) h1F.aemeasurable
    hG.aemeasurable (p := 2) (by norm_num)
  simp only [ENNReal.rpow_two, one_pow, lintegral_const, measure_univ, mul_one] at h₁ h₂
  have he : (2 : ℝ≥0∞) ^ (2 : ℕ) = 4 := by norm_num
  rw [he] at h₁ h₂
  exact h₂.trans (mul_le_mul_right (add_le_add (h₁.trans (mul_le_mul_right (add_le_add le_rfl hB) _)) hC) _)

private theorem dyadicFactor_le_mul {d : ℕ} {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (Q : Homogenization.TriadicCube d)
    (j : OmegaReg d gamma) (i : ℕ) :
    let b := ENNReal.ofReal ((1 + matrixNorm (cellGauge hg j Q)) ^ 2)
    cellDyadicFactor hg j Q i ≤ (2 * (d : ℝ≥0∞) ^ 2 * b) *
      (1 + cellMatrixNormalizedFactor hg j Q (cellDyadicViscosity i) +
        cellCostFactor hg j Q (cellDyadicViscosity i) (gamma / 4)) := by
  intro b
  have hb : 1 ≤ b := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hbtop : b ≠ ⊤ := ENNReal.ofReal_ne_top
  let A := cellMatrixFactor hg j Q (cellDyadicViscosity i)
  let C := cellCostFactor hg j Q (cellDyadicViscosity i) (gamma / 4)
  have he : b * (A / b) = A := by
    rw [div_eq_mul_inv, mul_left_comm, ENNReal.mul_inv_cancel (zero_lt_one.trans_le hb).ne' hbtop, mul_one]
  change (2 * (d : ℝ≥0∞) ^ 2) * (b + A + C) ≤
    (2 * (d : ℝ≥0∞) ^ 2 * b) * (1 + A / b + C)
  rw [mul_assoc (2 * (d : ℝ≥0∞) ^ 2), mul_add b, mul_add b, mul_one, he]
  exact mul_le_mul_right (add_le_add le_rfl (le_mul_of_one_le_left' hb)) _

/-- On each root, the moments give finite factors, bounded liminf,
quadratic growth, and the cost liminf at every positive rational increment. -/
theorem cellprob_ae_root_dyadic_bounds (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ (gamma0 : ℝ) (_hgamma0 : 0 < gamma0) (hgamma0Small : gamma0 ≤ 1 / 32),
      ∀ (gamma : ℝ) (hg : 0 < gamma) (hsmall : gamma ≤ gamma0)
        (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d gamma cstar P)
        (M : ℤ),
        let hγ := ⟨hg, hsmall.trans hgamma0Small⟩
        let Q := originCube d M
        ∀ᵐ j : OmegaReg d gamma ∂Measure.comap Subtype.val P.toMeasure,
          (∀ i, cellDyadicFactor hγ j Q i < ⊤) ∧
          liminf (cellDyadicFactor hγ j Q) atTop < ⊤ ∧
          (⨆ i : ℕ, cellDyadicFactor hγ j Q i / (1 + (i : ℝ≥0∞)) ^ (2 : ℕ)) < ⊤ ∧
          (∀ q : ℚ, 0 < q →
            liminf (fun i => cellCostFactor hγ j Q (cellDyadicViscosity i) q) atTop < ⊤) := by
  obtain ⟨g₁, hg₁, hg₁', hcost⟩ := cellCostFactor_moment d hd cstar hcstar
  obtain ⟨g₂, hg₂, _, hmat⟩ := cellMatrixFactor_moment d cstar hcstar
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁', ?_⟩
  intro gamma hg hsmall P hP M hγ Q
  let mu := Measure.comap (Subtype.val : OmegaReg d gamma → ShellSequence d) P.toMeasure
  let : IsProbabilityMeasure mu := cellprob_isProbabilityMeasure_regular P hP
  obtain ⟨B, hB, hBmat⟩ := hmat gamma hg (hsmall.trans (min_le_right _ _)) M
  have hcost' (eta : ℝ) (heta : 0 < eta) :
      ∃ (p : ℝ) (C : ℝ≥0∞), 2 ≤ p ∧ C < ⊤ ∧
        ∀ i, (∫⁻ j, cellCostFactor hγ j Q (cellDyadicViscosity i) eta ^ p ∂mu) ≤ C := by
    obtain ⟨p, hp, hdη⟩ := eta_exponent (d := d) heta
    obtain ⟨C, hC, hc⟩ := hcost gamma hg (hsmall.trans (min_le_left _ _)) p
      ((by norm_num : (1 : ℝ) ≤ 2).trans hp)
    let T := ∑' n : ℕ, ENNReal.ofReal
      ((3 : ℝ) ^ (d * n : ℕ) * (cubeScaleFactor Q / (3 : ℝ) ^ n) ^ (eta * p))
    have hT : T < ⊤ := cellCost_weightedDepth_tsum_lt_top Q hdη
    refine ⟨p, 1 + C * T, hp, ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top hC hT⟩, ?_⟩
    exact fun i => hc P hP Q (cellDyadicViscosity i) eta hdη
  have hrat (q : ℚ) : ∀ᵐ j ∂mu, 0 < q →
      liminf (fun i => cellCostFactor hγ j Q (cellDyadicViscosity i) q) atTop < ⊤ := by
    by_cases hq : 0 < q
    · obtain ⟨p, C, hp, hC, hbound⟩ := hcost' q (by exact_mod_cast hq)
      filter_upwards [cellprob_ae_liminf_lt_top_of_moment mu
        (fun i => measurable_cellCostFactor hγ Q (cellDyadicViscosity i) q)
        ((by norm_num : (0 : ℝ) < 2).trans_le hp) hC hbound] with j hj
      exact fun _ => hj
    · exact Filter.Eventually.of_forall fun _ h => (hq h).elim
  obtain ⟨p, C, hp, hC, hcostGamma⟩ := hcost' (gamma / 4) (by positivity)
  let F (i : ℕ) (j : OmegaReg d gamma) := cellMatrixNormalizedFactor hγ j Q (cellDyadicViscosity i)
  let G (i : ℕ) (j : OmegaReg d gamma) := cellCostFactor hγ j Q (cellDyadicViscosity i) (gamma / 4)
  have hF (i : ℕ) : Measurable (F i) := measurable_cellMatrixNormalizedFactor hγ Q _
  have hG (i : ℕ) : Measurable (G i) := measurable_cellCostFactor hγ Q _ _
  have hB' (i : ℕ) : (∫⁻ j, F i j ^ (2 : ℕ) ∂mu) ≤ B := by
    apply hBmat P hP (cellDyadicViscosity i)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hC' (i : ℕ) : (∫⁻ j, G i j ^ (2 : ℕ) ∂mu) ≤ 1 + C := by
    simpa only [ENNReal.rpow_two] using
      (cellprob_lintegral_rpow_le_add_higher (mu := mu) (f := G i) (by norm_num) hp).trans
        (add_le_add le_rfl (hcostGamma i))
  let a (j : OmegaReg d gamma) := 2 * (d : ℝ≥0∞) ^ 2 *
    ENNReal.ofReal ((1 + matrixNorm (cellGauge hγ j Q)) ^ 2)
  have ha (j : OmegaReg d gamma) : a j < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    dsimp only [a]
    finiteness
  have hconst : 4 * (4 * (1 + B) + (1 + C)) < (⊤ : ℝ≥0∞) := by
    apply lt_top_iff_ne_top.mpr
    have := hB.ne
    have := hC.ne
    finiteness
  have hbound := cellprob_ae_dyadic_growth mu (fun i => (measurable_const.add (hF i)).add (hG i))
    ha (fun i j => dyadicFactor_le_mul hγ Q j i) hconst
    (fun i => lintegral_one_add_add_sq (hF i) (hG i) (hB' i) (hC' i))
  filter_upwards [hbound, ae_all_iff.2 hrat] with j hj hq
  exact ⟨hj.1, hj.2.1, hj.2.2, hq⟩

end SpontaneousStochasticity.Cellprob
