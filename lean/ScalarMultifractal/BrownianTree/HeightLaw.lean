module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.frobNorm
import Mathlib.Analysis.Complex.ExponentialBounds
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.integral_frobNorm_rpow_brownianSL_le
import ScalarMultifractal.BrownianTree.SmallBall

/-! # The law at height one (Lemma 11.3, the limit)

Source: `sections/11-increments.tex:70-73`. There are `δ₀ ∈ (0, 1/8]` and `C₂ ≥ 10` depending only on `d` with
`E[g(F₁)] ≥ 0.98` for the continuous test function `g` of the event `|B|_F ≤ C₂`, `|f · Bζ| ≥ 7δ₀/2`,
uniformly in the unit vectors `f, ζ`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ}

/-- The continuous cutoff: `0` on `(-∞, 0]`, `1` on `[1, ∞)`. -/
private noncomputable def ramp (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

private theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private theorem ramp_of_one_le {x : ℝ} (h : 1 ≤ x) : ramp x = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

private theorem pos_of_ramp_pos {x : ℝ} (h : 0 < ramp x) : 0 < x := by
  by_contra! hx
  rw [ramp, max_eq_left ((min_le_right _ _).trans hx)] at h
  exact h.false

/-- The test function of the source: `1` if `|B|_F ≤ C/2` and `|f · Bζ| ≥ 4δ`, and `0` unless `|B|_F < C` and
`|f · Bζ| > 7δ/2`. -/
noncomputable def heightTest (δ C : ℝ) (f ζ : Fin d → ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ramp (2 - 2 * frobNorm B / C) * ramp (2 * |f ⬝ᵥ (B *ᵥ ζ)| / δ - 7)

theorem continuous_heightTest (δ C : ℝ) (f ζ : Fin d → ℝ) :
    Continuous (heightTest δ C f ζ) := by
  have h1 : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ frobNorm B := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := d) zero_le_one
  have h2 : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ |f ⬝ᵥ (B *ᵥ ζ)| :=
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).abs
  exact (continuous_ramp.comp (continuous_const.sub ((h1.const_mul 2).div_const C))).mul
    (continuous_ramp.comp (((h2.const_mul 2).div_const δ).sub continuous_const))

theorem heightTest_mem (δ C : ℝ) (f ζ : Fin d → ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ heightTest δ C f ζ B ∧ heightTest δ C f ζ B ≤ 1 :=
  ⟨mul_nonneg (ramp_nonneg _) (ramp_nonneg _),
    (mul_le_of_le_one_right (ramp_nonneg _) (ramp_le_one _)).trans (ramp_le_one _)⟩

theorem heightTest_eq_one {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {f ζ : Fin d → ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} (h1 : frobNorm B ≤ C / 2) (h2 : 4 * δ ≤ |f ⬝ᵥ (B *ᵥ ζ)|) :
    heightTest δ C f ζ B = 1 := by
  have h3 : 2 * frobNorm B / C ≤ 1 := (div_le_one hC).2 (by linarith)
  have h4 : 8 ≤ 2 * |f ⬝ᵥ (B *ᵥ ζ)| / δ := (le_div_iff₀ hδ).2 (by linarith)
  rw [heightTest, ramp_of_one_le (by linarith), ramp_of_one_le (by linarith), one_mul]

theorem of_heightTest_ne_zero {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) {f ζ : Fin d → ℝ}
    {B : Matrix (Fin d) (Fin d) ℝ} (h : heightTest δ C f ζ B ≠ 0) :
    frobNorm B ≤ C ∧ 7 / 2 * δ ≤ |f ⬝ᵥ (B *ᵥ ζ)| := by
  have h1 := pos_of_ramp_pos ((ramp_nonneg _).lt_of_ne' (left_ne_zero_of_mul h))
  have h2 := pos_of_ramp_pos ((ramp_nonneg _).lt_of_ne' (right_ne_zero_of_mul h))
  have h3 := (div_lt_iff₀ hC).1 (sub_pos.1 h1)
  have h4 := (lt_div_iff₀ hδ).1 (sub_pos.1 h2)
  exact ⟨by linarith, by linarith⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- `P[|F₁|_F > 5 + 20 d] ≤ 1/100`. -/
private theorem measure_frobNorm_gt_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    P.real {ω | (5 + 20 * (d : ℝ)) ^ 2 ≤ frobNorm (brownianSL hG 1 ω) ^ 2} ≤ 1 / 100 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hi, hI⟩ := integral_frobNorm_rpow_brownianSL_le hd hG (q := 2) le_rfl 1
  simp only [Real.rpow_two, NNReal.coe_one] at hi hI
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (.of_forall fun ω ↦ sq_nonneg (frobNorm (brownianSL hG 1 ω))) hi ((5 + 20 * (d : ℝ)) ^ 2)
  refine le_of_mul_le_mul_left (hm.trans (hI.trans ?_)) (by positivity : 0 < (5 + 20 * (d : ℝ)) ^ 2)
  have he : Real.exp (2 * (2 - 1) * 1 / 2) ≤ 3 := by
    rw [show (2 * (2 - 1) * 1 / 2 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  rw [show (2 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  nlinarith only [hd']

/-- The limit in Lemma 11.3: `E[g(F₁)] ≥ 0.98`, with `δ₀` and `C₂` uniform in the unit vectors. -/
theorem exists_integral_heightTest_ge (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 10 ≤ C ∧ ∀ f ζ : Fin d → ℝ, f ⬝ᵥ f = 1 → ζ ⬝ᵥ ζ = 1 →
      98 / 100 ≤ ∫ ω, heightTest δ C f ζ (brownianSL hG 1 ω) ∂P := by
  obtain ⟨ρ, hρ, Hρ⟩ := exists_measure_dotProduct_brownianSL_one_le hd hG
    (η := 1 / 100) (by norm_num)
  have hδ0 : 0 < min (1 / 8) (ρ / 4) := by positivity
  have hC0 : 0 < 10 + 40 * (d : ℝ) := by positivity
  refine ⟨min (1 / 8) (ρ / 4), 10 + 40 * d, hδ0, min_le_left _ _,
    le_add_of_nonneg_right (by positivity), fun f ζ hf hζ ↦ ?_⟩
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hF := (brownianSL hG 1).measurable
  let S₁ : Set Ω := {ω | (5 + 20 * (d : ℝ)) ^ 2 ≤ frobNorm (brownianSL hG 1 ω) ^ 2}
  let S₂ : Set Ω := {ω | |f ⬝ᵥ (brownianSL hG 1 ω *ᵥ ζ)| ≤ ρ}
  have h1 : P.real S₁ ≤ 1 / 100 := measure_frobNorm_gt_le hd hG
  have h2 : P.real S₂ ≤ 1 / 100 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (Hρ f ζ hf hζ)
  have hfr : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ frobNorm B ^ 2 := by
    simpa only [Real.rpow_two] using continuous_frobNorm_rpow (d := d) zero_le_two
  have hdot : Continuous fun B : Matrix (Fin d) (Fin d) ℝ ↦ |f ⬝ᵥ (B *ᵥ ζ)| :=
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).abs
  have hS : MeasurableSet (S₁ ∪ S₂) := (hF (isClosed_le continuous_const hfr).measurableSet).union
    (hF (isClosed_le hdot continuous_const).measurableSet)
  have htest : Integrable (fun ω ↦ heightTest (min (1 / 8) (ρ / 4)) (10 + 40 * (d : ℝ)) f ζ
      (brownianSL hG 1 ω)) P :=
    Integrable.of_bound ((continuous_heightTest _ _ f ζ).measurable.comp hF).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (heightTest_mem _ _ _ _ _).1]
        exact (heightTest_mem _ _ _ _ _).2)
  have hle : P.real (S₁ ∪ S₂)ᶜ ≤ ∫ ω, heightTest (min (1 / 8) (ρ / 4)) (10 + 40 * (d : ℝ)) f ζ
      (brownianSL hG 1 ω) ∂P := by
    rw [← integral_indicator_one hS.compl]
    refine integral_mono ((integrable_const 1).indicator hS.compl) htest
      (Set.indicator_le' (fun ω hω ↦ ?_) fun ω _ ↦ (heightTest_mem _ _ _ _ _).1)
    have hω' := not_or.1 hω
    refine (heightTest_eq_one hδ0 hC0 ?_ ?_).ge
    · have h0 : frobNorm (brownianSL hG 1 ω) ^ 2 < (5 + 20 * (d : ℝ)) ^ 2 := not_le.1 hω'.1
      have h := lt_of_pow_lt_pow_left₀ 2 (by positivity) h0
      linarith
    · have h : ρ < |f ⬝ᵥ (brownianSL hG 1 ω *ᵥ ζ)| := not_le.1 hω'.2
      linarith [min_le_right (1 / 8) (ρ / 4)]
  have h3 := measureReal_union_le (μ := P) S₁ S₂
  rw [probReal_compl_eq_one_sub hS] at hle
  linarith

end ScalarMultifractal.BrownianTree
