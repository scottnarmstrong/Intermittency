module

public import MatrixChaos.Spectra.EndTilt.Weight
public import MatrixChaos.Spectra.EndAnnuli.Decoupling
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The fresh part of a weight at a point away from the root (`12-spectra.tex:179`)

For `j ≤ T` the ratio `w'_T(y) / w'_j(y)` of the weights of a second tilt `θ'` is the fresh part of
the weight at `y`. Its moments given the past are explicit, and under the bias `w_T(x)` at a root
`x` with `|x - y| ≥ e^{-l}` only the bands between `j` and `l` are charged. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ Ξ' : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The part `w_T(y) / w_j(y)` of the weight which is made by the bands from `j` on. -/
noncomputable abbrev freshRatio (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (j T : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rootWeight hd hE' hΞ θ T ω y / rootWeight hd hE' hΞ θ j ω y

theorem freshRatio_pos (hd : 2 ≤ d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) (j T : ℕ) (ω : Ω)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < freshRatio hd hE' hΞ θ j T ω y :=
  div_pos (variableTilt_pos hd _ θ _ T) (variableTilt_pos hd _ θ _ j)

theorem measurable_freshRatio_past (hk₀1 : k₀ 0 = 1) (hd : 2 ≤ d)
    (hE' : IsSmoothContVersion hX β E') (hΞm : Measurable Ξ)
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ) {j T : ℕ} (h : j ≤ T) :
    Measurable[(bandPast hX T).prod inferInstance]
      (Function.uncurry (freshRatio hd hE' hΞ θ j T)) :=
  (measurable_variableTilt_bandLengths_prod_past hk₀1 hE' hΞm hΞ hd _ θ T).div
    ((measurable_variableTilt_bandLengths_prod_past hk₀1 hE' hΞm hΞ hd _ θ j).mono
      (sup_le_sup (MeasurableSpace.comap_mono ((bandPast hX).mono h)) le_rfl) le_rfl)

/-- Moments of the fresh part, given the past at `j`. -/
theorem lintegral_past_mul_freshRatio_rpow (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (y : EuclideanSpace ℝ (Fin d)) {j l : ℕ} (hjl : j ≤ l)
    {g : Ω → ℝ≥0∞} (hg : Measurable[bandPast hX j] g) (q : ℝ) :
    ∫⁻ ω, g ω * ENNReal.ofReal (freshRatio hd hE' hΞ θ j l ω y ^ q) ∂P =
      ENNReal.ofReal (Real.exp ((q ^ 2 - q) * (tiltCost d hd (energyExponent d σS2 β) θ l -
        tiltCost d hd (energyExponent d σS2 β) θ j))) * ∫⁻ ω, g ω ∂P := by
  let c := Real.exp ((q ^ 2 - q) * (tiltCost d hd (energyExponent d σS2 β) θ l -
    tiltCost d hd (energyExponent d σS2 β) θ j))
  let W (n : ℕ) (ω : Ω) := rootWeight hd hE' hΞ (fun i => q • θ i) n ω y
  have hW (n : ℕ) (ω : Ω) : 0 < W n ω := variableTilt_pos hd _ _ _ n
  have hθ' (i : ℕ) : q • θ i ∈ sumZero d := by
    change ∑ a, q * θ i a = 0
    rw [← Finset.mul_sum, show ∑ a, θ i a = 0 from hθ i, mul_zero]
  have hq (ω : Ω) : freshRatio hd hE' hΞ θ j l ω y ^ q = c * (W l ω * (W j ω)⁻¹) := by
    have h (n : ℕ) : rootWeight hd hE' hΞ θ n ω y ^ q = W n ω *
        Real.exp ((q ^ 2 - q) * tiltCost d hd (energyExponent d σS2 β) θ n) :=
      variableTilt_rpow hd _ θ _ n q
    rw [freshRatio, Real.div_rpow (variableTilt_pos hd _ θ _ l).le (variableTilt_pos hd _ θ _ j).le,
      h, h, mul_div_mul_comm, ← Real.exp_sub, ← mul_sub, mul_comm, div_eq_mul_inv]
  have hm : Measurable[bandPast hX j] fun ω => ENNReal.ofReal (W j ω) :=
    (measurable_variableTilt (measurable_bandLengths (hk₀.apply_zero hd) hE' hΞ y) j).ennreal_ofReal
  calc
    _ = ∫⁻ ω, ENNReal.ofReal c * (ENNReal.ofReal (W l ω) *
        (g ω * (ENNReal.ofReal (W j ω))⁻¹)) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [hq, ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_mul (hW l ω).le,
        ENNReal.ofReal_inv_of_pos (hW j ω)]
      ring
    _ = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal (W j ω) *
        (g ω * (ENNReal.ofReal (W j ω))⁻¹) ∂P := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact congrArg _ (lintegral_rootWeight_mul_past hd hS hΩ hk₀ hβ hv hE' hΞ hθ' y hjl
        (hg.mul hm.inv))
    _ = _ := by
      congr 1
      refine lintegral_congr fun ω => ?_
      rw [mul_left_comm, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (hW j ω)).ne'
        ENNReal.ofReal_ne_top, mul_one]

/-- **Two-point moments** (`12-spectra.tex:179`). Between the depths `j` and `l` the bias at `x` and
the fresh part at `y` cost at most a constant factor in each band. -/
theorem lintegral_rootWeight_mul_freshRatio_rpow_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hΞ' : ∀ x, Ξ' x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ θ' : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) (hθ' : ∀ i, θ' i ∈ sumZero d) (x y : EuclideanSpace ℝ (Fin d))
    {j l : ℕ} (hjl : j ≤ l) (q : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (rootWeight hd hE' hΞ θ l ω x) *
        ENNReal.ofReal (freshRatio hd hE' hΞ' θ' j l ω y ^ q) ∂P ≤
      ENNReal.ofReal (Real.exp (
        (tiltCost d hd (energyExponent d σS2 β) θ l - tiltCost d hd (energyExponent d σS2 β) θ j) +
        (2 * q ^ 2 - q) * (tiltCost d hd (energyExponent d σS2 β) θ' l -
          tiltCost d hd (energyExponent d σS2 β) θ' j))) := by
  have hk0 := hk₀.apply_zero hd
  let w (n : ℕ) (ω : Ω) := ENNReal.ofReal (rootWeight hd hE' hΞ θ n ω x)
  have hwm : Measurable[bandPast hX j] (w j) :=
    (measurable_variableTilt (measurable_bandLengths hk0 hE' hΞ x) j).ennreal_ofReal
  have hw1 : ∫⁻ ω, w j ω ∂P = 1 := lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' hΞ hθ x j
  have hm {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) (θ : ℕ → Fin d → ℝ)
      (z : EuclideanSpace ℝ (Fin d)) : Measurable fun ω => freshRatio hd hE' hΞ θ j l ω z :=
    have h (n : ℕ) : Measurable fun ω => rootWeight hd hE' hΞ θ n ω z :=
      (measurable_variableTilt (measurable_bandLengths hk0 hE' hΞ z) n).mono
        ((bandPast hX).le n) le_rfl
    (h l).div (h j)
  let a (ω : Ω) := freshRatio hd hE' hΞ θ j l ω x
  let b (ω : Ω) := freshRatio hd hE' hΞ' θ' j l ω y
  have ha (ω : Ω) : 0 < a ω := freshRatio_pos hd hE' hΞ θ j l ω x
  have hb (ω : Ω) : 0 < b ω := freshRatio_pos hd hE' hΞ' θ' j l ω y
  have h2 (u : ℝ) (hu : 0 ≤ u) : ENNReal.ofReal u ^ (2 : ℝ) = ENNReal.ofReal (u ^ (2 : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg hu (by norm_num)
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (P.withDensity (w j)) Real.HolderConjugate.two_two
    (hm hΞ θ x).ennreal_ofReal.aemeasurable
    ((hm hΞ' θ' y).pow_const q).ennreal_ofReal.aemeasurable
  have hwj := hwm.mono ((bandPast hX).le j) le_rfl
  have hden {F : Ω → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ ω, F ω ∂P.withDensity (w j) = ∫⁻ ω, w j ω * F ω ∂P :=
    lintegral_withDensity_eq_lintegral_mul _ hwj hF
  rw [hden ((hm hΞ θ x).ennreal_ofReal.mul ((hm hΞ' θ' y).pow_const q).ennreal_ofReal),
    hden ((hm hΞ θ x).ennreal_ofReal.pow_const 2),
    hden (((hm hΞ' θ' y).pow_const q).ennreal_ofReal.pow_const 2)] at hcs
  refine (lintegral_congr fun ω => ?_).trans_le (hcs.trans_eq ?_)
  · have he : rootWeight hd hE' hΞ θ l ω x = rootWeight hd hE' hΞ θ j ω x * a ω :=
      (mul_div_cancel₀ _ (variableTilt_pos hd _ θ _ j).ne').symm
    rw [he, ENNReal.ofReal_mul (variableTilt_pos hd _ θ _ j).le, mul_assoc]
    rfl
  · have h₁ := lintegral_past_mul_freshRatio_rpow hd hS hΩ hk₀ hβ hv hE' hΞ hθ x hjl hwm 2
    have h₂ := lintegral_past_mul_freshRatio_rpow hd hS hΩ hk₀ hβ hv hE' hΞ' hθ' y hjl hwm (q * 2)
    have ea (ω : Ω) : ENNReal.ofReal (freshRatio hd hE' hΞ θ j l ω x) ^ (2 : ℝ) =
        ENNReal.ofReal (freshRatio hd hE' hΞ θ j l ω x ^ (2 : ℝ)) := h2 _ (ha ω).le
    have eb (ω : Ω) : ENNReal.ofReal (freshRatio hd hE' hΞ' θ' j l ω y ^ q) ^ (2 : ℝ) =
        ENNReal.ofReal (freshRatio hd hE' hΞ' θ' j l ω y ^ (q * 2)) := by
      rw [h2 _ (Real.rpow_nonneg (hb ω).le q), Real.rpow_mul (hb ω).le]
    simp only [ea, eb]
    rw [h₁, h₂, hw1, mul_one, mul_one, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring

end MatrixChaos.Spectra
