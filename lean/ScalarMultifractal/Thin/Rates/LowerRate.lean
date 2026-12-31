module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import MatrixChaos.Frozen.exists_isSlBrownian
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.SigmaOne.Rate.Minimum
import ScalarMultifractal.Thin.Block.Parameters
import ScalarMultifractal.Thin.Rates.Logs
import ScalarMultifractal.Thin.Rates.Lower
import ScalarMultifractal.Thin.Rates.Slopes

/-! # The lower bounds for the three averages (Theorem 3.14, Step 3)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 3. The strength of the cells is `x₀ = (4q - 2)/(d + 2)`, whose
rate is `2q²/(d + 2)`; it is the maximal point of `q x - J(x)`, with value `A - q = 2q(q - 1)/(d + 2)`. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block ScalarMultifractal.SigmaOne.Rate
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The band around `x₀`: with `θ ≤ q/(d + 2)` and `θ ≤ v/32` the rate changes by less than `v/8`. -/
private theorem rate_band {D q v θ σ : ℝ} (hD : 0 < D) (hq : 0 < q) (hq1 : 2 * q < 1) (hθ : 0 < θ) (hθ1 : θ ≤ q / D)
    (hθ2 : θ ≤ v / 32) (hσ : σ = 4 * θ ∨ σ = -(4 * θ)) :
    D / 8 * ((4 * q - 2) / D + σ - -(2 / D)) ^ 2 < 2 * q ^ 2 / D + v / 8 := by
  rw [le_div_iff₀ hD] at hθ1
  have h1 : D / 8 * ((4 * q - 2) / D + σ - -(2 / D)) ^ 2 = 2 * q ^ 2 / D + q * σ + D / 8 * σ ^ 2 := by
    field_simp
    ring
  have h2 : D / 8 * σ ^ 2 = 2 * (θ * D) * θ := by
    obtain rfl | rfl := hσ <;> ring
  have h3 : q * σ ≤ 4 * q * θ := by
    obtain rfl | rfl := hσ <;> nlinarith only [mul_pos hq hθ]
  have h4 : 2 * (θ * D) * θ ≤ 2 * q * θ := by nlinarith only [mul_le_mul_of_nonneg_right hθ1 hθ.le]
  have h5 : q * θ < 1 / 2 * θ := mul_lt_mul_of_pos_right (by linarith only [hq1]) hθ
  rw [h1, h2]
  linarith only [h3, h4, h5, hθ2, hθ]

/-- The lower bounds for the family of slopes `S₀`, given the bands of the matrix chaos. -/
private theorem lower_of_slopes (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {s : Option {ξ : Vec d // vecNorm ξ = 1}} {S₀ : ι → Vec d} (hS : IsSlopes s S₀)
    {q v0 θ : ℝ} (hq : 0 < q) (hq1 : 2 * q < 1) (hv0 : 0 < v0) (hθ : 0 < θ)
    (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : ∀ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = (4 * q - 2) / ((d : ℝ) + 2) - 4 * θ ∨
          σ = (4 * q - 2) / ((d : ℝ) + 2) + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((2 * q ^ 2 / ((d : ℝ) + 2) + v0 / 2 / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B})
    {u₀ : ℝ} (hu₀ : 0 < u₀) : ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)) (hN' : -(N : ℤ) ≤ -2) (hp : 0 < 2 * q), H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 →
    let H := ((N : ℝ) - 2) * γ * Real.log 3
    M.P.toMeasure {ω | ¬ (
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - q - v0) * H)) ≤
        cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) (-(N : ℤ)) hN' ∧
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - v0) * H)) ≤ cellGradientAvg s (2 * q) hp N hN ω ∧
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - v0) * H)) ≤ cellIncrementAvg s (2 * q) hp N hN ω)} ≤
        ENNReal.ofReal u₀ := by
  obtain ⟨c, hc0, HL⟩ := exists_lower_averages ι d hd cstar hc hq hq1.le (J₀ := 2 * q ^ 2 / ((d : ℝ) + 2))
    (by positivity) (half_pos hv0) hθ Ω₀ P₀ G₀ hG₀ hband
  obtain ⟨γ₁, H₁, hγ₁, HL⟩ := HL u₀ hu₀
  obtain ⟨γ₂, hγ₂, HF⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hc
  refine ⟨min γ₁ γ₂, max H₁ (-Real.log c / (v0 / 2)), by positivity, ?_⟩
  intro γ M hγ hle hM hR μ hμ N hN hN' hp hH H
  have h := HL γ M hM hR (hle.trans (min_le_left _ _)) μ hμ N (by omega) ((le_max_left _ _).trans hH) S₀ hS.one_le
  refine le_trans (measure_mono_ae ?_) h
  have hexp (a : ℝ) : ENNReal.ofReal (Real.exp ((a - v0) * H)) ≤
      ENNReal.ofReal (c * Real.exp ((a - v0 / 2) * H)) := by
    have := exp_le_mul_exp (a := a - v0 / 2) hc0 (half_pos hv0) ((le_max_right _ _).trans hH)
    rw [sub_sub, add_halves] at this
    exact ENNReal.ofReal_le_ofReal this
  have hd0 : (d : ℝ) + 2 ≠ 0 := by positivity
  have e1 : q * ((4 * q - 2) / ((d : ℝ) + 2)) - (2 * q ^ 2 / ((d : ℝ) + 2) + v0 / 2) =
      growthExponent d (2 * q) - q - v0 / 2 := by
    rw [growthExponent]
    field_simp
    ring
  have e2 : q * ((4 * q - 2) / ((d : ℝ) + 2)) + q - (2 * q ^ 2 / ((d : ℝ) + 2) + v0 / 2) =
      growthExponent d (2 * q) - v0 / 2 := by linarith only [e1]
  filter_upwards [HF γ hγ (hle.trans (min_le_right _ _)) M hM hR μ hμ] with ω ⟨hA, _⟩ hbad hgood
  refine hbad ?_
  obtain ⟨h1, h2, h3⟩ := hgood
  rw [e1] at h1
  rw [e2] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.energy hA hq N hN']
    exact (hexp _).trans h1
  · rw [hS.grad rfl hp N hN ω]
    exact (hexp _).trans h2
  · exact ((hexp _).trans h3).trans (hS.incr_ge rfl hp N hN ω)

/-- **The lower bounds**, with probability at least `1 - u₀`. -/
theorem exists_lower_rates (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {q v0 : ℝ} (hq : 0 < q) (hq1 : 2 * q < 1) (hv0 : 0 < v0)
    {u₀ : ℝ} (hu₀ : 0 < u₀) : ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)) (hN' : -(N : ℤ) ≤ -2) (hp : 0 < 2 * q), H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 →
    let H := ((N : ℝ) - 2) * γ * Real.log 3
    M.P.toMeasure {ω | ¬ (
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - q - v0) * H)) ≤
        cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) (-(N : ℤ)) hN' ∧
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - v0) * H)) ≤ cellGradientAvg s (2 * q) hp N hN ω ∧
      ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - v0) * H)) ≤ cellIncrementAvg s (2 * q) hp N hN ω)} ≤
        ENNReal.ofReal u₀ := by
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian (d := d) hd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  obtain ⟨θ, hθ, hθ1, hθ2⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ q / ((d : ℝ) + 2) ∧ θ ≤ v0 / 2 / 32 :=
    ⟨min (q / ((d : ℝ) + 2)) (v0 / 2 / 32), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hp' := rate_band hD hq hq1 hθ hθ1 hθ2 (Or.inl rfl)
  have hm' := rate_band hD hq hq1 hθ hθ1 hθ2 (Or.inr rfl)
  rw [← sub_eq_add_neg] at hm'
  cases s with
  | some ξ =>
    exact lower_of_slopes Unit d hd cstar hc (isSlopes_some ξ) hq hq1 hv0 hθ Ω₀ P₀ G₀ hG₀
      (eventually_band_scalar hd hG₀ hθ (half_pos hv0) hm' hp') hu₀
  | none =>
    set xs : ℝ := -(2 / ((d : ℝ) + 2)) with hxs
    have h1 : -1 ≤ xs := by
      rw [hxs, neg_le_neg_iff, div_le_one hD]
      linarith only [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 : (4 * q - 2) / ((d : ℝ) + 2) = xs + 4 * (q / ((d : ℝ) + 2)) := by
      rw [hxs]
      field_simp
      ring
    have hx0 : xs ≤ (4 * q - 2) / ((d : ℝ) + 2) := by linarith only [h2, hθ, hθ1]
    have hxm : xs ≤ (4 * q - 2) / ((d : ℝ) + 2) - 4 * θ := by linarith only [h2, hθ, hθ1]
    have hxp : xs ≤ (4 * q - 2) / ((d : ℝ) + 2) + 4 * θ := by linarith only [hx0, hθ]
    have e0 : sigmaOneRate hd _ (h1.trans hx0) = 2 * q ^ 2 / ((d : ℝ) + 2) := by
      rw [sigmaOneRate_eq_quadratic hd _ hx0, h2, hxs]
      field_simp
      ring
    have hb := eventually_band_vector (ι := Fin d) hd hG₀ hθ (half_pos hv0) (h1.trans hx0) (h1.trans hxm)
      (h1.trans hxp) (by rwa [e0, sigmaOneRate_eq_quadratic hd _ hxm])
      (by rwa [e0, sigmaOneRate_eq_quadratic hd _ hxp])
    rw [e0] at hb
    exact lower_of_slopes (Fin d) d hd cstar hc isSlopes_none hq hq1 hv0 hθ Ω₀ P₀ G₀ hG₀ hb hu₀

end ScalarMultifractal.Thin.Rates
