module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
import IntermittentField.Exponents.Dimension.Expect
import IntermittentField.Exponents.Dimension.Decay
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Frozen.exists_inviscidExponent
import IntermittentField.Frozen.dissipationMoment_exponent

/-! # Proof of `IntermittentField.dimension_energyMeasure` (Theorem 3.4(f))

`sections/08-exponents.tex:311-319`, from `isEnergyMeasure_properties`, `exists_inviscidExponent`
and `dissipationMoment_exponent`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField.Provider

noncomputable section

private theorem one_le_blockLength {κ γ : ℝ} (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) :
    1 ≤ blockLength κ γ := by
  have h1 : Real.logb 3 γ ≤ -1 := by
    have := Real.logb_le_logb_of_le (b := 3) (by norm_num) hγ hγ3
    simpa [Real.logb_inv, Real.logb_self_eq_one] using this
  have h2 : 1 ≤ |Real.logb 3 γ| := by
    have := neg_le_abs (Real.logb 3 γ); linarith
  have h3 : 0 < κ * |Real.logb 3 γ| := by positivity
  exact Int.ceil_pos.2 h3

private theorem delta_bound {d : ℕ} (hd : 2 ≤ d) {γ C1 h ξ : ℝ} (hγ : 0 < γ) (hC1 : 0 < C1) (hh : 1 ≤ h)
    (hξ : ξ ≤ γ * growthExponent d 4 * (1 + C1 / h)) :
    (d : ℝ) - 4 * γ / (d + 2) - 3 * C1 * γ / h ≤ d + 2 * γ - ξ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hA : growthExponent d 4 = 2 + 4 / (d + 2) := by
    unfold growthExponent; field_simp; ring
  have hA3 : 4 / ((d : ℝ) + 2) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  have hA0 : 0 ≤ 4 / ((d : ℝ) + 2) := by positivity
  have hq : 0 ≤ C1 / h := by positivity
  rw [hA] at hξ
  have e1 : 4 * γ / ((d : ℝ) + 2) = γ * (4 / (d + 2)) := by ring
  have e2 : 3 * C1 * γ / h = 3 * γ * (C1 / h) := by ring
  rw [e1, e2]
  have : γ * (2 + 4 / ((d : ℝ) + 2)) * (C1 / h) ≤ 3 * γ * (C1 / h) := by
    have : γ * (2 + 4 / ((d : ℝ) + 2)) ≤ 3 * γ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hq
  nlinarith

private theorem delta_pos {d : ℕ} (hd : 2 ≤ d) {γ C1 h δ : ℝ} (hγ : 0 < γ) (hC1 : 0 < C1)
    (hh : 1 ≤ h) (h4 : γ ≤ 1 / 3) (h5 : γ ≤ 1 / (1 + 3 * C1))
    (hle : (d : ℝ) - 4 * γ / (d + 2) - 3 * C1 * γ / h ≤ δ) : 0 < δ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have e1 : 4 * γ / ((d : ℝ) + 2) ≤ γ := by
    rw [div_le_iff₀ hpos]; nlinarith
  have e2 : 3 * C1 * γ / h ≤ 3 * C1 * γ := div_le_self (by positivity) hh
  have e3 : γ * (1 + 3 * C1) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at h5
  linarith

theorem dimension_energyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ ξ₄ : ℝ, Tendsto (fun k : ℕ ↦
        Real.logb 3 (inviscidStructureFn M e' 4 (k + 2) (by omega)).toReal / ((k : ℝ) + 2))
          atTop (𝓝 ξ₄) →
      let δ : ℝ := d + 2 * γ - ξ₄
      d - 4 * γ / (d + 2) - C * γ / blockLength κ γ ≤ δ ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        let τ : Measure (Vec d) := (SignedMeasure.totalVariation ((μ ω).mapRange
          (Matrix.traceAddMonoidHom (Fin d) ℝ) continuous_id.matrix_trace)).restrict
            (closure (cube 0 (-2)))
        (∀ x : Vec d, τ {x} = 0) ∧
        (∀ α : ℝ, 0 < α → α < δ →
          ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Book.Ch02.vecNorm (x - y)) ^ (-α) ∂τ ∂τ < ⊤) ∧
        ∀ E : Set (Vec d), MeasurableSet E → 0 < τ E → ENNReal.ofReal δ ≤ dimH E := by
  obtain ⟨C0, γA, hC0, hγA, hP'⟩ := IntermittentField.isEnergyMeasure_properties d hd cstar hcstar
  obtain ⟨γB1, crg1, C1, hγB1, hcrg1, hC1, hX'⟩ := IntermittentField.exists_inviscidExponent d hd cstar hcstar κ hκ
  obtain ⟨γB2, crg2, C2, hγB2, hcrg2, hC2, hD'⟩ := IntermittentField.dissipationMoment_exponent d hd cstar hcstar κ hκ
  refine ⟨min (min (min γB1 γB2) γA) (min (1 / 3) (1 / (1 + 3 * C1))), crg2, 3 * C1,
    ?_, hcrg2, by positivity, ?_⟩
  · exact lt_min (lt_min (lt_min hγB1 hγB2) hγA) (lt_min (by norm_num) (by positivity))
  · intro γ hγ hγle pstar
    simp only [le_min_iff] at hγle
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hγle
    have hh : (1 : ℝ) ≤ (blockLength κ γ : ℝ) := by
      exact_mod_cast one_le_blockLength hκ.1 hγ h4
    obtain ⟨hp4, Cp2, hD2⟩ := hD' γ hγ h2
    obtain ⟨hp4', Cp1, hX2⟩ := hX' γ hγ h1
    refine ⟨hp4, ?_⟩
    intro M hM hrot μ hμ e' he' ξ₄ hξ δ
    obtain ⟨ξ, hξ1, -, -, hbd, -⟩ := hX2 M hM hrot
    have hξeq : ξ 4 = ξ₄ := tendsto_nhds_unique (hξ1 e' he' 4 (by norm_num) hp4').1 hξ
    have hb : ξ₄ ≤ γ * growthExponent d 4 * (1 + C1 / (blockLength κ γ : ℝ)) := by
      rw [← hξeq]; exact (hbd 4 (by norm_num) hp4').2
    have hle := delta_bound hd hγ hC1 hh hb
    refine ⟨hle, ?_⟩
    have hδ : 0 < δ := delta_pos hd hγ hC1 hh h4 h5 hle
    obtain ⟨hmom, -, -⟩ := hD2 M hM hrot μ hμ e' he'
    obtain ⟨hpsd, hballs, -⟩ := hP' γ hγ h3 M hM hrot μ hμ
    have hfr : ∀ᵐ ω ∂M.P.toMeasure,
        μ ω (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0 ∧
        ∀ (n : ℕ) (z : Fin d → ℤ), z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) →
          μ ω (frontier (Metric.ball (latticePt (-((n : ℤ) + 2)) z)
            ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0 := by
      have h0 := (hballs 0 ((3 : ℝ) ^ (-2 : ℤ) / 2) (by positivity)
        Dimension.ball_zero_subset).2
      have h1 : ∀ (n : ℕ) (z : Fin d → ℤ), ∀ᵐ ω ∂M.P.toMeasure,
          z ∈ cellIndex d (-((n : ℤ) + 2)) (-2) →
          μ ω (frontier (Metric.ball (latticePt (-((n : ℤ) + 2)) z)
            ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0 := fun n z => by
        by_cases hz : z ∈ cellIndex d (-((n : ℤ) + 2)) (-2)
        · filter_upwards [(hballs _ _ (by positivity) (Dimension.ball_cell_subset hz)).2]
            with ω hω _ using hω
        · exact ae_of_all _ fun ω h => absurd h hz
      have h2 := ae_all_iff.2 fun n : ℕ => ae_all_iff.2 (h1 n)
      filter_upwards [h0, h2] with ω a b using ⟨a, b⟩
    have hq : (2 : ℝ) ≤ pstar / 2 := by linarith
    have hD0 := (hmom 2 (by norm_num) hq (((0 : ℕ) : ℤ) + 2) (by omega)).2.1
    have hmomn := fun n : ℕ => hmom 2 (by norm_num) hq ((n : ℤ) + 2) (by omega)
    have hDr : ∀ n : ℕ, 0 < (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal :=
      fun n => ENNReal.toReal_pos (hmomn n).1.ne' (hmomn n).2.1.ne
    have hbdn : ∀ n : ℕ, |Real.log (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal -
        Real.log (inviscidStructureFn M e' 4 ((n : ℤ) + 2) (by omega)).toReal +
        2 * γ * ((n : ℝ) + 2) * Real.log 3| ≤ Cp2 4 * Real.log ((n : ℝ) + 2 + 2) := by
      intro n
      have h := (hmomn n).2.2
      have e : (2 : ℝ) * 2 = 4 := by norm_num
      rw [e] at h
      push_cast at h
      have e2 : 2 * γ * ((n : ℝ) + 2) * Real.log 3 = γ * 2 * ((n : ℝ) + 2) * Real.log 3 := by ring
      rw [e2]; exact h
    have hsum : ∀ α : ℝ, 0 < α → α < δ →
        ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (3 ^ d *
          (ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
            dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega))) ≠ ⊤ := by
      intro α hα hαδ
      have hs := Dimension.decay_summable d (Cp := Cp2 4) (γ := γ) (ξ := ξ₄) hαδ
        (fun n : ℕ => (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal)
        (fun n : ℕ => (inviscidStructureFn M e' 4 ((n : ℤ) + 2) (by omega)).toReal)
        hDr hbdn hξ
      have key : ∀ n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (α * (n + 3))) * (3 ^ d *
          (ENNReal.ofReal ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
            dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega))) =
          ENNReal.ofReal ((3 : ℝ) ^ (α * ((n : ℝ) + 3)) * 3 ^ d *
            ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
              (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal) := by
        intro n
        have e : (3 : ℝ) ^ (α * ((n : ℝ) + 3)) * 3 ^ d * ((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
            (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal =
            (3 : ℝ) ^ (α * ((n : ℝ) + 3)) * (3 ^ d * (((d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) *
              (dissipationMoment M μ 2 ((n : ℤ) + 2) (by omega)).toReal)) := by ring
        have hB : (0 : ℝ) ≤ (d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹ := by positivity
        rw [e, ENNReal.ofReal_mul (p := (3 : ℝ) ^ (α * ((n : ℝ) + 3))) (by positivity),
          ENNReal.ofReal_mul (p := (3 : ℝ) ^ d) (by positivity),
          ENNReal.ofReal_mul (p := (d : ℝ) ^ 2 * ((3 : ℝ) ^ (n * d))⁻¹) hB,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_toReal (hmomn n).2.1.ne]
        norm_num
      simp only [key]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    exact Dimension.ae_conclusions hd M μ hμ hpsd hfr hδ hD0 hsum

end

end IntermittentField.Provider
