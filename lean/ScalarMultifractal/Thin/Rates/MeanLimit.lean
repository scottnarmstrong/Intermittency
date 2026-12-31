module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.cellGradientAvg
public import ScalarMultifractal.Frozen.Defs.cellIncrementAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Zero.Limits.Matrix
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Points.Similarity.Validity
import ScalarMultifractal.Pressure.Energy.Average
import ScalarMultifractal.Thin.Rates.EnergyRate
import ScalarMultifractal.Thin.Rates.Logs
import ScalarMultifractal.Thin.Rates.Slopes
import ScalarMultifractal.Thin.Rates.UpperMean

/-! # The rates of the means are at most the thin rates (Theorem 3.14, Steps 1 and 2)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Steps 1 and 2 (`09-thin.tex:216` and 218): at small `γ` and
large `H = (N - 2)γ log 3` the means are at most `e^{(A_d(2q) - q + η)H}` and `e^{(A_d(p) + η)H}`; the limits along
the sequences follow. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

namespace Thin.Rates

variable {d : ℕ}

/-- The slopes of the energy measure `s`. -/
private theorem exists_slopes [NeZero d] (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
    ∃ (ι : Type) (_ : Fintype ι) (S₀ : ι → Vec d), IsSlopes s S₀ ∧ Fintype.card ι ≤ d := by
  cases s with
  | none => exact ⟨Fin d, inferInstance, _, isSlopes_none, (Fintype.card_fin d).le⟩
  | some ξ => exact ⟨Unit, inferInstance, _, isSlopes_some ξ, by rw [Fintype.card_unit]; exact NeZero.pos d⟩

/-- **The mean of `E_N(q)`.** -/
theorem exists_energy_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q η : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (hη : 0 < η) :
    ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℕ) (hN : -(N : ℤ) ≤ -2), H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) (-(N : ℤ)) hN ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp ((growthExponent d (2 * q) - q + η) * (((N : ℝ) - 2) * γ * Real.log 3))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, H₀, hγ₁, H₁⟩ := exists_energy_mean_le d hd cstar hc hq hq1 hη
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hc
  refine ⟨min γ₁ γ₂, H₀, by positivity, fun γ hγ hle M hM hR μ hμ N hN hH s ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 2 + k := Nat.exists_eq_add_of_le (by omega)
  have hk : (((2 + k : ℕ) : ℝ) - 2) = k := by push_cast; ring
  rw [hk] at hH ⊢
  have h := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hR μ hμ 2 (by norm_num) le_rfl k hH
  have e : 2 * q * (1 - q) / ((d : ℝ) + 2) - η = -(growthExponent d (2 * q) - q + η) := by
    rw [growthExponent]
    field_simp
    ring
  rw [e, neg_mul, neg_neg] at h
  refine le_trans (lintegral_mono_ae ?_) h
  filter_upwards [H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hR μ hμ] with ω ⟨hA, _⟩
  have hle' (Q : Set (Vec d)) (hQ : MeasurableSet Q) : energyCellMass s (μ ω) Q ≤ energyCellMass none (μ ω) Q := by
    cases s with
    | none => exact le_rfl
    | some ξ => exact ENNReal.ofReal_le_ofReal (Zero.qizero_quad_bounds (hA Q hQ) ξ.2).2
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun Q hQ ↦ ENNReal.rpow_le_rpow
    (ENNReal.div_le_div_right (hle' Q (cubeCells_measurableSet _ _ _ _ Q hQ)) _) hq.le) _

/-- **The means of `G_N(p)` and `J_N(p)`.** -/
theorem exists_gradient_increment_rate (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2)
    {p η : ℝ} (hp : 0 < p) (hp1 : p < 1) (hη : 0 < η) :
    ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (N : ℕ) (hN : 2 ≤ (N : ℤ)), 4 ≤ N → H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
      let B := ENNReal.ofReal (Real.exp ((growthExponent d p + η) * (((N : ℝ) - 2) * γ * Real.log 3)))
      ∫⁻ ω, cellGradientAvg s p hp N hN ω ∂M.P.toMeasure ≤ B ∧
      ∫⁻ ω, cellIncrementAvg s p hp N hN ω ∂M.P.toMeasure ≤ B := by
  obtain ⟨C, γ₀, H₀, hC, hγ₀, h⟩ := exists_upper_means d hd cstar hc (q := p / 2) (half_pos hp)
    (by linarith only [hp1]) (half_pos hη)
  obtain ⟨H₁, h₁⟩ := exists_mul_exp_le (C := d * C) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hC) (half_pos hη)
  refine ⟨γ₀, max H₀ H₁, hγ₀, ?_⟩
  intro γ hγ hle M hM hR μ hμ N hN hN4 hH s B
  obtain ⟨ι, _, S₀, hS, hcard⟩ := exists_slopes s
  have hpq : p = 2 * (p / 2) := by ring
  obtain ⟨hg, hj⟩ := h γ hγ hle M hM hR μ hμ N hN4 ((le_max_left _ _).trans hH) ι S₀ hS.unit
  have e : p / 2 - 2 * (p / 2) * (1 - p / 2) / ((d : ℝ) + 2) + η / 2 = growthExponent d p + η / 2 := by
    rw [growthExponent]
    field_simp
    ring
  have hB := h₁ (growthExponent d p + η / 2) _ ((le_max_right _ _).trans hH)
  rw [add_assoc, add_halves] at hB
  rw [e, ← mul_assoc] at hg hj
  have hB' : (Fintype.card ι * C) * ENNReal.ofReal (Real.exp ((growthExponent d p + η / 2) *
      (((N : ℝ) - 2) * γ * Real.log 3))) ≤ B :=
    le_trans (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 hcard) le_rfl) le_rfl) hB
  constructor
  · simp only [hS.grad hpq hp N hN]
    exact hg.trans hB'
  · exact (lintegral_mono fun ω ↦ hS.incr_le hpq hp hp1.le N hN ω).trans (hj.trans hB')

end Thin.Rates

noncomputable section

open Thin.Rates

/-- Steps 1–2 of the proof of Theorem 3.14 (`09-thin.tex:216` and 218): along a sequence of laws with the same data,
intensities `γ_n → 0` and depths `N_n ≥ 2` with `H_n = (N_n − 2)γ_n log 3 → ∞`, for `μ = τ` or `μ = μ_ξ` (fixed unit
`ξ`): `limsup H⁻¹ log 𝔼 E_N(q′) ≤ A_d(2q′) − q′` for every `q′ ∈ (0, 1)`, and `limsup H⁻¹ log 𝔼 G_N(p) ≤ A_d(p)`,
`limsup H⁻¹ log 𝔼 J_N(p) ≤ A_d(p)` for every `p ∈ (0, 1)`. -/
theorem thin_rates_upper_mean (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ (γs : ℕ → ℝ) (Ms : ℕ → ABKModel d) (Ns : ℕ → ℕ)
      (μs : ℕ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hN : ∀ n, 2 ≤ Ns n),
      (∀ n, 0 < γs n) → (∀ n, IsShellModel (Ms n) (γs n) cstar) →
      (∀ n, IsRotationInvariant (Ms n)) → (∀ n, IsEnergyMeasure (Ms n) 0 (μs n)) →
      Tendsto γs atTop (𝓝 0) →
      let H : ℕ → ℝ := fun n ↦ ((Ns n : ℝ) - 2) * γs n * Real.log 3
      Tendsto H atTop atTop →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (∀ q' : ℝ, ∀ hq' : 0 < q', q' < 1 →
          let E : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
            cellDensityAvg (energyCellMass s (μs n ω)) q' hq' 0 (-2) (-(Ns n : ℤ))
              (by have := hN n; omega)
          (∀ᶠ n in atTop, AEMeasurable (E n) (Ms n).P.toMeasure ∧
            (∫⁻ ω, E n ω ∂(Ms n).P.toMeasure) < ⊤) ∧
          limsup (fun n ↦ ENNReal.log (∫⁻ ω, E n ω ∂(Ms n).P.toMeasure) *
              (((H n)⁻¹ : ℝ) : EReal)) atTop ≤ ((growthExponent d (2 * q') - q' : ℝ) : EReal)) ∧
        ∀ p : ℝ, ∀ hp : 0 < p, p < 1 →
          let G : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
            cellGradientAvg s p hp (Ns n) (by exact_mod_cast hN n) ω
          let J : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun n ω ↦
            cellIncrementAvg s p hp (Ns n) (by exact_mod_cast hN n) ω
          (∀ᶠ n in atTop, AEMeasurable (G n) (Ms n).P.toMeasure ∧ AEMeasurable (J n) (Ms n).P.toMeasure ∧
            (∫⁻ ω, G n ω ∂(Ms n).P.toMeasure) < ⊤ ∧ (∫⁻ ω, J n ω ∂(Ms n).P.toMeasure) < ⊤) ∧
          limsup (fun n ↦ ENNReal.log (∫⁻ ω, G n ω ∂(Ms n).P.toMeasure) *
              (((H n)⁻¹ : ℝ) : EReal)) atTop ≤ ((growthExponent d p : ℝ) : EReal) ∧
          limsup (fun n ↦ ENNReal.log (∫⁻ ω, J n ω ∂(Ms n).P.toMeasure) *
              (((H n)⁻¹ : ℝ) : EReal)) atTop ≤ ((growthExponent d p : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  -- the bounds do not depend on `κ`
  have _ := hκ
  intro γs Ms Ns μs hN hγ hM hR hμ hγ0 H hH s
  constructor
  · intro q' hq' hq1 E
    have hE (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, 0 < H n ∧ ∫⁻ ω, E n ω ∂(Ms n).P.toMeasure ≤
        ENNReal.ofReal (Real.exp ((growthExponent d (2 * q') - q' + η) * H n)) := by
      obtain ⟨γ₀, H₀, hγ₀, h⟩ := exists_energy_rate d hd cstar hcstar hq' hq1 hη
      filter_upwards [eventually_parameters hN hγ0 (fun _ ↦ rfl) hH hγ₀ H₀] with n ⟨h1, h2, h3, _⟩
      exact ⟨h3, h _ (hγ n) h1 _ (hM n) (hR n) _ (hμ n) (Ns n) _ h2 s⟩
    refine ⟨?_, limsup_rate_le fun η hη ↦ ?_⟩
    · filter_upwards [hE 1 one_pos] with n hn
      exact ⟨(Pressure.Energy.lintegral_cellDensityAvg (hμ n).2.1 (Ms n).P.toMeasure s hq' _ _).1.aemeasurable,
        hn.2.trans_lt ENNReal.ofReal_lt_top⟩
    · filter_upwards [hE η hη] with n hn
      exact (rate_le_iff hn.1).2 hn.2
  · intro p hp hp1 G J
    have hGJ (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, 0 < H n ∧
        ∫⁻ ω, G n ω ∂(Ms n).P.toMeasure ≤ ENNReal.ofReal (Real.exp ((growthExponent d p + η) * H n)) ∧
        ∫⁻ ω, J n ω ∂(Ms n).P.toMeasure ≤ ENNReal.ofReal (Real.exp ((growthExponent d p + η) * H n)) := by
      obtain ⟨γ₀, H₀, hγ₀, h⟩ := exists_gradient_increment_rate d hd cstar hcstar hp hp1 hη
      filter_upwards [eventually_parameters hN hγ0 (fun _ ↦ rfl) hH hγ₀ H₀] with n ⟨h1, h2, h3, h4⟩
      exact ⟨h3, h _ (hγ n) h1 _ (hM n) (hR n) _ (hμ n) (Ns n) _ h4 h2 s⟩
    obtain ⟨_, γ₁, -, hγ₁, hm⟩ := Points.exists_averages_valid d hd cstar hcstar
    refine ⟨?_, limsup_rate_le fun η hη ↦ ?_, limsup_rate_le fun η hη ↦ ?_⟩
    · filter_upwards [hGJ 1 one_pos, hγ0.eventually_le_const hγ₁] with n hn hn'
      obtain ⟨h1, h2⟩ := (hm _ (hγ n) hn' (Ms n) (hM n) (hR n) s p hp hp1.le).1 (Ns n) (by exact_mod_cast hN n)
      exact ⟨h1, h2, hn.2.1.trans_lt ENNReal.ofReal_lt_top, hn.2.2.trans_lt ENNReal.ofReal_lt_top⟩
    · filter_upwards [hGJ η hη] with n hn
      exact (rate_le_iff hn.1).2 hn.2.1
    · filter_upwards [hGJ η hη] with n hn
      exact (rate_le_iff hn.1).2 hn.2.2

end

end ScalarMultifractal
