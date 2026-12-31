module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Dimension.Upper.Rate
import ScalarMultifractal.Frozen.cubeCells_measurableSet
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Envelope.Fractional
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Envelope.Rates

/-! # Upper rates of the energy at all orders in `(0, 1/2]` (Theorem 3.12, lower bound)

Source: `sections/09-thin.tex:170-172`. The fractional moments at the orders `i/(2m)` and Hölder's
inequality in the order give the upper rate `-a q(1 - q) + δγ` of `E_N(q)` at every `q ∈ (0, 1/2]`, for
almost every realization at all orders at once, and for the means. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

open Pressure.Almost (powerAvg)

/-- The rates at one order `q ∈ (0, 1)`. -/
private theorem exists_rates_at (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        upperLogRate (fun N ↦ ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2)
          (-((N : ℤ) + 2)) (by omega) ∂M.P.toMeasure) ≤
            ((2 * γ / ((d : ℝ) + 2) * q * (q - 1) + δ * γ : ℝ) : EReal) ∧
        ∀ᵐ ω ∂M.P.toMeasure, upperLogRate (fun N ↦ cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2)
          (-((N : ℤ) + 2)) (by omega)) ≤ ((2 * γ / ((d : ℝ) + 2) * q * (q - 1) + δ * γ : ℝ) : EReal) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, -, H⟩ := fractional_moments_thin d hd
  obtain ⟨_, -, H⟩ := H cstar hcstar
  obtain ⟨_, -, H⟩ := H κ hκ
  obtain ⟨_, -, -, _, -, -, -, γ1, h1, H⟩ := H q hq hq1 (min (1 / 8) δ) (by positivity)
    ((min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨γ2, h2, H2⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  obtain ⟨C1, -, H⟩ := H γ hγ (hle.trans (min_le_left _ _))
  obtain ⟨Hm, -, -, Hr, -⟩ := H M hM hrot μ hμ
  have hA := H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ
  set ε : ℝ := min (1 / 8) δ
  set a : ℝ := 2 * γ / ((d : ℝ) + 2)
  have hq' : 0 < 1 - q := by linarith
  have ha : 0 < a := by positivity
  have haγ : a ≤ γ := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hs : -((1 - ε) * a * q * (1 - q)) ≤ a * q * (q - 1) + δ * γ := by
    have h3 : ε * (a * (q * (1 - q))) ≤ δ * (γ * 1) := by
      have : q * (1 - q) ≤ 1 := by nlinarith
      gcongr
      exact min_le_right _ _
    linarith
  have hr (N : ℕ) := (Hr N).trans_eq (by
    rw [show -((1 - ε) * a * q * (1 - q) * ((N : ℝ) + 2)) =
      -((1 - ε) * a * q * (1 - q)) * (2 + (N : ℝ)) by ring])
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (EReal.coe_le_coe_iff.2 hs)
    have h4 := Dimension.Upper.limsup_log_mul_inv_le_of_forall_le hr
    simp only [add_comm (2 : ℝ)] at h4
    refine le_trans (limsup_le_limsup (.of_forall fun N ↦ Common.qicommon_logRate_mono
      (lintegral_mono_ae ?_) N)) h4
    filter_upwards [hA] with ω ⟨hA, _⟩ using cellDensityAvg_le_none s hA hq _ _ _ _
  · filter_upwards [hA, Dimension.Upper.ae_eventually_le_rpow_of_lintegral_le (fun N ↦ (Hm N).1) hr]
      with ω ⟨hA, _⟩ hω
    refine le_trans ?_ (EReal.coe_le_coe_iff.2 hs)
    refine Common.qicommon_limsup_logRate_le fun u hu ↦ (hω u hu).mono fun N hN ↦ ?_
    rw [add_comm (N : ℝ) 2]
    exact (cellDensityAvg_le_none s hA hq _ _ _ _).trans hN

/-- **The upper rates at all orders in `(0, 1/2]`.** -/
theorem exists_energy_upper_rates (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        (∀ (q : ℝ) (hq : 0 < q), q ≤ 1 / 2 →
          upperLogRate (fun N ↦ ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2)
            (-((N : ℤ) + 2)) (by omega) ∂M.P.toMeasure) ≤
              ((2 * γ / ((d : ℝ) + 2) * q * (q - 1) + δ * γ : ℝ) : EReal)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 / 2 →
          upperLogRate (fun N ↦ cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2)
            (-((N : ℤ) + 2)) (by omega)) ≤
              ((2 * γ / ((d : ℝ) + 2) * q * (q - 1) + δ * γ : ℝ) : EReal) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hgrid (i : ℕ) : ∃ γ0 : ℝ, 0 < γ0 ∧ (0 < i → i ≤ m → ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}, ∀ hq : 0 < (i : ℝ) / (2 * m),
        upperLogRate (fun N ↦ ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) ((i : ℝ) / (2 * m)) hq 0 (-2)
          (-((N : ℤ) + 2)) (by omega) ∂M.P.toMeasure) ≤ ((2 * γ / ((d : ℝ) + 2) * ((i : ℝ) / (2 * m)) *
            ((i : ℝ) / (2 * m) - 1) + δ / 2 * γ : ℝ) : EReal) ∧
        ∀ᵐ ω ∂M.P.toMeasure, upperLogRate (fun N ↦ cellDensityAvg (energyCellMass s (μ ω))
          ((i : ℝ) / (2 * m)) hq 0 (-2) (-((N : ℤ) + 2)) (by omega)) ≤ ((2 * γ / ((d : ℝ) + 2) *
            ((i : ℝ) / (2 * m)) * ((i : ℝ) / (2 * m) - 1) + δ / 2 * γ : ℝ) : EReal)) := by
    by_cases hi : 0 < i ∧ i ≤ m
    · have h1 : (0 : ℝ) < i := by exact_mod_cast hi.1
      have h2 : (i : ℝ) ≤ m := by exact_mod_cast hi.2
      obtain ⟨γ0, h0, H⟩ := exists_rates_at d hd cstar hcstar κ hκ (q := (i : ℝ) / (2 * m)) (by positivity)
        ((div_lt_one (by positivity)).2 (by linarith)) (half_pos hδ)
      exact ⟨γ0, h0, fun _ _ γ hγ hle M hM hrot μ hμ s _ ↦ H γ hγ hle M hM hrot μ hμ s⟩
    · exact ⟨1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
  choose g hg H using hgrid
  have hne : (Finset.range (m + 1)).Nonempty := ⟨0, by simp⟩
  refine ⟨(Finset.range (m + 1)).inf' hne g, (Finset.lt_inf'_iff _).2 fun i _ ↦ hg i,
    fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  set a : ℝ := 2 * γ / ((d : ℝ) + 2)
  have ha : 0 ≤ a := by positivity
  have haγ : a ≤ γ := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hle' (i : ℕ) (hi : i ≤ m) : γ ≤ g i :=
    hle.trans (Finset.inf'_le g (Finset.mem_range.2 (by omega)))
  -- the error of the interpolation
  have herr (q : ℝ) : a * q * (q - 1) + δ / 2 * γ + a / (16 * m ^ 2) ≤ a * q * (q - 1) + δ * γ := by
    have h1 : a / (16 * (m : ℝ) ^ 2) ≤ δ / 2 * γ := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 ≤ δ * m := by
        rw [div_lt_iff₀ hδ] at hm
        linarith
      have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have h4 : 1 ≤ δ * m * m := by nlinarith
      nlinarith
    linarith
  have hzero {A : ℕ → ℝ≥0∞} (hA : ∀ N, A N = 1) :
      upperLogRate A ≤ ((a * ((0 : ℕ) / (2 * m)) * ((0 : ℕ) / (2 * m) - 1) + δ / 2 * γ : ℝ) : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) (.of_forall fun N ↦ ?_)
    rw [hA, ENNReal.log_one, zero_mul]
    exact EReal.coe_nonneg.2 (by simp; positivity)
  let c (N : ℕ) : Finset (Set (Vec d)) := cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)
  let f (ω : ℤ → ShellField d) (Q : Set (Vec d)) : ℝ≥0∞ := energyCellMass s (μ ω) Q / volume Q
  have hf (N : ℕ) (Q) (hQ : Q ∈ c N) : Measurable fun ω ↦ f ω Q :=
    (Pressure.Energy.measurable_energyCellMass hμ.2.1 s (cubeCells_measurableSet _ _ _ _ Q hQ)).div_const _
  refine ⟨fun q hq hq2 ↦ ?_, ?_⟩
  · refine (upperLogRate_le_of_grid (A := fun N q ↦ ∫⁻ ω, powerAvg (c N) (f ω) q ∂M.P.toMeasure) ha hm1
      (fun N p r θ hp hr h0 h1 ↦ lintegral_powerAvg_holder (c N) (hf N) hp hr h0 h1)
      (fun i hi ↦ ?_) hq.le hq2).trans (EReal.coe_le_coe_iff.2 (herr q))
    rcases i.eq_zero_or_pos with rfl | hi0
    · refine hzero fun N ↦ ?_
      simp only [Nat.cast_zero, zero_div, powerAvg_zero (cubeCells_nonempty _ _ _ _), c,
        lintegral_const, measure_univ, mul_one]
    · have h1 : (0 : ℝ) < i := by exact_mod_cast hi0
      exact (H i hi0 hi γ hγ (hle' i hi) M hM hrot μ hμ s (by positivity)).1
  · have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ i : ℕ, i ≤ m → upperLogRate (fun N ↦ powerAvg (c N) (f ω)
        ((i : ℝ) / (2 * m))) ≤ ((a * ((i : ℝ) / (2 * m)) * ((i : ℝ) / (2 * m) - 1) + δ / 2 * γ : ℝ) :
          EReal) := by
      refine ae_all_iff.2 fun i ↦ ?_
      by_cases hi : i ≤ m
      · rcases i.eq_zero_or_pos with rfl | hi0
        · refine .of_forall fun ω _ ↦ hzero fun N ↦ ?_
          simp only [Nat.cast_zero, zero_div, powerAvg_zero (cubeCells_nonempty _ _ _ _), c]
        · have h1 : (0 : ℝ) < i := by exact_mod_cast hi0
          filter_upwards [(H i hi0 hi γ hγ (hle' i hi) M hM hrot μ hμ s (by positivity)).2] with ω hω _
          exact hω
      · exact .of_forall fun ω h ↦ absurd h hi
    filter_upwards [hall] with ω hω q hq hq2
    exact (upperLogRate_le_of_grid (A := fun N q ↦ powerAvg (c N) (f ω) q) ha hm1
      (fun N p r θ hp hr h0 h1 ↦ powerAvg_holder (c N) (f ω) hp hr h0 h1) hω hq.le hq2).trans
        (EReal.coe_le_coe_iff.2 (herr q))

end ScalarMultifractal.Thin.Envelope
