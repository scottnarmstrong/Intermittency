module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Thin.Block.Tiles
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Rates.EnergyRate
import ScalarMultifractal.Thin.Rates.Enlarged

/-! # The averages of the moments of the energies of `Q` and of `9Q` (Theorem 3.14, Step 2)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Steps 1 and 2. For `a = 2q(1 - q)/(d + 2)` the average over the
cells `Q` of scale `-N` of `𝔼 (τ(Q)/|Q|)^q` is at most `C e^{-(a - η)H}`, and so is the average for the enlarged cells
`9Q`, which are covered by the cells of `□_{-1}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

private theorem cellDensityAvg_eq (m : Set (Vec d) → ℝ≥0∞) {q : ℝ} (hq : 0 < q) {k n n' : ℤ} (h : n ≤ k)
    (hn : n = n') : cellDensityAvg m q hq 0 k n h = (∑ y ∈ cellFin d n' k,
      (m (cube (latticePt n' y) n') / volume (cube (latticePt n' y) n')) ^ q) / ((cellFin d n' k).card : ℝ≥0∞) := by
  subst hn
  have hc : (cubeCells (d := d) 0 k n h).card = (cellFin d n k).card := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones, cellFin]
  rw [cellDensityAvg, hc, Cells.sum_cubeCells, cellFin]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show latticePt k (0 : Fin d → ℤ) = 0 by ext; simp [latticePt], zero_add]

/-- **The energies of `Q` and of `9Q`.** -/
theorem exists_energy_sums (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q η : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (hη : 0 < η) :
    ∃ C γ₀ H₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ N : ℕ, 4 ≤ N → H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 → ∀ n : ℤ, n = -(N : ℤ) ∨ n = 2 - (N : ℤ) →
      (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ∫⁻ ω, (energyCellMass none (μ ω) (cube (latticePt (-(N : ℤ)) y) n) /
        volume (cube (latticePt (-(N : ℤ)) y) n)) ^ q ∂M.P.toMeasure) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) ≤
        ENNReal.ofReal (C * Real.exp (-((2 * q * (1 - q) / ((d : ℝ) + 2) - η) *
          (((N : ℝ) - 2) * γ * Real.log 3)))) := by
  obtain ⟨γ₁, H₀, hγ₁, H₁⟩ := exists_energy_mean_le d hd cstar hc hq hq1 hη
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hc
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set a : ℝ := 2 * q * (1 - q) / ((d : ℝ) + 2) with ha
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (by linarith only [hq]) (by linarith only [hq1])) (by positivity)
  refine ⟨27 ^ d * Real.exp (η * Real.log 3), min (min γ₁ γ₂) 1, H₀, by positivity, by positivity, ?_⟩
  intro γ hγ hle M hM hR μ hμ N hN hH n hn
  have g1 : γ ≤ γ₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : γ ≤ γ₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : γ ≤ 1 := hle.trans (min_le_right _ _)
  set H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3 with hHdef
  have hmeas (y : Fin d → ℤ) (n : ℤ) : Measurable fun ω ↦ (energyCellMass none (μ ω)
      (cube (latticePt (-(N : ℤ)) y) n) / volume (cube (latticePt (-(N : ℤ)) y) n)) ^ q :=
    ((Pressure.Energy.measurable_energyCellMass hμ.2.1 none (measurableSet_cube _ _)).div_const _).pow_const _
  have hexp : 1 ≤ Real.exp (η * Real.log 3) := Real.one_le_exp (by positivity)
  rw [← lintegral_finsetSum _ fun y _ ↦ hmeas y n]
  obtain rfl | rfl := hn
  · have h := H₁ γ hγ g1 M hM hR μ hμ 2 (by norm_num) le_rfl (N - 2)
      (by rwa [Nat.cast_sub (by omega), Nat.cast_ofNat])
    simp only [fun ω ↦ cellDensityAvg_eq (energyCellMass none (μ ω)) hq (k := -2) (n := -(2 + ((N - 2 : ℕ) : ℤ)))
      (n' := -(N : ℤ)) (by omega) (by omega), div_eq_mul_inv] at h ⊢
    rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ fun y _ ↦ by
      simpa only [div_eq_mul_inv] using hmeas y (-(N : ℤ)))] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat, ← hHdef]
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    calc (1 : ℝ) = 1 * 1 := (one_mul _).symm
      _ ≤ _ := mul_le_mul (one_le_pow₀ (by norm_num)) hexp zero_le_one (by positivity)
  · have h := H₁ γ hγ g1 M hM hR μ hμ 1 le_rfl (by norm_num) (N - 1) (by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      refine hH.trans ?_
      rw [hHdef]
      gcongr
      norm_num)
    simp only [fun ω ↦ cellDensityAvg_eq (energyCellMass none (μ ω)) hq (k := -1) (n := -(1 + ((N - 1 : ℕ) : ℤ)))
      (n' := -(N : ℤ)) (by omega) (by omega)] at h
    set S : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ∑ y ∈ cellFin d (-(N : ℤ)) (-1),
      (energyCellMass none (μ ω) (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) /
        volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q with hS
    have hSm : Measurable S := Finset.measurable_fun_sum _ fun y _ ↦ hmeas y _
    have h1 : ∫⁻ ω, ∑ y ∈ cellFin d (-(N : ℤ)) (-2), (energyCellMass none (μ ω)
        (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) / volume (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) ^ q
          ∂M.P.toMeasure ≤ 9 ^ d * ∫⁻ ω, S ω ∂M.P.toMeasure := by
      rw [← lintegral_const_mul _ hSm]
      refine lintegral_mono_ae ?_
      filter_upwards [H₂ γ hγ g2 M hM hR μ hμ] with ω ⟨hA, hF⟩
      have h2 := sum_enlarged_le (hF none).2.1 hq hq1.le hN
      simpa only [energyMeasureOf_apply none hA (measurableSet_cube _ _)] using h2
    have hcard : ((cellFin d (-(N : ℤ)) (-1)).card : ℝ≥0∞) = 3 ^ d * ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) := by
      rw [card_cellFin d (by omega), card_cellFin d (by omega)]
      push_cast
      rw [← pow_add]
      congr 1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [show (-1 - -((4 + m : ℕ) : ℤ)).toNat = m + 3 by omega, show (-2 - -((4 + m : ℕ) : ℤ)).toNat = m + 2 by omega]
      ring
    have hc0 : ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_cellFin_pos d (by omega)).ne'
    have h3 : (∫⁻ ω, S ω ∂M.P.toMeasure) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) =
        3 ^ d * ∫⁻ ω, S ω / ((cellFin d (-(N : ℤ)) (-1)).card : ℝ≥0∞) ∂M.P.toMeasure := by
      simp only [div_eq_mul_inv]
      rw [lintegral_mul_const _ hSm, hcard, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inr hc0),
        mul_left_comm, ← mul_assoc (3 ^ d : ℝ≥0∞), ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul]
    calc _ ≤ (9 ^ d * ∫⁻ ω, S ω ∂M.P.toMeasure) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞) :=
          ENNReal.div_le_div_right h1 _
      _ = 27 ^ d * ∫⁻ ω, S ω / ((cellFin d (-(N : ℤ)) (-1)).card : ℝ≥0∞) ∂M.P.toMeasure := by
          rw [mul_div_assoc, h3, ← mul_assoc, ← mul_pow]
          norm_num
      _ ≤ 27 ^ d * ENNReal.ofReal (Real.exp (-((a - η) * (((N - 1 : ℕ) : ℝ) * γ * Real.log 3)))) :=
          mul_le_mul' le_rfl h
      _ = ENNReal.ofReal (27 ^ d * Real.exp (-((a - η) * (((N - 1 : ℕ) : ℝ) * γ * Real.log 3)))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc (27 ^ d : ℝ), ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          rw [Nat.cast_sub (by omega), Nat.cast_one, hHdef]
          have h4 : 0 ≤ a * (γ * Real.log 3) := by positivity
          have h5 : η * (γ * Real.log 3) ≤ η * Real.log 3 :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl3.le g3) hη.le
          linarith only [h4, h5]

end ScalarMultifractal.Thin.Rates
