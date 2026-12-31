module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Block.Remainders.Columns
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Inviscid.PreA.EnergyMoments
import MatrixChaos.Spectra.Moments.Cells
import ScalarMultifractal.Pressure.Energy.Compare

/-!
# Moments of the energy density of one cube

For the energy measure of *The intermittent field*, Theorem 3.1(d), every moment of the density `ξ·𝕐_Q ξ` of a cube
`Q ⊆ D` is finite, uniformly in the unit vector `ξ`, and so is every moment of `tr 𝕐_Q`. This is the finiteness used
in Step 3 of the proof of Theorem 3.6(a) of *The multifractal structure* (`sections/06-pressure.tex:140`).
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- The moments of the density of one cube in one direction. -/
private theorem exists_direction_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ q : ℝ, 0 < q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (c : Vec d) (n : ℤ), cube c n ⊆ cube 0 0 →
        ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube c n) / volume (cube c n)) ^ q ∂M.P.toMeasure ≤
          2 ^ q * (ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ ^ q) * B) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exists_energy_moment_compare d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := ivpre_R_moments d cstar hcstar.1
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H2 γ hγ (hle.trans (min_le_right _ _)) (2 * q)
  refine ⟨B, hB, fun M hM hrot μ hμ ξ c n hQ ↦ ?_⟩
  obtain ⟨e, he, H⟩ := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ ξ c n hQ q hq
  refine le_const_mul_of_tendsto_zero he (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top)
    (Eventually.of_forall fun ν ↦ (H ν).1.trans ?_)
  gcongr
  refine le_trans ?_ (mul_le_mul_right (HB M hM hrot ν) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  have hR := ivpre_one_le_R M ν ω
  have hR0 : 0 ≤ ivpre_R M ν ω := zero_le_one.trans hR
  rw [ENNReal.ofReal_rpow_of_nonneg hR0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_mul hR0, Real.rpow_two, ← Real.mul_rpow (by positivity) (by positivity)]
  let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (equi_energy_nonneg Mν 0 n c ξ.1 hQ ω)
    (extwo_energy_le Mν ω ξ.2 hQ) hq.le)

/-- The mass of the trace is at most the sum of the masses in the coordinate directions. -/
private theorem energyCellMass_none_le (A : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)) :
    energyCellMass none A E ≤
      ∑ a : Fin d, energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩) A E := by
  have h : Matrix.trace (A E) = ∑ a : Fin d, vecDot (Pi.single a 1) (matVecMul (A E) (Pi.single a 1)) :=
    Finset.sum_congr rfl fun a _ ↦ by simp [vecDot, matVecMul, Pi.single_apply]
  change ENNReal.ofReal (Matrix.trace (A E)) ≤ _
  rw [h]
  exact Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ ↦ ENNReal.ofReal_add_le) _ _

/-- The power of the density of the trace is at most `d^q` times the sum of those of the coordinate directions. -/
theorem energyCellMass_none_div_rpow_le (A : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)) (v : ℝ≥0∞) {q : ℝ}
    (hq : 0 < q) : (energyCellMass none A E / v) ^ q ≤
      (d : ℝ≥0∞) ^ q * ∑ a : Fin d, (energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩) A E / v) ^ q := by
  have h := MatrixChaos.Spectra.sum_rpow_le_card_rpow_mul Finset.univ
    (fun a : Fin d ↦ energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩) A E / v) hq
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans ?_ h
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  gcongr
  exact energyCellMass_none_le _ _

/-- **Moments of the density of one cube.** For every order `q > 0` the moments of `ξ·𝕐_Q ξ`, `|ξ| = 1`, and of `tr 𝕐_Q`
are at most `B|Q|^{-q}`, for all cubes `Q ⊆ D`, with `B` depending on `d, c⋆, γ, q` only. -/
theorem exists_energyCellMass_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ q : ℝ, 0 < q → ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (s : Option {ξ : Vec d // vecNorm ξ = 1}) (c : Vec d) (n : ℤ), cube c n ⊆ cube 0 0 →
        ∫⁻ ω, (energyCellMass s (μ ω) (cube c n) / volume (cube c n)) ^ q ∂M.P.toMeasure ≤
          ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ ^ q) * B := by
  obtain ⟨γ0, h0, H⟩ := exists_direction_moment d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle q hq
  have hdq : (d : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top d)
  have h2q : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  refine ⟨(1 + (d : ℝ≥0∞) ^ q * d) * (2 ^ q * B), ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    (ENNReal.mul_ne_top hdq (ENNReal.natCast_ne_top d)).lt_top⟩) (ENNReal.mul_ne_top h2q hB.ne).lt_top,
    fun M hM hrot μ hμ s c n hQ ↦ ?_⟩
  have hdir := fun ξ ↦ HB M hM hrot μ hμ ξ c n hQ
  set V : ℝ≥0∞ := ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ ^ q)
  have e (x : ℝ≥0∞) : V * (x * (2 ^ q * B)) = x * (2 ^ q * (V * B)) := by ring
  rw [e]
  cases s with
  | some ξ => exact (hdir ξ).trans (le_mul_of_one_le_left' le_self_add)
  | none =>
    have hm (a : Fin d) : Measurable fun ω ↦ (energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩)
        (μ ω) (cube c n) / volume (cube c n)) ^ q :=
      ((measurable_energyCellMass hμ.2.1 _ (measurableSet_cube c n)).div_const _).pow_const _
    calc ∫⁻ ω, (energyCellMass none (μ ω) (cube c n) / volume (cube c n)) ^ q ∂M.P.toMeasure
        ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ q * ∑ a, (energyCellMass (some ⟨Pi.single a 1, bkrem_vecNorm_single a⟩)
            (μ ω) (cube c n) / volume (cube c n)) ^ q ∂M.P.toMeasure := by
          exact lintegral_mono fun ω ↦ energyCellMass_none_div_rpow_le _ _ _ hq
      _ ≤ (d : ℝ≥0∞) ^ q * ∑ _a : Fin d, 2 ^ q * (V * B) := by
          rw [lintegral_const_mul' _ _ hdq, lintegral_finsetSum _ fun a _ ↦ hm a]
          gcongr with a
          exact hdir _
      _ ≤ (1 + (d : ℝ≥0∞) ^ q * d) * (2 ^ q * (V * B)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          gcongr
          exact le_add_self

end ScalarMultifractal.Pressure.Energy
