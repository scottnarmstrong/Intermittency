module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import IntermittentField.Exponents.Second.Cell
import IntermittentField.Inviscid.Cells.Structure
import ScalarMultifractal.Pressure.Energy.Compare

/-!
# The mean gradient of one cell is bounded by its energy

The first bound of (e.pr.energy) in expectation, for one cell `Q` of `A_*` of scale `-N`, at zero viscosity
(`sections/06-pressure.tex:135-140`): for `q > 0` and a level `t ≥ 1` of the tail of the ellipticity variable,
`𝔼|𝔹_Q ξ|^{2q} ≤ (C 3^{γN} (1+t)^{12})^q 𝔼(ξ·𝕐_Q ξ)^q + (C 3^N)^{2q} C e^{-t}`. It is *The intermittent field*'s
one-cell bound at positive viscosity, passed to the limit `ν ↓ 0`.
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- **First bound of (e.pr.energy) for one cell, in expectation, at zero viscosity.** -/
theorem exists_cell_gradient_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ0 C : ℝ, 0 < γ0 ∧ 1 ≤ C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (ξ : {ξ : Vec d // vecNorm ξ = 1}) (N : ℤ), 2 ≤ N → ∀ y ∈ cellIndex d (-N) (-2),
      ∀ q t : ℝ, 0 < q → 1 ≤ t →
        ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω) ξ.1) ^ (2 * q))
            ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * (3 : ℝ) ^ (γ * N) * (1 + t) ^ 12) ^ q) *
            ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-N) y) (-N)) /
              volume (cube (latticePt (-N) y) (-N))) ^ q ∂M.P.toMeasure +
          ENNReal.ofReal ((C * (3 : ℝ) ^ N) ^ (2 * q) * (C * Real.exp (-t))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, γ1, hC1, h1, H1⟩ := extwo_tail d hd hcstar.1
  obtain ⟨γ2, Cf, h2, hCf, H2⟩ := extwo_cell_B d hd cstar hcstar
  obtain ⟨γ3, h3, H3⟩ := exists_energy_moment_compare d hd cstar hcstar
  obtain ⟨γ4, h4, H4⟩ := exists_gradient_moment_compare d hd cstar hcstar
  set C : ℝ := 1 + C1 + 2 * Cf + 32 * C1 ^ 2 with hC
  have hC1' : C1 ≤ C := by rw [hC]; nlinarith [sq_nonneg C1]
  have hCf' : 2 * Cf ≤ C := by rw [hC]; nlinarith [sq_nonneg C1]
  have hCs : 32 * C1 ^ 2 ≤ C := by rw [hC]; linarith
  refine ⟨min (min γ1 γ2) (min γ3 γ4), C, lt_min (lt_min h1 h2) (lt_min h3 h4),
    by rw [hC]; nlinarith [sq_nonneg C1], fun γ hγ hle M hM hrot μ hμ ξ N hN y hy q t hq ht ↦ ?_⟩
  have hγ1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hQ := ivcells_cell_subset (d := d) (n := -N) (by omega) hy
  obtain ⟨e3, he3, E3⟩ := H3 γ hγ hγ3 M hM hrot μ hμ ξ (latticePt (-N) y) (-N) hQ q hq
  obtain ⟨e4, he4, E4⟩ := H4 γ hγ hγ4 M hM hrot ξ.1 ξ.2 (-N) y hQ (2 * q) (by positivity)
  set K : ℝ := C1 * (1 + t) ^ 6 with hK
  set EY : ℝ≥0∞ := ∫⁻ ω, (energyCellMass (some ξ) (μ ω) (cube (latticePt (-N) y) (-N)) /
    volume (cube (latticePt (-N) y) (-N))) ^ q ∂M.P.toMeasure
  set A : ℝ≥0∞ := ENNReal.ofReal ((4 * (3 : ℝ) ^ (γ * N) * K ^ 2) ^ q) with hA
  set R : ℝ≥0∞ := ENNReal.ofReal ((Cf * (3 : ℝ) ^ N) ^ (2 * q)) * ENNReal.ofReal (C1 * Real.exp (-t)) with hR
  have h2q : (2 : ℝ≥0∞) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  have h2qq : (2 : ℝ≥0∞) ^ (2 * q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top
  have he : Tendsto (fun ν ↦ A * 2 ^ q * e3 ν + e4 ν) (comap Subtype.val (𝓝[>] 0)) (𝓝 0) := by
    have := (ENNReal.Tendsto.const_mul (a := A * 2 ^ q) he3
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2q))).add he4
    simpa using this
  refine (le_const_mul_of_tendsto_zero (b := A * 2 ^ q * EY + R) he h2qq
    (Eventually.of_forall fun ν ↦ (E4 ν).trans ?_)).trans ?_
  · let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
    have hb := H2 γ hγ hγ2 Mν hM hrot ξ.1 ξ.2 N hN y (by simpa using hy) K _
      (H1 γ Mν hM hrot hγ1 (latticePt (-N) y) (-N) (by omega) t ht) q hq.le
    refine mul_le_mul_right ((add_le_add_left hb _).trans ((add_le_add_left (add_le_add_left
      (mul_le_mul_right (E3 ν).2 _) _) _).trans_eq ?_)) _
    ring
  · have e2 (r : ℝ) (hr : 0 ≤ r) : (2 : ℝ≥0∞) ^ r = ENNReal.ofReal (2 ^ r) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg zero_le_two hr, ENNReal.ofReal_ofNat]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc]
      gcongr
      rw [hA, e2 _ hq.le, e2 _ (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_mul zero_le_two,
        ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hq.le)
      have e : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      rw [e, hK]
      calc 4 * (4 * (3 : ℝ) ^ (γ * N) * (C1 * (1 + t) ^ 6) ^ 2 * 2)
          = 32 * C1 ^ 2 * ((3 : ℝ) ^ (γ * N) * (1 + t) ^ 12) := by ring
        _ ≤ C * ((3 : ℝ) ^ (γ * N) * (1 + t) ^ 12) := by gcongr
        _ = _ := by ring
    · rw [hR, e2 _ (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      have h5 : 2 * (Cf * (3 : ℝ) ^ N) ≤ C * (3 : ℝ) ^ N := by
        rw [← mul_assoc]
        gcongr
      refine ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow (by positivity) h5 (by positivity)) ?_
        (by positivity) (by positivity))
      gcongr

end ScalarMultifractal.Pressure.Energy
