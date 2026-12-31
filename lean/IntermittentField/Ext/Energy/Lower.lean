module

public import IntermittentField.Exponents.Second.Energy
import IntermittentField.Ext.Energy.Trace
import IntermittentField.Frozen.integral_cubeMatrix_eq_meanFactor
import IntermittentField.Propagation.Step.Rows
import IntermittentField.Equipartition.EnergyMean
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-!
# The total energy at every viscosity (08:248–250, `(e.ex.total)`, lower bound)

`exenergy_energy_lower`: `c ≤ 𝔼 τ_ν(A_*)/(d |A_*|) = 𝔼 tr 𝕐^ν_{A_*} / d` for **every** `ν > 0` and `γ ≤ γ₀`, with
`c` independent of `ν` and `γ`. The proof is the source's: `𝔼 𝔹^ν_{A_*} = (1+β) Id` with `1 + β ≥ 3/4`
(`pgstep_rows`, AZ Proposition 3.8) puts the mean witness of `extwo_energy_lower_of_mean` (the Cauchy–Schwarz
argument using `|𝔹 e_a|² ≤ C Z² (e_a·𝕐 e_a)` and the coefficient tail) in place at each `ν`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The diagonal entry `a` of the mean of `𝔹^ν_{A_*}` is `1 + β ≥ 3/4`, for every `ν > 0`. -/
private theorem exenergy_mean_diag (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ a : Fin d,
      3 / 4 ≤ ∫ ω, cubeMatrix M.nu_pos 0 0 (cube 0 (-2)) ω a a ∂M.P.toMeasure := by
  obtain ⟨γ₀, h0, H⟩ := pgstep_rows d hd cstar hc (5 / 6) (by norm_num)
  refine ⟨γ₀, h0, fun γ hγ hle M hM hrot a ↦ ?_⟩
  obtain ⟨hint, hchar⟩ := integral_cubeMatrix_eq_meanFactor M 0
  have hmean := (hchar _).2 rfl
  have h34 := (H γ hγ hle M hM hrot 0 (-2) 0 (by norm_num) (Pi.single a 1) (extwo_vecNorm_single a)).1
  have hval : ∫ ω, cubeMatrix M.nu_pos 0 0 (cube 0 (0 - 2)) ω a a ∂M.P.toMeasure = meanFactor M 0 := by
    rw [← eval_integral (fun k ↦ (hint.eval a).eval k) a, ← eval_integral (fun k ↦ hint.eval k) a]
    exact (congrArg (fun A : Mat d ↦ A a a) hmean).trans (by simp)
  rw [zero_sub] at hval
  exact hval ▸ h34

/-- **(e.ex.total), lower bound at every `ν`, in each direction.** `c ≤ 𝔼 e_a·𝕐^ν_{A_*} e_a`. -/
theorem exenergy_tau_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v}, ∀ a : Fin d,
      ENNReal.ofReal c ≤ ∫⁻ ω, ENNReal.ofReal (extwoTau { M with nu := ν.1, nu_pos := ν.2 } a ω)
        ∂M.P.toMeasure := by
  obtain ⟨γ₁, c₁, h1, hc1, HL⟩ := extwo_energy_lower_of_mean d hd cstar hc
  obtain ⟨γ₂, h2, HM⟩ := exenergy_mean_diag d hd cstar hc
  exact ⟨min γ₁ γ₂, c₁, lt_min h1 h2, hc1, fun γ hγ hle M hM hrot ν a ↦
    HL γ hγ (hle.trans (min_le_left _ _)) { M with nu := ν.1, nu_pos := ν.2 } hM hrot a
      ((by norm_num : (5 / 8 : ℝ) < 3 / 4).trans_le
        (HM γ hγ (hle.trans (min_le_right _ _)) { M with nu := ν.1, nu_pos := ν.2 } hM hrot a))⟩

/-- **(e.ex.total), lower bound at every `ν`.** `c ≤ 𝔼 τ_ν(A_*) / (d |A_*|)`, where
`τ_ν(A_*) / |A_*| = tr 𝕐^ν_{A_*}`. -/
theorem exenergy_energy_lower (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v},
      ENNReal.ofReal c ≤ ∫⁻ ω, ENNReal.ofReal
        (Matrix.trace (energyTensor { M with nu := ν.1, nu_pos := ν.2 } 0 (cube 0 (-2)) ω) / d) ∂M.P.toMeasure := by
  obtain ⟨γ₀, c₁, h0, hc1, H⟩ := exenergy_tau_lower d hd cstar hc
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  refine ⟨γ₀, c₁ / d, h0, by positivity, fun γ hγ hle M hM hrot ν ↦ ?_⟩
  set M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 } with hM'
  set a : Fin d := ⟨0, Nat.pos_of_neZero d⟩
  have hQ : cube (0 : Vec d) (-2) ⊆ cube 0 0 := TwoLevel.chainA_cube_subset _ (by norm_num)
  have h := H γ hγ hle M hM hrot ν a
  calc ENNReal.ofReal (c₁ / d) = ENNReal.ofReal (d : ℝ)⁻¹ * ENNReal.ofReal c₁ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (d : ℝ)⁻¹ * ∫⁻ ω, ENNReal.ofReal (extwoTau M' a ω) ∂M.P.toMeasure := by gcongr
    _ = ∫⁻ ω, ENNReal.ofReal ((d : ℝ)⁻¹ * extwoTau M' a ω) ∂M.P.toMeasure := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ω ↦ ?_
        rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_inv_mul]
        refine div_le_div_of_nonneg_right ?_ hd0.le
        rw [exenergy_trace_eq]
        exact Finset.single_le_sum (f := fun k : Fin d ↦ vecDot (Pi.single k 1)
          (matVecMul (energyTensor M' 0 (cube 0 (-2)) ω) (Pi.single k 1)))
          (fun k _ ↦ equi_energy_nonneg M' 0 (-2) 0 _ hQ ω) (Finset.mem_univ a)

end IntermittentField
