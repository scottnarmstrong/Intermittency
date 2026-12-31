module

public import LagrangianIntermittency.Cubes.Oscillation.Terms
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
import AnomalousScaling.Step.Tau.Basic
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Heights.Profile
import LagrangianIntermittency.Cubes.Oscillation.Arith
import LagrangianIntermittency.Cubes.Oscillation.Cells
import IntermittentField.Genealogy.Split.Main.Scales
import LagrangianIntermittency.Cubes.Oscillation.Height

/-! # The `q`-th moment of the factor `F_i` (Proposition 4.3, Steps 2 and 3)

For `i ≤ J` the mean gradient of the cell of scale `i - 3` (`liosc_cells`, with the height
`H_m(i-3) ≤ H_m(j-2) + γ log 3`), and for `i = J + 1` the constant `Top`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

open IntermittentField

/-- The `q`-th moment of `liosc_F`, for `j ≤ i ≤ J + 1` and `H = H_m(j-2)`. -/
theorem liosc_F_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hstar : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n m J j i : ℤ, n + 3 ≤ j → j ≤ J → J + 2 ≤ m → j ≤ i →
    i ≤ J + 1 → molecularRatio M.nu γ cstar (n + 2) ≤ R → ∀ Top : ℝ, 0 ≤ Top →
    ∀ q : ℝ, 2 ≤ q → q ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          liosc_F M ξ n m J Top i y ω ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal (((Real.sqrt d * Real.exp (2 * C + (1 + C) * Real.log 3) + Top) *
          Real.exp (growthExponent d q / q * (height M.nu γ cstar m (j - 2) +
            C / blockLength κ γ * heightError R (height M.nu γ cstar m (j - 2))))) ^ q) := by
  obtain ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, hcells⟩ :=
    liosc_cells d hd cstar hcstar κ hκ
  refine ⟨c, γhat, C, Hstar, hc, hc1, hγhat, hγ256, hC, hH, ?_⟩
  intro R hR γ hγ hγh hh M hM hRot ξ hξ n m J j i hnj hjJ hJm hji hiJ' hρ Top hTop q hq hqc
  have := neZero_of_model M
  have hblock : (1 : ℝ) ≤ blockLength κ γ := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + R by linarith) (by linarith : 0 ≤ Hstar)
    linarith
  have hH0 : 0 ≤ height M.nu γ cstar m (j - 2) := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  have hB := liosc_heightError_nonneg hR hH0
  have hE : 0 ≤ growthExponent d q / q * (height M.nu γ cstar m (j - 2) +
      C / blockLength κ γ * heightError R (height M.nu γ cstar m (j - 2))) := by
    have : 0 ≤ growthExponent d q := by unfold growthExponent; positivity
    have : 0 ≤ C / blockLength κ γ := by positivity
    positivity
  have hb0 : 0 ≤ (Real.sqrt d * Real.exp (2 * C + (1 + C) * Real.log 3) + Top) *
      Real.exp (growthExponent d q / q * (height M.nu γ cstar m (j - 2) +
        C / blockLength κ γ * heightError R (height M.nu γ cstar m (j - 2)))) := by positivity
  by_cases hiJ : i ≤ J
  · have hnk : n ≤ i - 3 := by omega
    have hkm : i - 3 + 2 ≤ m := by omega
    have hρ' : molecularRatio M.nu γ cstar (i - 3 + 2) ≤ R :=
      (Tau.varrho_antitone hcstar.1 hγ (fun _ ↦ rfl) (by omega : n + 2 ≤ i - 3 + 2)).trans hρ
    have hheight : height M.nu γ cstar m (i - 3) ≤ height M.nu γ cstar m (j - 2) + γ * Real.log 3 := by
      have h1 := (height_sub_mem (ν := M.nu) hγ hcstar.1 (m := m) (by omega : j - 3 ≤ i - 3)
        (by omega)).1
      have h2 := (height_sub_mem (ν := M.nu) hγ hcstar.1 (m := m) (by omega : j - 3 ≤ j - 2)
        (by omega)).2
      have h3 : γ * (((j - 2 : ℤ) : ℝ) - ((j - 3 : ℤ) : ℝ)) * Real.log 3 = γ * Real.log 3 := by
        push_cast; ring
      linarith
    have hcell := hcells R hR γ hγ hγh hh M hM hRot ξ hξ n (i - 3) m hnk hkm hρ' q hq hqc
      _ hH0 hheight
    have hk : i - 3 + 2 = i - 1 := by omega
    rw [hk] at hcell
    have hpow := liosc_pow_of_root (by linarith : 0 < q) (by positivity) hcell
    simp only [liosc_F, ite_eq_left hiJ]
    refine hpow.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by linarith)))
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (growthExponent d q / q * (height M.nu γ cstar m (j - 2) +
        C / blockLength κ γ * heightError R (height M.nu γ cstar m (j - 2)))), hTop,
      Real.exp_pos (2 * C + (1 + C) * Real.log 3)]
  · have hi : i = J + 1 := by omega
    have hconst : cellAvg (cellIndex d n (m - 2)) (fun _ ↦ Top ^ q) = Top ^ q := by
      have : Fintype (cellIndex d n (m - 2)) := (finite_cellIndex d n (m - 2)).fintype
      have : Nonempty (cellIndex d n (m - 2)) := ⟨⟨0, Proof.recurrence_zero_mem_cellIndex d n (m - 2)⟩⟩
      have hc : (Nat.card (cellIndex d n (m - 2)) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := cellIndex d n (m - 2))).ne'
      simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      exact mul_div_cancel_left₀ _ hc
    simp only [liosc_F, ite_eq_right hiJ, hconst, lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hTop ?_ (by linarith))
    nlinarith [Real.add_one_le_exp (growthExponent d q / q * (height M.nu γ cstar m (j - 2) +
        C / blockLength κ γ * heightError R (height M.nu γ cstar m (j - 2)))), hE,
      Real.exp_pos (2 * C + (1 + C) * Real.log 3), mul_nonneg (Real.sqrt_nonneg (d : ℝ))
        (Real.exp_pos (2 * C + (1 + C) * Real.log 3)).le]

end LagrangianIntermittency
