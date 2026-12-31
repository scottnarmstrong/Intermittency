module

public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
import IntermittentField.Frozen.exp_two_mul_height_and_bounds

/-! # The height under the molecular condition (`sections/09-path.tex:154-160`)

With `t = γ(m − n − 2) log 3` and `ϱ_{n+2} ≤ C_mol/h`, `h ≥ 1`: `t ≥ H ≥ t (1 − C_mol/h)`,
`H ≥ t − ½ log (1 + C_mol)` and `ϱ_{n+2} ≤ C_mol`, as used by
the exponents (`e.A.mol`) and the times (`e.A.time`). -/

public section

open AnomalousScaling IntermittentField

namespace LagrangianIntermittency.PathMoments

/-- `t ≥ 0`, `ϱ_{n+2} ≤ C_mol`, `t ≥ H ≥ max {t (1 − C_mol/h), t − ½ log (1 + C_mol)}` and `H ≥ 0`
(`e.height.id` and `ϱ_{n+2} ≤ C_mol/h`, `h ≥ 1`). -/
theorem ljmol_height_bounds {cstar γ ν h Cm : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hν : 0 ≤ ν) {n m : ℤ} (hnm : n + 2 ≤ m) (hh : 1 ≤ h) (hCm : 0 ≤ Cm)
    (hρ : molecularRatio ν γ cstar (n + 2) ≤ Cm / h) :
    let t := γ * ((m : ℝ) - n - 2) * Real.log 3
    let H := height ν γ cstar m n
    0 ≤ t ∧ 0 ≤ H ∧ molecularRatio ν γ cstar (n + 2) ≤ Cm ∧ H ≤ t ∧ t * (1 - Cm / h) ≤ H ∧
      t - 1 / 2 * Real.log (1 + Cm) ≤ H := by
  intro t H
  obtain ⟨-, hlow, hup⟩ := exp_two_mul_height_and_bounds cstar hcstar γ hγ ν hν n m (by omega)
  have hρ0 : 0 ≤ molecularRatio ν γ cstar (n + 2) := by
    have := hcstar.1
    have := hγ.1
    unfold molecularRatio
    positivity
  have hCh : Cm / h ≤ Cm := div_le_self hCm hh
  have ht : 0 ≤ t := by
    have : (n : ℝ) + 2 ≤ m := by exact_mod_cast hnm
    exact mul_nonneg (mul_nonneg hγ.1.le (by linarith)) (Real.log_nonneg (by norm_num))
  obtain ⟨hlo1, hlo2⟩ := max_le_iff.1 hlow
  change t / (1 + molecularRatio ν γ cstar (n + 2)) ≤ H at hlo1
  change t - 1 / 2 * Real.log (1 + molecularRatio ν γ cstar (n + 2)) ≤ H at hlo2
  change H ≤ t at hup
  set ϱ := molecularRatio ν γ cstar (n + 2)
  have hϱ1 : 0 < 1 + ϱ := by linarith
  refine ⟨ht, (div_nonneg ht hϱ1.le).trans hlo1, hρ.trans hCh, hup, ?_, ?_⟩
  · refine le_trans ?_ hlo1
    rw [le_div_iff₀ hϱ1]
    have : ϱ * ϱ ≥ 0 := mul_self_nonneg ϱ
    nlinarith [mul_nonneg ht (mul_self_nonneg ϱ), mul_le_mul_of_nonneg_left hρ ht]
  · have : Real.log (1 + ϱ) ≤ Real.log (1 + Cm) :=
      Real.log_le_log hϱ1 (by linarith [hρ.trans hCh])
    linarith

end LagrangianIntermittency.PathMoments
