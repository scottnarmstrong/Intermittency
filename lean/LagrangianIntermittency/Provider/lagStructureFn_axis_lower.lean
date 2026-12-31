module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn

import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.PathMoments.Law.Lower
import LagrangianIntermittency.PathMoments.LowerCell.Removed

/-! Proof of the theorem `LagrangianIntermittency.lagStructureFn_axis_lower` (Corollary 3.3(b),
`sections/09-path.tex:164`): the lower bounds of §12 with the slope law `π = δ_ξ`, `ξ = ±e_i`. The
quantity `Θ_p` bounds `S^L_p` and `D^L_p` from below; the weight is removed as in (e.mp.removed),
(e.mp.jensen) comes from Theorem 3.1(a), and the three cases bound `Θ_p`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- Corollary 3.3(b); see `LagrangianIntermittency.lagStructureFn_axis_lower`. -/
theorem lagStructureFn_axis_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (i : Fin d), ∀ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ := by
  obtain ⟨cord, Crow, c, hcord, hcord1, hCrow, hc, hc1, hlow⟩ :=
    ljmom_lower_of_slopeLaw d hd cstar hcstar κ hκ
  refine ⟨cord, c, 1 + Crow, hcord, hcord1, hc, hc1, by linarith, fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR32, -, hlow⟩ := hlow cord (1 + Crow) hcord le_rfl le_rfl R 1 one_pos
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hRot i ξ hξ n m hnm hR p hp hple ↦ ?_⟩
  intro H Ep s
  have hξ1 : Book.Ch02.vecNorm ξ = 1 := by
    rcases hξ with rfl | hξ
    · exact bkrem_vecNorm_single i
    · rw [Set.mem_singleton_iff.1 hξ, show Book.Ch02.vecNorm (-Pi.single i 1 : Vec d) =
        Book.Ch02.vecNorm (Pi.single i 1 : Vec d) by simp [Book.Ch02.vecNorm]]
      exact bkrem_vecNorm_single i
  have hlower := hlow γ hγ hγle M hM hRot n m hnm hR p hp hple (Measure.dirac ξ)
    (by rw [ae_dirac_eq]; exact hξ1)
  refine ⟨hlower.trans (mul_le_mul_right ?_ s), hlower.trans (mul_le_mul_right ?_ s)⟩
  · exact (ljlowA_theta_le_lagStructureFn M hd hγ hM hcstar.1 hp m n _).trans
      (lintegral_dirac ξ _).le
  · exact (ljlowA_theta_le_lagDissipationFn M hd hγ hp m n _).trans (lintegral_dirac ξ _).le

end

end LagrangianIntermittency.Provider
