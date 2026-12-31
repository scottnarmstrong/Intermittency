module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFn

import LagrangianIntermittency.PathMoments.Law.Compare
import LagrangianIntermittency.PathMoments.Upper.Bound

/-! Proof of the theorem `LagrangianIntermittency.lagMaxStructureFn_fixed_upper` (Corollary 3.3(a),
`sections/09-path.tex:164`): (e.mp.upper) holds at every unit slope, and
`D^L_p ≤ (2p)^{p/2} S^{L,*}_p` by (e.process.gn). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open LagrangianIntermittency.PathMoments
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

/-- Corollary 3.3(a); see `LagrangianIntermittency.lagMaxStructureFn_fixed_upper`. -/
theorem lagMaxStructureFn_fixed_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      s * lagMaxStructureFn M hd hγ p m n ξ ≤
          ENNReal.ofReal ((C * Real.sqrt p) ^ p * Real.exp (growthExponent d p * H + Ep)) ∧
        s * lagDissipationFn M hd hγ p m n ξ ≤
          ENNReal.ofReal ((C * p) ^ p * Real.exp (growthExponent d p * H + Ep)) := by
  obtain ⟨cu, Cu, hcu, hcu2, hCu, hup⟩ := ljupB_upper d hd cstar hcstar κ hκ
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu
  refine ⟨cu, Real.sqrt 2 * Cu, hcu, hcu2.trans (by norm_num),
    hCu.trans (le_mul_of_one_le_left hCu0 (Real.one_le_sqrt.2 one_le_two)), fun R ↦ ?_⟩
  obtain ⟨γR, hγR, hγR32, hup⟩ := hup R
  refine ⟨γR, hγR, hγR32, fun γ hγ hγle M hM hRot ξ hξ n m hnm hR p hp hple ↦ ?_⟩
  intro H Ep s
  exact ljmom_upper_of_max (by linarith [hκ.1]) hcstar ⟨hγ.1, hγ.2⟩ M hnm hR hp hCu0 le_rfl
    (ljmom_lagDissipationFn_le_max M hd hγ hM hcstar.1 hp m n ξ hξ)
    (hup γ hγ hγle M hM hRot ξ hξ n m hnm hR p hp hple)

end

end LagrangianIntermittency.Provider
