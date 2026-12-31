module

import IntermittentField.Provider.designAverage_one_block
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.Design_IsUniform
public import IntermittentField.Frozen.Defs.designAverage
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Frozen.Defs.generator

/-! # `designAverage_one_block`

Source: *The intermittent field*, `sections/01-statements.tex:548-558`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 4.4(1), `e.oneblock`. `f ∈ C⁴_c` vanishing outside `{|𝐔|_F ≤ M₀}`, given as a bounded
continuous function (the argument of `designAverage`); `Lf` is `𝓛f` as a bounded continuous function
(`exists_boundedContinuous_generator`); `Bf` bounds `sup |D^l f|`, `l ≤ 4`. -/
theorem designAverage_one_block (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℕ) (D : Design d r) (K : ℝ), D.IsUniform → D.HasMarginalConstant K →
      (∀ j, nflat ≤ D.slot j) → D.ambient + 2 + j₁ * blockLength κ γ ≤ m →
    ∀ (hDm : D.ambient + 2 ≤ m) (hDL : D.ambient + 2 ≤ m - blockLength κ γ)
      (hL : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ)
      (hL' : ∀ j, D.slot j + 2 ≤ m - blockLength κ γ - j₀ * blockLength κ γ),
    ∀ (f Lf : (Fin r → Mat d) →ᵇ ℝ) (M₀ Bf : ℝ), ContDiff ℝ 4 ⇑f → 1 ≤ M₀ →
      (∀ U, M₀ < Real.sqrt (∑ j, matInner (U j) (U j)) → f U = 0) →
      (∀ l : ℕ, l ≤ 4 → ∀ U (v : Fin l → Fin r → Mat d), |iteratedFDeriv ℝ l (⇑f) U v| ≤
        Bf * ∏ i, Real.sqrt (∑ j, matInner (v i j) (v i j))) →
      ⇑Lf = generator ⇑f →
      ENNReal.ofReal |designAverage M D m hDm f - designAverage M D (m - blockLength κ γ) hDL f -
          Real.log (profile M.nu γ cstar m / profile M.nu γ cstar (m - blockLength κ γ)) *
            designAverage M D (m - blockLength κ γ) hDL Lf| ≤
        ENNReal.ofReal (C * K * M₀ ^ 4 * Bf * γ) *
          ∑ j, (structureFn M e' 2 (m - blockLength κ γ) (D.slot j) (hL j) +
            structureFn M e' 2 (m - blockLength κ γ - j₀ * blockLength κ γ) (D.slot j) (hL' j)) :=
  by exact IntermittentField.Provider.designAverage_one_block d hd cstar hcstar κ hκ

end

end IntermittentField
