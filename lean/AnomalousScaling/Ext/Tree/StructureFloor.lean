module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Fresh.Inner.Structure

/-! # The uniform structure-function floor used in AZ §8 -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Fresh

/-- The lower bound from AZ Proposition 3.8(b), using Jensen at every order at least one. -/
theorem exists_structureFunction_floor_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {n l : ℤ}, n + 2 ≤ l → ∀ {e e' : Vec d}, vecNorm e = 1 → vecNorm e' = 1 →
      ∀ {p : ℝ}, 1 ≤ p → ENNReal.ofReal ((3 / 4 : ℝ) ^ p) ≤ structureFunction M n e e' p l := by
  obtain ⟨hmean, γ₀, C, hγ₀, hγ₀', -, hinner⟩ := inner_smallest_scale d hd cstar hcstar
  refine ⟨γ₀, ⟨hγ₀, hγ₀'⟩, ?_⟩
  intro γ hγpos hγ M hM hR n l hl e e' he he' p hp
  obtain ⟨⟨-, hQ⟩, hstruct⟩ := hinner γ hγpos hγ M hM hR
  obtain ⟨hpos, hpow, -⟩ := (hstruct n e e' he he').1 l hl 2 le_rfl
  have hfloor : (3 / 4 : ℝ) ≤ 1 + betaAt M l :=
    (Real.rpow_le_rpow_iff (by norm_num) hpos.le (by norm_num)).mp hpow
  exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by norm_num) hfloor (zero_le_one.trans hp))).trans
    ((inner_power_of_mean_le_ae M l hp he' (hQ l).1
      (hmean M l M.nu M.nu_pos).2 hpos.le).trans
      (inner_power_le_structureFunction_of_one_le M hR hl he he' hp))

end AnomalousScaling.Fresh
