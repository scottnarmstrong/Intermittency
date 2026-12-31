module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.profile
import IntermittentField.Ext.Scale.Ratio

/-!
# (e.ex.ratio): ratios of the effective diffusivities (08:11-13)

Let `σ_l = sigmaBar M l` and `S_l = profile ν γ c* l`. For `γ` small, `σ_l ≤ 2 · 3^{γ (l - l')} σ_{l'}` for `l' ≤ l` and
every `ν > 0`; and `σ_{l'} ≤ 4 · 3^{-γ (l - l')} σ_l` for `ν ≤ ν₀(l, l') := S⁰_{l'}` (`S_{l'}/S_l → 3^{-γ(l - l')}` as
`ν ↓ 0`): `scale_ratio` (`Ext/Scale/Ratio.lean`), which needs neither rotation invariance nor `c* ≤ 3/2`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace IntermittentField

theorem exconv_ratio (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ l l' : ℤ, l' ≤ l →
        sigmaBar M l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * sigmaBar M l' ∧
        (M.nu ≤ profile 0 γ cstar l' →
          sigmaBar M l' ≤ 4 * (3 : ℝ) ^ (-(γ * ((l : ℝ) - l'))) * sigmaBar M l) := by
  obtain ⟨γB, hγB, H⟩ := scale_ratio d cstar hcstar.1
  exact ⟨γB, hγB, fun γ hγ hle M hM _ l l' hll ↦ H γ hγ hle M hM l l' hll⟩

end IntermittentField
