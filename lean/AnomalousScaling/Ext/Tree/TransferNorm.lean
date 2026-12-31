module

public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.Weighted.TransferA.Lemma

/-! # The quarter-budget for canonical errors at orders at least one -/

public section

open MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- AZ Lemma 8.14(a) in the order-one range of *The multifractal structure*. -/
theorem eLpNorm_canonicalError_le_tProfile_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (s₀ : ℝ) (hs₀ : 0 < s₀) (qstar : ℝ) :
    ∃ Cfr γ₀ : ℝ, 1 ≤ Cfr ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ c γ p : ℝ, c ≤ 1 → 0 < γ → γ ≤ γ₀ → 1 ≤ p →
        p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ Ct : ℝ, Cfr ≤ Ct → ∀ (w : Window d) (cW : ℤ), w.scale ≤ cW →
      ∀ (F : Flavor) (s r m : ℝ), s₀ ≤ s → s ≤ 1 / 32 → 0 ≤ r → 1 ≤ m → m ≤ 8 * qstar * p →
        eLpNorm (canonicalError M.nu M.gamma (fun l ↦ (Annealed.sigmaBar M l : ℝ)) w cW F s r)
            (ENNReal.ofReal m) M.P.toMeasure ≤
          ENNReal.ofReal (1 / 4 * tProfile Ct p γ r) := by
  obtain ⟨Cfr, Cmom, γ₀, hCfr, hCmom, hγ₀, H⟩ :=
    eLpNorm_canonicalError_le_tProfile_of_budgets d hd cstar hcstar s₀ hs₀ qstar
  obtain ⟨γ₁, hγ₁, hnumerics⟩ := exists_transfer_profile_budget_threshold (qstar := qstar) hκ hCmom hγ₀
  refine ⟨Cfr, γ₁, hCfr, hγ₁, ?_⟩
  intro c γ p hc hγ hγle hp hpc M hM hR Ct hCt w cW hcW F s r m hs hs' hr hm hmp
  obtain ⟨hle, hpg, hmoment⟩ := hnumerics hc ⟨hγ, hγle, hp, hpc⟩
  exact H γ p hγ hle hp hpg M hM hR Ct hCt w cW hcW F s r m hs hs' hr hm hmp (hmoment hmp)

end AnomalousScaling.Weighted
