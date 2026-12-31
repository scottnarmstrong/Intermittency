module

public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Separation.Growth.Errors.Amplitude
public import QuenchedIntermittency.Separation.Growth.Errors.Scales
public import IntermittentField.Frozen.Defs.structureFn

import QuenchedIntermittency.Separation.Growth.Bridge.ShiftedGrowth
import QuenchedIntermittency.Separation.CameronMartin.Shift

/-! # The finite-depth structure function lower bound

Proposition 10.3(b) of *Quenched intermittency*, from the shifted-shell growth on the background
event of Lemma 10.1.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open scoped ENNReal

namespace QuenchedIntermittency.Separation

/-- Proposition 10.3(b). The structure function has the finite-depth
lower bound with the active depth in (e.sep.scales) and the probability
constant from Lemma 10.1. -/
theorem qigrow_proposition_structureFn (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar cG : ℝ} (hc : 0 < cstar ∧ cstar ≤ 3 / 2) (hcG : 0 < cG) :
    ∃ (B c : ℝ) (L Ds : ℤ) (Kmin : ℝ) (_hL : 0 < L) (_hDs : 0 < Ds),
      1 ≤ B ∧ 0 < c ∧ 1 ≤ Kmin ∧
      ∀ K ≥ Kmin, ∀ Cmol ≥ 0, ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γK →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        HasGaussianComponent M γ cG →
      ∀ (n m : ℤ) (hdepth : L + 2 + Ds ≤ m - n),
      molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ∀ (p : ℝ), 2 ≤ p → ∀ e' : Vec d, vecNorm e' = 1 →
      let S : ℝ := qigrowA_count n m L Ds
      let N : ℝ := (m : ℝ) - n
      ENNReal.ofReal ((4 * Real.sqrt (d : ℝ)) ^ (-p) *
        (3 : ℝ) ^ (-((d : ℝ) * (N - 2))) *
        Real.exp ((c * p * (K * Real.sqrt γ) - K ^ 2) * S - 2 * B * (N + 1))) ≤
        IntermittentField.structureFn M e' p m n (by omega) := by
  obtain ⟨B, hB, hGrowth⟩ := qib2_shifted_growth_and_structureFn_lower_bound d hd cstar hc
  obtain ⟨c, _, L, Ds, Kmin, _, hL, hDs, hc₀, _, hKmin, _, _, _, hGrowth⟩ := hGrowth cG hcG 0
  refine ⟨B, c, L, Ds, Kmin, hL, hDs, hB, hc₀, hKmin, ?_⟩
  intro K hK Cmol hCmol κ hκ
  obtain ⟨γK, hγK, hγK₁, hGrowth⟩ := hGrowth κ hκ K hK Cmol hCmol
  refine ⟨γK, hγK, hγK₁, ?_⟩
  intro γ hγ hsmall M hM hRot hGauss n m hdepth hmol p hp e' he' S N
  obtain ⟨Mg, hMg, hRotg, hGauss, R, hR, hlaw⟩ := qicm_exists_gaussianComponent hGauss
  obtain ⟨_, _, _, _, _, _, _, _, hBoth⟩ := hGrowth γ hγ hsmall M Mg hM hRot hMg hRotg hGauss R hR hlaw
  have hBound := (hBoth n hmol m hdepth).2 p hp e' he'
  rw [mul_assoc (c * p) K (Real.sqrt γ)] at hBound
  exact hBound

end QuenchedIntermittency.Separation
