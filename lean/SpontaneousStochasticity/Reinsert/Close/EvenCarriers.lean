module

public import SpontaneousStochasticity.Reinsert.Close.FirstFluxIdentity
import SpontaneousStochasticity.Reinsert.StationaryMollification

/-! # The stationary carriers for the even comparison equation -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad

/-- The half-sum of the signed corrections belongs to the stationary
potential space. The half-sum of their normalized flux differences
belongs to the orthogonal complement. The signs in sections/05-contraction.tex:346
are already encoded by the two restored coefficients. -/
theorem reinsertion_even_correction_carriers {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (ν σ : ℝ) (e : Vec d) (κ : Option Bool → ShellSequence d → Vec d → Mat d)
    (F : Option Bool → ShellGradientL2 P)
    (hF : ∀ s, IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ s ω 0) e (F s)) :
    let Φ (s : Option Bool) := shellSkewFlux ν (κ s) (fun ω => HilbertVec.ofVec e + F s ω)
    ∀ hΦ : ∀ s, MemLp (Φ s) 2 P.toMeasure,
    let V (s : Bool) := F (some s) - F none
    let J (s : Bool) := σ⁻¹ • ((hΦ (some s)).toLp (Φ (some s)) - (hΦ none).toLp (Φ none))
    let Ve := (1 / 2 : ℝ) • (V false + V true)
    let Je := (1 / 2 : ℝ) • (J false + J true)
    Ve ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
      Je ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)ᗮ := by
  intro Φ hΦ V J Ve Je
  let X := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  have H (s : Bool) : V s ∈ X ∧ J s ∈ Xᗮ :=
    reinsertion_first_correction_carriers ν σ e (κ (some s)) (κ none)
      (F (some s)) (F none) (hF (some s)) (hF none) (hΦ (some s)) (hΦ none)
  exact ⟨X.smul_mem _ (X.add_mem (H false).1 (H true).1),
    Xᗮ.smul_mem _ (Xᗮ.add_mem (H false).2 (H true).2)⟩

end SpontaneousStochasticity.Reinsert
