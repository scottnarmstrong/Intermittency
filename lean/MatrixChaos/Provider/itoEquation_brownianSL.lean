module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
import MatrixChaos.Brownian.Sde.Right
import MatrixChaos.Brownian.Sde.RightHalf

/-! Proof of `MatrixChaos.itoEquation_brownianSL` (Proposition 2.5(i), `01-statements.tex:89`): a
continuous version of `𝐅` is adapted and solves `d𝐅 = 𝐅 dG` both in the Itô and in the Stratonovich
sense, and the Itô equation has a unique continuous adapted solution. The proof instantiates the
right-product Itô layer (`Common/Ito`) with the driver `G`; see `Brownian/Sde/`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(i), `01-statements.tex:89`. -/
theorem itoEquation_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG)) :
    (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t)) ∧
    (∀ t i j, TendstoInMeasure P (fun n ω => stochSum 0 G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    (∀ t i j, TendstoInMeasure P (fun n ω => stochSum (1 / 2) G Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    ∀ Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ ω, Continuous fun t => Z t ω) →
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t)) →
      (∀ t i j, TendstoInMeasure P (fun n ω => stochSum 0 G Z (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
        (fun ω => (Z t ω - 1) i j)) →
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω :=
  ⟨stronglyMeasurable_brownianSL_version hG hY, tendstoInMeasure_stochSum_brownianSL hG hY,
    tendstoInMeasure_stochSum_half_brownianSL hd hG hY,
    fun _ hZc hZa hZ => ae_eq_of_stochSum_right hG hY.2.1 hZc
      (stronglyMeasurable_brownianSL_version hG hY) hZa
      (tendstoInMeasure_stochSum_brownianSL hG hY) hZ⟩

end MatrixChaos.Provider
