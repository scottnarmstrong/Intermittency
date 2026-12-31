module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorH
import MatrixChaos.Brownian.Sde.Left
import MatrixChaos.Brownian.Sde.LeftHalf

/-! Proof of `MatrixChaos.itoEquation_leftBrownian` (Proposition 2.5(iii), `01-statements.tex:95`):
a continuous version of `𝐇` is adapted and solves `d𝐇 = d(βG) 𝐇`; the normalised `𝐇°` solves the
Stratonovich equation and has determinant one; the Itô equation has a unique continuous adapted
solution. The proof instantiates the Itô layer (`Common/Ito`) with the driver `β G`; see
`Brownian/Sde/`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii), `01-statements.tex:95`. -/
theorem itoEquation_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t)) ∧
    (∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Y 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j)) ∧
    (∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum (1 / 2) (fun t ω => β • G t ω) (fun _ _ => 1)
        (fun t ω => Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω - 1) i j)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω).det = 1) ∧
    ∀ Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ, (∀ ω, Continuous fun t => Z t ω) →
      (∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t)) →
      (∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Z 0 t (2 ^ n) ω i j) atTop
        (fun ω => (Z t ω - 1) i j)) →
      ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω :=
  ⟨stronglyMeasurable_leftBrownian_version hG β hY, tendstoInMeasure_stochSum_leftBrownian hG β hY,
    tendstoInMeasure_stochSum_half_leftBrownian hd hS hΩ hG β hY,
    ae_det_exp_smul_leftBrownian hd hS hΩ hne hG β hY,
    fun _ hZc hZa hZ => ae_eq_of_stochSum_left hG β hY.2.1 hZc
      (stronglyMeasurable_leftBrownian_version hG β hY) hZa
      (tendstoInMeasure_stochSum_leftBrownian hG β hY) hZ⟩

end MatrixChaos.Provider
