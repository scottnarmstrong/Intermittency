module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.angularGenerator
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.Probability.Process.LocalProperty
import MatrixChaos.Angular.Diffusion.Basic
import MatrixChaos.Angular.Diffusion.Local

/-! Proof of `MatrixChaos.isDiffusion_transpose_mulVec_brownianSL` (Proposition 2.10,
`01-statements.tex:179–183`): the equation clause is the transposed Itô equation applied to `ξ`, the Markov
clause is the conditional transition formula along a continuous version, and the local martingale clause is
Dynkin's martingale localized at the exit times of the annuli. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.10, `01-statements.tex:179–183`: `η = 𝐅ᵗξ` solves `dη = dGᵗ η`, is Markov with the kernel of
`𝐅_sᵗ`, and solves the martingale problem of `𝓛` on `ℝ^d ∖ {0}` (a local martingale for every `C²` test
function). -/
theorem isDiffusion_transpose_mulVec_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (brownianSL hG))
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) :
    (∀ t k, TendstoInMeasure P
      (fun n ω => (stochSum 0 (fun t ω => (G t ω)ᵀ) (fun _ _ => 1) (fun t ω => (Y t ω)ᵀ) 0 t (2 ^ n) ω *ᵥ ξ) k)
      atTop (fun ω => ((Y t ω)ᵀ *ᵥ ξ - ξ) k)) ∧
    (∀ s t : ℝ≥0, ∀ f : (Fin d → ℝ) → ℝ, Measurable f → (∃ C, ∀ y, |f y| ≤ C) →
      P[fun ω => f ((Y (t + s) ω)ᵀ *ᵥ ξ) | augmentedFiltration P G hG.measurable t] =ᵐ[P]
        fun ω => ∫ ω', f ((brownianSL hG s ω')ᵀ *ᵥ ((Y t ω)ᵀ *ᵥ ξ)) ∂P) ∧
    ∀ g : (Fin d → ℝ) → ℝ, ContDiffOn ℝ 2 g {y | y ≠ 0} →
      Locally (fun M => Martingale M (augmentedFiltration P G hG.measurable) P)
        (augmentedFiltration P G hG.measurable)
        (fun t ω => g ((Y t ω)ᵀ *ᵥ ξ) - g ξ - ∫ s in (0 : ℝ)..t, angularGenerator g ((Y s.toNNReal ω)ᵀ *ᵥ ξ)) P :=
  ⟨fun t k => tendstoInMeasure_stochSum_mulVec_brownianSL hG hY ξ t k,
    fun s t _ hf hC => condExp_mulVec_continuousVersion hd hG hY ξ s t hf hC,
    fun _ hg => locally_martingale_diffusion hd hG hY hξ hg⟩

end MatrixChaos.Provider
