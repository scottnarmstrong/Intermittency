module

public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Lengths.GramSde.Unique.Main

/-! Proof of `MatrixChaos.pathwiseUnique_gramEquation` (`sections/01-statements.tex:194-199`,
Proposition 2.11): pathwise uniqueness for the Gram equation in `Sym₊₊(d)`. On each `[0, N]` this is
`gramUnique_ae_eq` (localization at `{n⁻¹ ≤ R ≤ n}`, the Lipschitz bound of `CFC.sqrt` there, the
isometry for the dyadic Itô sums and the grid Gronwall lemma); `N → ∞` removes the horizon. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

theorem pathwiseUnique_gramEquation (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    {S : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hS : IsSlBrownian P S σS2 0)
    (hSa : ∀ t, StronglyMeasurable[𝓕 t] (S t))
    (hSi : ∀ t, Indep (⨆ s, MeasurableSpace.comap (fun ω => S (t + s) ω - S t ω) inferInstance) (𝓕 t) P)
    (β : ℝ) (R R' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    let IsSol : (ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) → Prop := fun R =>
      (∀ ω, Continuous fun t => R t ω) ∧ (∀ t ω, (R t ω).PosDef) ∧ (∀ t, StronglyMeasurable[𝓕 t] (R t)) ∧
      ∀ t i j, TendstoInMeasure P
        (fun n ω => stochSum 0 S (fun u ω => (2 * β) • CFC.sqrt (R u ω)) (fun u ω => CFC.sqrt (R u ω))
          0 t (2 ^ n) ω i j) atTop (fun ω => (R t ω - 1) i j)
    IsSol R → IsSol R' → ∀ᵐ ω ∂P, ∀ t, R t ω = R' t ω := by
  intro IsSol ⟨hRc, hRp, hRa, hR⟩ ⟨hR'c, hR'p, hR'a, hR'⟩
  have hP : IsProbabilityMeasure P := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hind (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun ω => S t ω - S s ω) inferInstance) (𝓕 s) P := by
    refine indep_of_indep_of_le_left (hSi s) (le_iSup_of_le (t - s) (le_of_eq ?_))
    rw [add_tsub_cancel_of_le hst]
  have key (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N : ℝ≥0), R t ω = R' t ω := by
    obtain ⟨C₀, Sig, hD⟩ : ∃ (C₀ : ℝ) (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ),
        IsEulerDriver P (N : ℝ≥0) C₀ S Sig :=
      ⟨_, _, by simpa only [one_smul] using hS.isEulerDriver 1 (N : ℝ≥0)⟩
    exact gramUnique_ae_eq hD (fun t _ => (hSa t).measurable) (fun s t hst _ => hind s t hst) β hRc hR'c
      hRp hR'p (fun t => (hRa t).measurable) (fun t => (hR'a t).measurable) (fun t _ => hR t)
      (fun t _ => hR' t)
  filter_upwards [ae_all_iff.2 key] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  exact hω N t hN

end MatrixChaos.Provider
