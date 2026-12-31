module

import MatrixChaos.Provider.exists_not_identDistrib_compLimit_of_symPosRadon
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.IsCompLimit
public import MatrixChaos.Frozen.Defs.IsSymPosRadon
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_not_identDistrib_compLimit_of_symPosRadon`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:516`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Theorem 5.4(iii), consequence for the composition chaos, last clause: `M^comp` does not have
the law of a random Radon measure `𝓜(dx) = Π(x) ν(dx)` with values in `Sym₊(d)` (whose pairings
`⟨Φ, 𝓜⟩ = ∫ Φ : Π dν` are random variables). -/
theorem exists_not_identDistrib_compLimit_of_symPosRadon (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) {γ : ℝ} (hγ : 0 < γ)
    (hφ : IsCompFlow P W (fun _ => γ) φ)
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsCompLimit P φ M)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : Ω' → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω' → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : ∀ ω', IsSymPosRadon (ν ω') (dens ω'))
    (hνm : ∀ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Measurable fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) :
    ∃ Φ : Fin d → Fin d →
        TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      ¬ IdentDistrib (fun ω => matPairing Φ (M ω))
        (fun ω' => ∫ x, frob (testMatrix Φ x) (dens ω' x) ∂(ν ω')) P P' :=
  by exact MatrixChaos.Provider.exists_not_identDistrib_compLimit_of_symPosRadon hd hQ hW hγ hφ hM hν hνm

end MatrixChaos
