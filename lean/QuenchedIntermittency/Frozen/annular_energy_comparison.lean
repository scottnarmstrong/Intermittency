module

import QuenchedIntermittency.Provider.annular_energy_comparison
public import AnomalousScaling.Exports.Ellipticity
public import IntermittentField.Exponents.Replacement.Setup

/-! # `annular_energy_comparison`

Source: *Quenched intermittency*, `sections/03-moments.tex:27-39`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 5.2, energy comparison across the annuli of a finite family of disjoint enlarged cubes. -/
theorem annular_energy_comparison (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν →
    ∀ i m : ℤ, i + 2 ≤ m → ∀ r : ℕ, 1 ≤ r → ∀ z : Vec d, ∀ x : Fin r → Vec d,
      (∀ a, cube (x a) (i + 2) ⊆ cube z m) →
      Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (i + 2)) →
      ∀ aᵤ aᵥ : CoeffField d,
        (∀ j k, MemLp (fun y ↦ aᵤ y j k) ⊤ (volume.restrict (cube z m))) →
        (∀ j k, MemLp (fun y ↦ aᵥ y j k) ⊤ (volume.restrict (cube z m))) →
        (∀ᵐ y ∂volume.restrict (cube z m), symmPart (aᵤ y) = ν • (1 : Mat d)) →
        (∀ᵐ y ∂volume.restrict (cube z m), symmPart (aᵥ y) = ν • (1 : Mat d)) →
        (∀ᵐ y ∂volume.restrict (cube z m), (∀ a, y ∉ cube (x a) i) → aᵤ y = aᵥ y) →
        ∀ u v : H1Function (cube z m),
          IsDivFormWeakSolutionOn aᵤ (cube z m) u 0 →
          IsDivFormWeakSolutionOn aᵥ (cube z m) v 0 →
          (∃ w : H10Function (cube z m), w.toH1Function = u - v) →
          ∀ H : Fin r → Mat d, (∀ a, matTranspose (H a) = -H a) →
          ∀ σ : Fin r → ℝ, (∀ a, 0 < σ a) →
            let Z := fun a ↦ 1 + sSup ((fun k ↦
              homogErrorS (1 / 32) 1 (exreplCentre (x a) i k) (i - 2)
                (fun y ↦ aᵤ y - H a) (σ a)) '' exreplIdx d)
            (∑ a, ∫ y in cube (x a) i, ν * vecNormSq (u.grad y)) +
              (∫ y in cube z m \ ⋃ a, cube (x a) (i + 2), ν * vecNormSq ((u - v).grad y)) ≤
              C * ∑ a, Z a ^ 4 * ∫ y in exreplAnnulus (x a) i, ν * vecNormSq (v.grad y) :=
  by exact QuenchedIntermittency.Provider.annular_energy_comparison d hd

end QuenchedIntermittency
