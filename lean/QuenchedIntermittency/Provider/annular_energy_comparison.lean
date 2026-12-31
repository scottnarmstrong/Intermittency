module

public import AnomalousScaling.Exports.Ellipticity
public import IntermittentField.Exponents.Replacement.Setup
import QuenchedIntermittency.Moments.Annuli.Main
import IntermittentField.Exponents.Replacement.Identity
import IntermittentField.Exponents.Replacement.Cover.Index

/-! # Proof of `annular_energy_comparison`

Source: *Quenched intermittency*, `sections/03-moments.tex:27-39`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Provider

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
              C * ∑ a, Z a ^ 4 * ∫ y in exreplAnnulus (x a) i, ν * vecNormSq (v.grad y) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, H⟩ := QuenchedIntermittency.Moments.qiann_energy_annuli.{0} d hd
  refine ⟨C, hC, ?_⟩
  intro ν hν i m _ r _ z x hsub hdisj au av hau _ hsu _ heq u v hu hv hw Hm hH σ hσ Z
  have hell : IsUniformlyElliptic (cube z m) au := by
    refine ⟨hau, ν, hν, ?_⟩
    filter_upwards [hsu] with y hy ζ
    rw [IntermittentField.exrepl_quad hy ζ]
    rfl
  have hZ : ∀ a, ∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre (x a) i k) (i - 2)
      (fun y ↦ au y - Hm a) (σ a) ≤ Z a := by
    intro a k hk
    have hidx : (exreplIdx d).Finite :=
      (exreplIdxFin d).finite_toSet.subset fun k hk ↦ mem_exreplIdxFin.2 hk
    have hfin := hidx.image (fun k ↦ homogErrorS (1 / 32) 1 (exreplCentre (x a) i k) (i - 2)
      (fun y ↦ au y - Hm a) (σ a))
    exact add_le_add_right (le_csSup hfin.bddAbove ⟨k, hk, rfl⟩) 1
  exact (H z m i (Fin r) x hsub hdisj ν hν au av hell hsu heq u v hu hv hw Hm hH σ Z hσ hZ).2.2

end QuenchedIntermittency.Provider
