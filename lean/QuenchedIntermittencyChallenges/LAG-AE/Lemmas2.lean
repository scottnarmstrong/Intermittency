module
public import QuenchedIntermittencyChallenges.«LAG-AE».Vocabulary
public import QuenchedIntermittencyChallenges.Bridge.AS
import QuenchedIntermittencyChallenges.Bridge.Cells
import QuenchedIntermittencyChallenges.Bridge.Lag
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.Process.Duality.Occupation
import LagrangianIntermittency.Similarity.Ratios.Third
import LagrangianIntermittency.Similarity.Ratios.Measurable
import IntermittentField.Exponents.Dimension.Sphere

public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment

/-! # Continuous representatives and pointwise gradient moment transport -/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Matrix Matrix.Norms.Elementwise

namespace IntermittencyChallenge
noncomputable section
open Bridge
variable {d : ℕ}


section
variable {P : Measure (Env d)} {γ cstar ν : ℝ}
variable (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 4) (hc : 0 < cstar) (hν : 0 < ν)
  (hP : IsShellModel P γ cstar)
include hd hγ hc hν hP

local notation "M" => toModel hd hγ hc hν hP

theorem lagae_compact_continuousRep [NeZero d] (m : ℤ) : ∀ᵐ ω ∂P, ∀ ξ : Vec d, ∀ u,
    IsContinuousSolution ν m ξ ω u ↔ LagrangianIntermittency.IsContinuousRep
      (AnomalousScaling.cube 0 m) (AnomalousScaling.cube_isDomain 0 m)
      (AnomalousScaling.coeffField ν m (envEquiv ω))
      (AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω)
        (AnomalousScaling.cube_isDomain (0 : Vec d) m).2.1) ξ u := by
  filter_upwards [ae_coeffField hd hγ hc hP] with ω hcoeff ξ u
  let Q := AnomalousScaling.cube (0 : Vec d) m
  let hQ := AnomalousScaling.cube_isDomain (0 : Vec d) m
  let a := AnomalousScaling.coeffField ν m (envEquiv ω)
  let ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hQ.2.1
  let g := AnomalousScaling.solutionGrad Q hQ a ha ξ 0
  unfold IsContinuousSolution LagrangianIntermittency.IsContinuousRep
  rw [cube_eq, ← funext (hcoeff ν m)]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨D, hD⟩
    exact (Bridge.IsSolution.ae_eq hQ ha hD).1
  · intro hu
    have hs := isSolution_lib hQ ha ξ
    obtain ⟨hw, hD, φ, hφ, hlim, hgrad⟩ := hs.1
    have he := hu.symm.mono fun x hx ↦ congrArg (· - ξ ⬝ᵥ x) hx
    refine ⟨g, ⟨hw.ae_eq he, hD, φ, hφ, ?_, hgrad⟩, hs.2⟩
    exact hlim.congr fun j ↦ eLpNorm_congr_ae (he.mono fun x hx ↦ congrArg (φ j x - ·) hx)

theorem lagae_pointwiseGradMoment_eq (p : ℝ) (m : ℤ) :
    pointwiseGradMoment P ν p m = LagrangianIntermittency.pointwiseGradMoment M p m := by
  let : NeZero d := ⟨by omega⟩
  have hmap : (M).P.toMeasure = P.map envEquiv := rfl
  unfold pointwiseGradMoment LagrangianIntermittency.pointwiseGradMoment
  rw [hmap, lintegral_map_equiv]
  apply lintegral_congr_ae
  filter_upwards [Bridge.dirichlet_wellPosed hd hγ hc hP, ae_coeffField hd hγ hc hP] with ω hω hcoeff
  congr 1
  funext ξ
  let hQ := AnomalousScaling.cube_isDomain (0 : Vec d) m
  let a := AnomalousScaling.coeffField ν m (envEquiv ω)
  let ha := AnomalousScaling.coeffField_isUniformlyElliptic hν m (envEquiv ω) hQ.2.1
  have hs := (hω ν m (cube 0 m) ξ.1.ofLp hν
    (by rw [cube_eq]; exact hQ.1) (by rw [cube_eq]; exact hQ.2.1)
    (by rw [cube_eq]; exact hQ.2.2)).1
  rw [cube_eq 0 m, ← funext (hcoeff ν m)] at hs ⊢
  have hg := (Bridge.IsSolution.ae_eq hQ ha hs).2
  have hsub : AnomalousScaling.cube (0 : Vec d) (m - 2) ⊆ AnomalousScaling.cube 0 m :=
    AnomalousScaling.cube_sub_two_subset _ _
  rw [cube_eq]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg] with x hx
  rw [hx, show ∀ v : Vec d, Homogenization.Book.Ch02.vecNorm v = vnorm v from fun _ ↦ rfl]
  rfl


end

end
end IntermittencyChallenge
end
