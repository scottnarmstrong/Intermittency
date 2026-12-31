module

public import SpontaneousStochasticity.Omit.StationaryAverage
public import SpontaneousStochasticity.Compare.CoefficientOperator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import SpontaneousStochasticity.Riesz.EuclideanProjectionNorm
import SpontaneousStochasticity.Compare.Discharged
import SpontaneousStochasticity.Riesz.SharpStationaryBound
import SpontaneousStochasticity.Riesz.EuclideanNormComparison

/-! # The projected equations for the two omission box estimates -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Compare Riesz EuclideanProjection
open scoped ENNReal InnerProductSpace EuclideanProjection

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The full stationary potential space is orthogonal to the imposed slope. -/
theorem omission_constant_orthogonal (hP : ShellLaw d gamma cstar P)
    (e : HilbertVec d) (c : ShellGradientL2 P)
    (hc : (c : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun _ => e) :
    c ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ := by
  rw [Submodule.mem_orthogonal]
  intro W hW
  rw [real_inner_comm, L2.inner_def]
  calc
    _ = ∫ ω, ⟪e, W ω⟫_ℝ ∂P.toMeasure :=
      integral_congr_ae (hc.mono fun ω hω => congrArg (fun z => ⟪z, W ω⟫_ℝ) hω)
    _ = 0 := by
      rw [integral_inner ((Lp.memLp W).integrable (by norm_num)) e,
        integral_eq_zero_of_mem_shellPotentialSpace hP hW, inner_zero_right]

/-- Projection of the box flux for the base field, with unit-normalized
diffusivity. The normalized residual is the averaged flux minus the
averaged full gradient. This is the projection identity at
sections/05-contraction.tex:276 and its L⁸ estimate. -/
theorem omission_base_flux_projection (hP : ShellLaw d gamma cstar P) (hd : 2 ≤ d)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (e : HilbertVec d) (f Φ r c : ShellGradientL2 P)
    (hf : f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hΦ : Φ ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (hc : (c : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun _ => e)
    (hr : omissionStationaryAverage hP η Φ = r + c + omissionStationaryAverage hP η f)
    (hr₈ : MemLp (⇑r) 8 P.toMeasure) :
    let V := omissionStationaryAverage hP η f
    V = -comparisonProjection P r ∧ MemLp (⇑V) 8 P.toMeasure ∧
      eLpNorm (⇑V) 8 P.toMeasure ≤
        euclideanGradientProjectionLpNorm d 8 * eLpNorm (⇑r) 8 P.toMeasure := by
  intro V
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let R := comparisonProjection P
  have hV : V ∈ S := (omissionStationaryAverage_preserves hP η f).1 hf
  have hR {g : ShellGradientL2 P} (hg : g ∈ Sᗮ) : R g = 0 := by
    change g ∈ R.toLinearMap.ker
    rwa [Submodule.ker_starProjection]
  have hzero := hR ((omissionStationaryAverage_preserves hP η Φ).2 hΦ)
  rw [hr, map_add, map_add, hR (omission_constant_orthogonal hP e c hc),
    add_zero, S.starProjection_eq_self_iff.mpr hV] at hzero
  have heq : V = -R r := eq_neg_of_add_eq_zero_right hzero
  have hp := Riesz.shellPotentialProjection_memLp_eLpNorm_le_LpNorm hd hP
    (p := 8) (by norm_num) r (by simpa only [ENNReal.ofReal_ofNat] using hr₈)
  rw [ENNReal.ofReal_ofNat] at hp
  have hnorm : eLpNorm (⇑V) 8 P.toMeasure = eLpNorm (⇑(R r)) 8 P.toMeasure := by
    rw [heq, eLpNorm_congr_ae (Lp.coeFn_neg (R r)), eLpNorm_neg]
  exact ⟨heq, by simpa only [memLp_iff, hnorm] using hp.1, hnorm.le.trans hp.2⟩

/-- The order-eight bound for a solution of the normalized comparison equation. -/
theorem omission_comparison_solution_moment (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (H V : ShellGradientL2 P) (hH : MemLp (⇑H) 8 P.toMeasure)
    (hV : IsComparisonSolution (clippedUpperBlockOperator hP nu m h h₀ hd hcont hpsi hzero) sign H V) :
    MemLp (⇑V) 8 P.toMeasure ∧ lpNorm (⇑V) 8 P.toMeasure ≤
      (4 / 3) * ‖euclideanGradientProjection64 hd‖ * lpNorm (⇑H) 8 P.toMeasure := by
  obtain ⟨W, _, hW, hbound, hunique, _⟩ := existsUnique_comparison_inverse hP nu m h h₀ hd
    hcont hpsi hzero sign hs 8 (by norm_num) (by norm_num) H
    (by simpa only [ENNReal.ofReal_ofNat] using hH)
  have heq := hunique V hV
  rw [ENNReal.ofReal_ofNat] at hW hbound
  rw [heq]
  refine ⟨hW, hbound.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ lpNorm_nonneg
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← toReal_enorm]
  apply ENNReal.toReal_mono enorm_ne_top
  change euclideanGradientProjectionLpNorm d 8 ≤ _
  simpa only [ENNReal.ofReal_ofNat] using
    Riesz.euclideanGradientProjectionLpNorm_le_norm64 hd (p := 8) (by norm_num) (by norm_num)

/-- The box flux equation at sections/05-contraction.tex:228 gives the
L⁸ comparison estimate. Here the load is scaled by the base diffusivity,
and the two choices of sign are those of the comparison coefficient. -/
theorem omission_comparison_box_inverse (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m h h₀ : ℤ) (hd : 2 ≤ d)
    {psi : ℝ → ℝ} (hcont : Continuous psi) (hpsi : ∀ t ≥ 0, psi t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t ≥ 1, psi t = 0) (sign : ℝ) (hs : |sign| = 1)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (f ftr Φ Φtr H : ShellGradientL2 P)
    (hf : f ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hftr : ftr ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)
    (hΦ : Φ ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (hΦtr : Φtr ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmoduleᗮ)
    (hH : MemLp (⇑H) 8 P.toMeasure) :
    let K := clippedUpperBlockOperator hP nu m h h₀ hd hcont hpsi hzero
    let V := omissionStationaryAverage hP η f - ftr
    omissionStationaryAverage hP η Φ - Φtr = V + sign • shellBoundedCoefficientOperator K V + H →
    MemLp (⇑V) 8 P.toMeasure ∧ lpNorm (⇑V) 8 P.toMeasure ≤
      (4 / 3) * ‖euclideanGradientProjection64 hd‖ * lpNorm (⇑H) 8 P.toMeasure := by
  intro K V hflux
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  have hV : IsComparisonSolution K sign H V := by
    refine ⟨S.sub_mem ((omissionStationaryAverage_preserves hP η f).1 hf) hftr, ?_⟩
    rw [← hflux]
    exact Sᗮ.sub_mem ((omissionStationaryAverage_preserves hP η Φ).2 hΦ) hΦtr
  exact omission_comparison_solution_moment hP nu m h h₀ hd hcont hpsi hzero sign hs H V hH hV

end SpontaneousStochasticity.Omit
