module

public import SpontaneousStochasticity.Compare.WeakDerivative
public import SpontaneousStochasticity.Compare.WeakCompactness
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Extraction and identification of a stationary spatial derivative -/

public section

namespace SpontaneousStochasticity.Compare

open Homogenization Grad MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem comparison_coordinate_pullback (hP : ShellLaw d gamma cstar P)
    (L : HilbertVec d →L[ℝ] ℝ) (y : Vec d) (F : ShellGradientL2 P) :
    L.compLpL 2 P.toMeasure (comparisonPullback hP y F) =
      comparisonPullback hP y (L.compLpL 2 P.toMeasure F) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (comparisonPullback hP y F), ae_comparisonPullback hP y F,
    ae_comparisonPullback hP y (L.compLpL 2 P.toMeasure F),
    (Shell.measurePreserving_translate hP y).quasiMeasurePreserving.ae_eq_comp (L.coeFn_compLpL F)]
    with j h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  rfl

private theorem comparison_coordinate_difference (hP : ShellLaw d gamma cstar P)
    (L : HilbertVec d →L[ℝ] ℝ) (y : Vec d) (δ : ℝ) (F : ShellGradientL2 P) :
    L.compLpL 2 P.toMeasure (comparisonDifferenceQuotient hP y δ F) =
      comparisonDifferenceQuotient hP y δ (L.compLpL 2 P.toMeasure F) := by
  simp only [comparisonDifferenceQuotient, map_smul, map_sub, comparison_coordinate_pullback]

/-- A uniform short-step L³² bound on a stationary difference quotient
produces a stationary weak derivative, with the same bound and one event
for all its scalar components and all spatial cubes. -/
theorem exists_comparison_spatial_derivative (hP : ShellLaw d gamma cstar P)
    (F : ShellGradientL2 P) (i : Fin d) {r : ℝ} (hr : 0 < r) (M : ℝ≥0)
    (hbound : ∀ δ : ℝ, δ ≠ 0 → |δ| < r →
      eLpNorm (⇑(comparisonDifferenceQuotient hP (δ • basisVec i) δ F)) 32 P.toMeasure ≤ M) :
    ∃ Z : ShellGradientL2 P, MemLp (⇑Z) 32 P.toMeasure ∧
      eLpNorm (⇑Z) 32 P.toMeasure ≤ M ∧
      ∀ᵐ j ∂P.toMeasure, ∀ (k : Fin d) (N : ℕ+),
        HasWeakPartialDerivOn (triadicCube d N) i
          (fun x => shellRealization (⇑F) j x k) (fun x => shellRealization (⇑Z) j x k) := by
  let δ (n : ℕ) := min r 1 / ((n : ℝ) + 2)
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have H := (tendsto_const_div_atTop_nhds_zero_nat (min r 1) :
      Tendsto (fun n : ℕ => min r 1 / (n : ℝ)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 2)
    refine H.congr' (Eventually.of_forall fun n => ?_)
    change min r 1 / ((n + 2 : ℕ) : ℝ) = min r 1 / ((n : ℝ) + 2)
    rw [Nat.cast_add, Nat.cast_ofNat]
  have hδp (n : ℕ) : 0 < δ n := div_pos (lt_min hr zero_lt_one) (by positivity)
  have hδr (n : ℕ) : |δ n| < r := by
    rw [abs_of_pos (hδp n)]
    change min r 1 / ((n : ℝ) + 2) < r
    exact (div_lt_self (lt_min hr zero_lt_one) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_le (min_le_left _ _)
  have hδ1 (n : ℕ) : |δ n| ≤ 1 := by
    rw [abs_of_pos (hδp n)]
    change min r 1 / ((n : ℝ) + 2) ≤ 1
    exact (div_le_self (lt_min hr zero_lt_one).le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (min_le_right _ _)
  let v (n : ℕ) := comparisonDifferenceQuotient hP (δ n • basisVec i) (δ n) F
  obtain ⟨Z, φ, hφ, hZ, hZn, hweak⟩ :=
    exists_comparison_weakL2_subseq_preserving_moment (by norm_num : (2 : ℝ≥0∞) ≤ 32)
      v M (fun n => hbound (δ n) (hδp n).ne' (hδr n))
  refine ⟨Z, hZ, hZn, ae_all_iff.mpr fun k => ?_⟩
  let ℓ : HilbertVec d →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
  let L := ℓ.compLpL 2 P.toMeasure
  have hw (A : Lp ℝ 2 P.toMeasure →L[ℝ] ℝ) :
      Tendsto (fun n => A (comparisonDifferenceQuotient hP (δ (φ n) • basisVec i) (δ (φ n)) (L F)))
        atTop (𝓝 (A (L Z))) := by
    have h := hweak (A.comp L)
    simpa only [ContinuousLinearMap.comp_apply, L, v, comparison_coordinate_difference] using h
  have hsp := ae_comparison_weak_derivative hP (L F) (L Z) i
    (hδt.comp hφ.tendsto_atTop) (fun n => (hδp (φ n)).ne') (fun n => hδ1 (φ n)) hw
  have heF := ae_ae_shellRealization_congr hP (ℓ.coeFn_compLpL F)
  have heZ := ae_ae_shellRealization_congr hP (ℓ.coeFn_compLpL Z)
  filter_upwards [hsp, heF, heZ] with j hj hF hZ
  intro N ψ hψ hcs hsub
  have hF' := ae_restrict_of_ae hF (s := (triadicCube d N : Set (Vec d)))
  have hZ' := ae_restrict_of_ae hZ (s := (triadicCube d N : Set (Vec d)))
  have h₁ := integral_congr_ae (hF'.mono fun x hx =>
    congrArg (fun t => t * fderiv ℝ ψ x (basisVec i)) hx)
  have h₂ := integral_congr_ae (hZ'.mono fun x hx => congrArg (fun t => t * ψ x) hx)
  exact h₁.symm.trans ((hj N ψ hψ hcs hsub).trans (congrArg Neg.neg h₂))

end SpontaneousStochasticity.Compare
