module

public import AZCondensed.Slopes.Tilt2.LatticeMoment
import AZCondensed.Slopes.Tilt.QuadraticMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Convexity on the nested observation lattice. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem tilt_half_rpow_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 1 ≤ p) (h : 2 * a ≤ b + c) :
    a ^ p ≤ (b ^ p + c ^ p) / 2 := by
  refine (Real.rpow_le_rpow ha (by linarith : a ≤ 1 / 2 * b + 1 / 2 * c) (by linarith)).trans ?_
  have hh := (convexOn_rpow hp).2 hb hc
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  change (1 / 2 * b + 1 / 2 * c) ^ p ≤ 1 / 2 * b ^ p + 1 / 2 * c ^ p at hh
  linarith only [hh]

/-- A pointwise midpoint bound over one observation grid gives the same
midpoint bound for the integrated powers. -/
theorem tilt_lintegral_lattice_rpow_le {n k : ℤ} (hnk : n ≤ k) (z : Vec d)
    {p : ℝ} (hp : 1 ≤ p) (F G H : Ω → Vec d → ℝ)
    (hF : ∀ ω x, 0 ≤ F ω x) (hG : ∀ ω x, 0 ≤ G ω x) (hH : ∀ ω x, 0 ≤ H ω x)
    (h : ∀ i ∈ cellIndex d n k, ∀ ω,
      let x := z + triadicLatticePoint n i
      2 * F ω x ≤ G ω x + H ω x)
    (hGm : ∀ i ∈ cellIndex d n k, AEMeasurable (fun ω ↦ G ω (z + triadicLatticePoint n i)) μ)
    (hHm : ∀ i ∈ cellIndex d n k, AEMeasurable (fun ω ↦ H ω (z + triadicLatticePoint n i)) μ) :
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (fun x ↦ F ω x ^ p)) ∂μ) ≤
      ((∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (fun x ↦ G ω x ^ p)) ∂μ) +
        (∫⁻ ω, ENNReal.ofReal (latticeAverage z n k (fun x ↦ H ω x ^ p)) ∂μ)) / 2 := by
  let G' := fun ω ↦ latticeAverage z n k (fun x ↦ G ω x ^ p)
  let H' := fun ω ↦ latticeAverage z n k (fun x ↦ H ω x ^ p)
  have he (ω : Ω) : latticeAverage z n k (fun x ↦ F ω x ^ p) ≤ (G' ω + H' ω) / 2 := by
    simp only [G', H', TwoLevel.latticeAverage_eq_sum hnk]
    rw [← add_div, ← Finset.sum_add_distrib, div_div, mul_comm (_ : ℝ) 2, ← div_div]
    conv_rhs => rw [Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (3 ^ (d * (k - n).toNat)))
    exact Finset.sum_le_sum fun i hi ↦
      tilt_half_rpow_le (hF _ _) (hG _ _) (hH _ _) hp (h i ((mem_latticeCubeFinset_iff hnk i).1 hi) ω)
  have hG'₀ (ω : Ω) : 0 ≤ G' ω := tilt_latticeAverage_nonneg hnk z fun _ ↦ Real.rpow_nonneg (hG _ _) _
  have hH'₀ (ω : Ω) : 0 ≤ H' ω := tilt_latticeAverage_nonneg hnk z fun _ ↦ Real.rpow_nonneg (hH _ _) _
  have hG' : AEMeasurable G' μ := tilt_latticeAverage_aemeasurable hnk z
    (fun i hi ↦ (hGm i hi).pow_const _)
  have hH' : AEMeasurable H' μ := tilt_latticeAverage_aemeasurable hnk z
    (fun i hi ↦ (hHm i hi).pow_const _)
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (he ω)).trans_eq ?_
  simp_rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (hG'₀ _) (hH'₀ _), div_eq_mul_inv]
  have hGH : AEMeasurable (fun ω ↦ ENNReal.ofReal (G' ω) + ENNReal.ofReal (H' ω)) μ :=
    hG'.ennreal_ofReal.add hH'.ennreal_ofReal
  rw [lintegral_mul_const'' _ hGH, lintegral_add_left' hG'.ennreal_ofReal]

end AZCondensed.Slopes
