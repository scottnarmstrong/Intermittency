module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Prelim.Defs.Error
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.FirstOrder.Moments.Response
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import Algsuperdiff.Section3.Provider.Tail.TailSqrt
import Algsuperdiff.Section4.Provider.BoundsEaL.MomentSplitter
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moment of the homogenization factor in the inner-gradient estimate

The (L^2) moment of `(1 + ℰ_{s/8})^7` from AZ Lemma `l.fo.mean`
(source `sections/13-first-order.tex:499`), using the two-term tail of Lemma `l.pre.homog`(a).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.BoundsEaL
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The factor `(1 + ℰ_{s/8})^7` has bounded (L^2) norm at the matching cutoff. -/
theorem exists_inner_gradient_factor_moment (d : ℕ) [NeZero d] {cstar s : ℝ}
    (hcstar : 0 < cstar) (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ B γ₀ : ℝ, 0 < B ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → 64 * γ ≤ s → ∀ (l : ℤ) (x : Vec d),
        MemLp (fun ω ↦ (1 + homogErrorS (s / 8) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)) ^ 7)
          2 M.P.toMeasure ∧
        eLpNorm (fun ω ↦ (1 + homogErrorS (s / 8) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)) ^ 7)
          2 M.P.toMeasure ≤ ENNReal.ofReal B := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := AnomalousScaling.Prelim.homogErrorS_tail_and_moment d cstar hcstar
  let A := C * (s / 8)⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  let B := gammaTwoHalfMomentBound 14 A 1
  have hB : 0 ≤ B := gammaTwoHalfMomentBound_nonneg hA.le zero_le_one
  refine ⟨(1 + B) ^ 7, γ₀, by positivity, hγ₀, ?_⟩
  intro γ M hM hR hγle h64 l x
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγle.trans (hγ₀.2.trans (by norm_num))
  let μ := M.P.toMeasure
  let E := fun ω ↦ homogErrorS (s / 8) 1 x l (coeffField M.nu l ω).toFun (sigmaBar M l)
  have he : Measurable E :=
    foMeasurable_homogErrorS M l x l (by linarith only [hs]) (Annealed.sigmaBar M l).2
  have he0 (ω) : 0 ≤ E ω := homogErrorS_nonneg (by linarith only [hs]) ..
  obtain ⟨Y, Z, hy, hz, hdom, hyt, hzt⟩ := (H γ M hM hR hγle l (s / 8)
    ⟨by linarith only [h64], by linarith only [hs8]⟩ 1 (one_mem _) x).1
  let Y' := fun ω ↦ max 0 (Y ω)
  let Z' := fun ω ↦ max 0 (Z ω)
  let X := fun ω ↦ Y' ω + Z' ω
  have hx0 (ω) : 0 ≤ X ω := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hy' : Measurable Y' := measurable_const.max hy
  have hz' : Measurable Z' := measurable_const.max hz
  have htY : IsBigOWith μ (gammaSigma 2) Y' A := by
    refine (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero (by positivity) hyt).mono_scale ?_
    exact mul_le_of_le_one_right hA.le (Real.sqrt_le_one.2 hγ1)
  have htZ : IsBigOWith μ (gammaSigma (1 / 2)) Z' 1 := by
    refine (Algsuperdiff.Section3.Provider.Tail.isBigOWith_max_zero (Real.exp_pos _) hzt).mono_scale ?_
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have ht : Probability.IsTwoTermBigOWith μ (gammaSigma 2) (gammaSigma (1 / 2)) X A 1 :=
    ⟨Y', Z', Probability.isAdmissibleTail_gammaSigma (by norm_num),
      Probability.isAdmissibleTail_gammaSigma (by norm_num), hA, one_pos, hy'.add hz',
      hy', hz', fun _ ↦ le_rfl, htY, htZ⟩
  have hlin := lintegral_rpow_le_of_twoTerm_gammaTwoHalf (p := 14)
    (F := fun ω ↦ ENNReal.ofReal (E ω)) (R := B) (by norm_num) hx0 ht
    (hdom.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal (hω.trans
      (add_le_add (le_max_right _ _) (le_max_right _ _)))) le_rfl
  have hE : eLpNorm E 14 μ ≤ ENNReal.ofReal B := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) he.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    simp only [Real.enorm_of_nonneg (he0 _)]
    refine (ENNReal.rpow_le_rpow hlin (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  have hsum : eLpNorm (fun ω ↦ 1 + E ω) 14 μ ≤ ENNReal.ofReal (1 + B) := by
    rw [ENNReal.ofReal_add zero_le_one hB, ENNReal.ofReal_one]
    exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 14)).trans
      (add_le_add (by
        rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by simp), enorm_one, measure_univ,
          ENNReal.one_rpow, mul_one]) hE)
  have hMeas : AEStronglyMeasurable (fun ω ↦ (1 : ℝ) + E ω) μ :=
    (measurable_const.add he).aestronglyMeasurable
  have hP : eLpNorm (fun ω ↦ (1 + E ω) ^ 7) 2 μ ≤ ENNReal.ofReal ((1 + B) ^ 7) := by
    have h := eLpNorm_norm_rpow (p := 2) (q := 7) _ hMeas (by norm_num)
    have hnorm (ω) : ‖1 + E ω‖ = 1 + E ω :=
      Real.norm_of_nonneg (add_nonneg zero_le_one (he0 ω))
    simp only [hnorm] at h
    norm_num [ENNReal.ofReal_ofNat, Real.rpow_natCast, ENNReal.rpow_natCast] at h
    rw [h, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' hsum 7
  exact ⟨memLp_iff.2 (hP.trans_lt ENNReal.ofReal_lt_top), hP⟩

end AnomalousScaling.FirstOrder
