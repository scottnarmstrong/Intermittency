module

public import SpontaneousStochasticity.Viscous.Data.Analytic
public import SpontaneousStochasticity.Viscous.Data.Bounds
public import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.LocalContrast
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.Geometry
import Algsuperdiff.Section5.Field.LocalSplitBounds

/-! # The explicit freezing radius and its normalized contrast

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/FreezingRadius.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

private def admissibleConstants : Set ℝ :=
  {C | 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    (∀ x : Vec d, vecNorm x < R →
      matrixOperatorNorm (anchoredStream_rough j x) ≤ C * Real.sqrt (1 + Real.log R) ∧
      vecNorm (skewFieldDiv (anchoredStream_smooth j) x) ≤ C * Real.sqrt (1 + Real.log R) ∧
      matrixOperatorNorm (anchoredStream hgamma j x) ≤ C * Real.sqrt R) ∧
    ∀ x y : Vec d, vecNorm x < R → vecNorm y < R → vecNorm (x - y) ≤ 1 / 2 →
      matrixOperatorNorm (anchoredStream hgamma j x - anchoredStream hgamma j y) ≤
        C * Real.sqrt (1 + Real.log R) * Real.rpow (vecNorm (x - y)) (gamma / 2)}

/-- A canonical positive bound constant, obtained from the infimum of all admissible constants. -/
noncomputable def viscousLocalBoundConstant : ℝ :=
  1 + sInf (admissibleConstants hgamma j)

private theorem localBoundConstant_admissible :
    viscousLocalBoundConstant hgamma j ∈ admissibleConstants hgamma j := by
  have hn : (admissibleConstants hgamma j).Nonempty := anchoredStream_split_bounds hgamma j
  have hC : sInf (admissibleConstants hgamma j) < viscousLocalBoundConstant hgamma j := by
    unfold viscousLocalBoundConstant
    linarith
  obtain ⟨a, ha, haC⟩ := exists_lt_of_csInf_lt hn hC
  refine ⟨ha.1.trans haC, fun R hR => ?_⟩
  have hS := Real.sqrt_nonneg (1 + Real.log R)
  have hR' := (ha.2 R hR)
  constructor
  · intro x hx
    obtain ⟨hs, hd, hg⟩ := hR'.1 x hx
    exact ⟨hs.trans (by gcongr), hd.trans (by gcongr), hg.trans (by gcongr)⟩
  · intro x y hx hy hxy
    have hp := Real.rpow_nonneg (vecNorm_nonneg (x - y)) (gamma / 2)
    exact (hR'.2 x y hx hy hxy).trans (by gcongr)

theorem viscousLocalBoundConstant_pos : 0 < viscousLocalBoundConstant hgamma j :=
  (localBoundConstant_admissible hgamma j).1

/-- The common upper bound for both legs on an origin-centred observation ball. -/
theorem viscousLocalBoundConstant_spec {R : ℝ} (hR : 1 ≤ R) {x : Vec d} (hx : vecNorm x < R) :
    matrixOperatorNorm (anchoredStream_rough j x) ≤
        viscousLocalBoundConstant hgamma j * Real.sqrt (1 + Real.log R) ∧
    vecNorm (skewFieldDiv (anchoredStream_smooth j) x) ≤
        viscousLocalBoundConstant hgamma j * Real.sqrt (1 + Real.log R) :=
  let h := ((localBoundConstant_admissible hgamma j).2 R hR).1 x hx
  ⟨h.1, h.2.1⟩

/-- The contrast threshold used with solution Hölder exponent (1/2). -/
@[expose] noncomputable def viscousFreezingDelta (d : ℕ) : ℝ :=
  smallContrastThreshold d (1 / 2 : ℝ)

theorem viscousFreezingDelta_pos (d : ℕ) : 0 < viscousFreezingDelta d := by
  unfold viscousFreezingDelta smallContrastThreshold
  positivity

/-- The amplitude in the freezing radius. -/
@[expose] noncomputable def viscousFreezingAmplitude : ℝ :=
  min (1 / 2 : ℝ) (viscousFreezingDelta d * nu.1 / (1 + 2 * viscousLocalBoundConstant hgamma j))

theorem viscousFreezingAmplitude_pos : 0 < viscousFreezingAmplitude hgamma j nu := by
  have := viscousLocalBoundConstant_pos hgamma j
  have := viscousFreezingDelta_pos d
  have := nu.2
  unfold viscousFreezingAmplitude
  exact lt_min (by norm_num) (by positivity)

theorem viscousFreezingAmplitude_le_half : viscousFreezingAmplitude hgamma j nu ≤ 1 / 2 :=
  min_le_left _ _

/-- The radius on which the normalized frozen matrix is a small perturbation of identity. -/
@[expose] noncomputable def viscousFreezingRadius (x : Vec d) : ℝ :=
  (viscousFreezingAmplitude hgamma j nu / (1 + euclideanNorm x)) ^ (2 / gamma)

theorem viscousFreezingRadius_pos (x : Vec d) : 0 < viscousFreezingRadius hgamma j nu x := by
  have := viscousFreezingAmplitude_pos hgamma j nu
  have := euclideanNorm_nonneg x
  unfold viscousFreezingRadius
  positivity

private theorem freezing_base_le_half (x : Vec d) :
    viscousFreezingAmplitude hgamma j nu / (1 + euclideanNorm x) ≤ 1 / 2 := by
  have ht := euclideanNorm_nonneg x
  exact (div_le_self (viscousFreezingAmplitude_pos hgamma j nu).le
    (by linarith only [ht])).trans (viscousFreezingAmplitude_le_half hgamma j nu)

theorem viscousFreezingRadius_le_half (x : Vec d) :
    viscousFreezingRadius hgamma j nu x ≤ 1 / 2 := by
  have ht := euclideanNorm_nonneg x
  have h := freezing_base_le_half hgamma j nu x
  refine le_trans ?_ h
  unfold viscousFreezingRadius
  have hpow : 1 ≤ 2 / gamma := (le_div_iff₀ hgamma.1).2 (by linarith only [hgamma.2])
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
    (div_nonneg (viscousFreezingAmplitude_pos hgamma j nu).le (by positivity))
    (h.trans (by norm_num)) zero_le_one hpow

theorem viscousFreezingRadius_rpow (x : Vec d) :
    viscousFreezingRadius hgamma j nu x ^ (gamma / 2) =
      viscousFreezingAmplitude hgamma j nu / (1 + euclideanNorm x) := by
  have ht := euclideanNorm_nonneg x
  rw [viscousFreezingRadius,
    ← Real.rpow_mul (div_nonneg (viscousFreezingAmplitude_pos hgamma j nu).le (by positivity)),
    show 2 / gamma * (gamma / 2) = 1 by field_simp [hgamma.1.ne'], Real.rpow_one]

private theorem sqrt_log_freezing_bound {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (1 + Real.log (2 + t)) ≤ 2 * (1 + t) := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 2 + t by positivity)
  have hR : 1 ≤ 2 + t := by linarith only [ht]
  exact ((Real.sqrt_le_sqrt (by linarith only [hlog] : 1 + Real.log (2 + t) ≤ 2 + t)).trans
    (Real.sqrt_le_self_iff.2 (Or.inr hR))).trans (by linarith only [ht])

theorem viscous_vecNorm_eq_euclideanNorm (x : Vec d) : vecNorm x = euclideanNorm x := by
  rw [euclideanNorm, ← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]

private theorem increment_le_delta_mul_nu {x y : Vec d}
    (hy : y ∈ euclideanBall x (viscousFreezingRadius hgamma j nu x)) :
    matrixOperatorNorm (anchoredStream hgamma j y - anchoredStream hgamma j x) ≤
      viscousFreezingDelta d * nu.1 := by
  let t := euclideanNorm x
  let r := viscousFreezingRadius hgamma j nu x
  let C := viscousLocalBoundConstant hgamma j
  let c := viscousFreezingAmplitude hgamma j nu
  have ht : 0 ≤ t := euclideanNorm_nonneg _
  have hr := viscousFreezingRadius_pos hgamma j nu x
  have hrh := viscousFreezingRadius_le_half hgamma j nu x
  have hC : 0 < C := viscousLocalBoundConstant_pos hgamma j
  have hc : 0 < c := viscousFreezingAmplitude_pos hgamma j nu
  have hdist : vecNorm (y - x) < r := by
    rw [viscous_vecNorm_eq_euclideanNorm]
    exact euclideanNorm_sub_lt_of_mem_euclideanBall hr.le hy
  have hyR : vecNorm y < 2 + t := by
    have hy' := Algsuperdiff.Section5.Field.euclideanNorm_lt_streamSplitObservationRadius_of_mem
      hr.le hy
    change euclideanNorm y < 1 + t + r at hy'
    rw [viscous_vecNorm_eq_euclideanNorm]
    linarith only [hy', hrh]
  have hxR : vecNorm x < 2 + t := by rw [viscous_vecNorm_eq_euclideanNorm]; linarith
  have hR : 1 ≤ 2 + t := by linarith only [ht]
  have hmod := ((localBoundConstant_admissible hgamma j).2 (2 + t) hR).2
    y x hyR hxR (hdist.le.trans hrh)
  have hbudget : (1 + 2 * C) * c ≤ viscousFreezingDelta d * nu.1 := by
    have hden : 0 < 1 + 2 * C := by positivity
    have hmin : c ≤ viscousFreezingDelta d * nu.1 / (1 + 2 * C) := min_le_right _ _
    rw [mul_comm]
    exact (le_div_iff₀ hden).1 hmin
  refine hmod.trans ?_
  have hp : Real.rpow (vecNorm (y - x)) (gamma / 2) ≤ r ^ (gamma / 2) :=
    Real.rpow_le_rpow (vecNorm_nonneg (y - x)) hdist.le
      (div_nonneg hgamma.1.le (by norm_num))
  have hp0 := Real.rpow_nonneg (vecNorm_nonneg (y - x)) (gamma / 2)
  have hrp : r ^ (gamma / 2) = c / (1 + t) := viscousFreezingRadius_rpow hgamma j nu x
  calc
    _ ≤ C * (2 * (1 + t)) * r ^ (gamma / 2) := by
      have hs := sqrt_log_freezing_bound ht
      gcongr
    _ = 2 * C * c := by rw [hrp]; field_simp
    _ ≤ (1 + 2 * C) * c :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hc.le
    _ ≤ _ := hbudget

variable [NeZero d] (hd : 2 ≤ d)

/-- Subtracting the frozen skew part leaves a normalized stream increment. -/
theorem viscous_normalizedFrozenCoeff_sub_one (x y : Vec d) :
    normalizedFrozenCoeff nu.1 (viscousAnalyticData hgamma j nu hd).a x y - (1 : Mat d) =
      nu.1⁻¹ • (anchoredStream hgamma j y - anchoredStream hgamma j x) := by
  have hnu : 0 < nu.1 := nu.2
  ext i k
  by_cases hik : i = k
  · subst k
    simp [normalizedFrozenCoeff, viscousAnalyticData_a]
    field_simp [hnu.ne']
    ring
  · simp [normalizedFrozenCoeff, viscousAnalyticData_a, hik]

/-- On the explicit freezing ball, the normalized coefficient is close to identity. -/
theorem viscous_smallContrast (x : Vec d) :
    CoefficientIdentityDistanceLE
      (euclideanBall x (viscousFreezingRadius hgamma j nu x))
      (normalizedFrozenCoeff nu.1 (viscousAnalyticData hgamma j nu hd).a x)
      (viscousFreezingDelta d) := by
  filter_upwards [ae_restrict_mem
    (isOpen_euclideanBall x (viscousFreezingRadius hgamma j nu x)).measurableSet] with y hy
  rw [viscous_normalizedFrozenCoeff_sub_one hgamma j nu hd]
  let K := anchoredStream hgamma j y - anchoredStream hgamma j x
  have hs : HilbertVec.applyMat (nu.1⁻¹ • K) = nu.1⁻¹ • HilbertVec.applyMat K :=
    matrixToHilbertOperatorLinear.map_smul nu.1⁻¹ K
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr nu.2)]
  change nu.1⁻¹ * matrixOperatorNorm K ≤ viscousFreezingDelta d
  exact (inv_mul_le_iff₀ nu.2).2 ((increment_le_delta_mul_nu hgamma j nu hy).trans_eq (mul_comm _ _))

end SpontaneousStochasticity.Viscous
