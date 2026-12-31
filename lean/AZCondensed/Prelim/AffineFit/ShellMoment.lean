module

public import AZCondensed.Frozen.Defs.IsShellModel
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section3.Provider.Stream.ShellBounds
import Homogenization.Probability.IndependentSums.GammaSigma.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! # Gaussian moments of the normalized one-shell supremum -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream
open Homogenization.Book.Ch02
open scoped ENNReal

namespace AZCondensed.Prelim

variable {d : ℕ}

noncomputable section

/-- The normalized derivative supremum (M_k) of a shell on the closed cube
of centre `z` and side `3^m` (Section 2.1). The supremum norm on `Vec d` makes this cube the closed
ball of radius `3^m / 2`. -/
@[expose] def shellNormalizedSup (γ : ℝ) (k : ℤ) (z : Vec d) (m : ℤ) (j : ShellField d) : ℝ :=
  (3 : ℝ) ^ (-γ * (k : ℝ)) *
    ⨆ x : Metric.closedBall z ((3 : ℝ) ^ m / 2),
      matrixOperatorNorm (j x.1) +
        (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (j.deriv x.1) +
        (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (j.secondDeriv x.1)

private theorem shellSup_bdd (k m : ℤ) (z : Vec d) (j : ShellField d) :
    BddAbove (Set.range (fun x : Metric.closedBall z ((3 : ℝ) ^ m / 2) ↦
      matrixOperatorNorm (j x.1) +
        (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (j.deriv x.1) +
        (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (j.secondDeriv x.1))) := by
  let f : Vec d → ℝ := fun x ↦ matrixOperatorNorm (j x) +
        (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (j.deriv x) +
        (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (j.secondDeriv x)
  have hc : Continuous f :=
    ((ShellField.continuous_matrixOperatorNorm.comp j.1.1.continuous).add
      (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp j.deriv.continuous))).add
      (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous))
  have hb := (isCompact_closedBall z ((3 : ℝ) ^ m / 2)).image hc
  change BddAbove (Set.range (fun x : Metric.closedBall z ((3 : ℝ) ^ m / 2) ↦ f x.1))
  rw [← Set.image_eq_range]
  exact hb.bddAbove

private theorem shellSup_measurable (γ : ℝ) (k m : ℤ) (z : Vec d) :
    Measurable (shellNormalizedSup γ k z m) := by
  unfold shellNormalizedSup
  refine measurable_const.mul ?_
  exact (lowerSemicontinuous_ciSup (shellSup_bdd k m z) fun x ↦
    (((ShellField.continuous_matrixOperatorNorm.comp (ShellField.continuous_eval x.1)).add
      (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_deriv x.1)))).add
      (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_secondDeriv x.1)))).lowerSemicontinuous).measurable

private theorem shellSup_nonneg (γ : ℝ) (k m : ℤ) (z : Vec d) (j : ShellField d) :
    0 ≤ shellNormalizedSup γ k z m j := by
  have hr : 0 ≤ (3 : ℝ) ^ m / 2 := by positivity
  let x : Metric.closedBall z ((3 : ℝ) ^ m / 2) := ⟨z, Metric.mem_closedBall_self hr⟩
  have hb := le_ciSup (shellSup_bdd k m z j) x
  have hn := add_nonneg
    (add_nonneg (matrixOperatorNorm_nonneg (j z)) (mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ k)
      (ShellField.matrixDerivativeNorm_nonneg (j.deriv z))))
    (mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (2 * k))
      (ShellField.matrixSecondDerivativeNorm_nonneg (j.secondDeriv z)))
  exact mul_nonneg (by positivity) (hn.trans hb)

private theorem shellSum_le_j2_closed_unit (hd : 1 ≤ d) (j : ShellField d)
    {x : Vec d} (hx : x ∈ Metric.closedBall (0 : Vec d) (1 / 2)) :
    matrixOperatorNorm (j x) + ShellField.matrixDerivativeNorm (j.deriv x) +
      ShellField.matrixSecondDerivativeNorm (j.secondDeriv x) ≤ ShellField.j2Observable d j := by
  let f : Vec d → ℝ := fun y ↦ matrixOperatorNorm (j y) +
    ShellField.matrixDerivativeNorm (j.deriv y) + ShellField.matrixSecondDerivativeNorm (j.secondDeriv y)
  have hc : Continuous f :=
    ((ShellField.continuous_matrixOperatorNorm.comp j.1.1.continuous).add
      (ShellField.matrixDerivativeNorm_continuous.comp j.deriv.continuous)).add
      (ShellField.matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous)
  have hclosed : IsClosed {y | f y ≤ ShellField.j2Observable d j} :=
    isClosed_le hc continuous_const
  have hsub : Metric.ball (0 : Vec d) (1 / 2) ⊆ {y | f y ≤ ShellField.j2Observable d j} := by
    intro y hy
    have hy' : y ∈ openCubeSet (originCube d 0) := by
      rw [mem_openCubeSet_originCube_iff]
      rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)] at hy
      intro i
      simpa [Real.dist_eq, abs_lt] using hy i
    change f y ≤ ShellField.j2Observable d j
    have h1 := ShellField.matrixOperatorNorm_apply_le_unitCubeValueNorm j ⟨y, hy'⟩
    have h2 := matrixDerivativeNorm_deriv_le_unitCubeDerivNorm j hy'
    have h3 := matrixSecondDerivativeNorm_secondDeriv_le_unitCubeSecondDerivNorm j hy'
    exact (add_le_add (add_le_add h1 h2) h3).trans (by
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hs : 1 ≤ √(d : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd'
      rw [ShellField.j2Observable]
      exact add_le_add (add_le_add le_rfl (le_mul_of_one_le_left
        (ShellField.unitCubeDerivNorm_nonneg _) hs)) (le_mul_of_one_le_left
        (ShellField.unitCubeSecondDerivNorm_nonneg _) hd'))
  rw [← closure_ball _ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hx
  exact closure_minimal hsub hclosed hx

private theorem shellSup_scaled_le (hd : 1 ≤ d) (γ : ℝ) (k : ℤ)
    (z : Vec d) (j : ShellField d) :
    shellNormalizedSup γ k z k (ShellField.triadicScale γ k j) ≤
      ShellField.j2Observable d (ShellField.translate (((3 : ℝ) ^ k)⁻¹ • z) j) := by
  let s : ℝ := (3 : ℝ) ^ k
  let a : ℝ := (3 : ℝ) ^ (γ * (k : ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  let J := ShellField.translate (s⁻¹ • z) j
  let S := ShellField.triadicScale γ k j
  have hpt (x : Metric.closedBall z (s / 2)) :
      matrixOperatorNorm (S x.1) + s * ShellField.matrixDerivativeNorm (S.deriv x.1) +
        s ^ 2 * ShellField.matrixSecondDerivativeNorm (S.secondDeriv x.1) ≤
      a * ShellField.j2Observable d J := by
    let y : Vec d := s⁻¹ • (x.1 - z)
    have hy : y ∈ Metric.closedBall (0 : Vec d) (1 / 2) := by
      have hx := Metric.mem_closedBall.mp x.2
      rw [dist_eq_norm] at hx
      rw [Metric.mem_closedBall, dist_zero_right, show y = s⁻¹ • (x.1 - z) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_inv_mul, div_le_iff₀ hs]
      linarith only [hx]
    have hyz : y + s⁻¹ • z = s⁻¹ • x.1 := by rw [← smul_add, sub_add_cancel]
    have hbound := shellSum_le_j2_closed_unit hd J hy
    change matrixOperatorNorm (J y) + ShellField.matrixDerivativeNorm (J.deriv y) +
      ShellField.matrixSecondDerivativeNorm (J.secondDeriv y) ≤ _ at hbound
    simp only [J, ShellField.translate_apply, ShellField.translate_deriv,
      ShellField.translate_secondDeriv, hyz] at hbound
    have hv (A : Mat d) : matrixOperatorNorm (a • A) = a * matrixOperatorNorm A := by
      change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (a • A)‖ =
        a * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖
      rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le]
    change matrixOperatorNorm ((ShellField.scale a (ShellField.spatialScale s⁻¹ j)) x.1) +
      s * ShellField.matrixDerivativeNorm ((ShellField.scale a (ShellField.spatialScale s⁻¹ j)).deriv x.1) +
      s ^ 2 * ShellField.matrixSecondDerivativeNorm ((ShellField.scale a (ShellField.spatialScale s⁻¹ j)).secondDeriv x.1) ≤ _
    rw [ShellField.scale_apply, ShellField.spatialScale_apply, hv,
      ShellField.scale_deriv, ShellField.spatialScale_deriv,
      matrixDerivativeNorm_smul_of_nonneg ha.le, matrixDerivativeNorm_smul_of_nonneg (inv_nonneg.mpr hs.le),
      ShellField.scale_secondDeriv, ShellField.spatialScale_secondDeriv,
      matrixSecondDerivativeNorm_smul_of_nonneg ha.le, matrixSecondDerivativeNorm_smul_of_nonneg (sq_nonneg _)]
    calc
      _ = a * (matrixOperatorNorm (j (s⁻¹ • x.1)) +
        ShellField.matrixDerivativeNorm (j.deriv (s⁻¹ • x.1)) +
        ShellField.matrixSecondDerivativeNorm (j.secondDeriv (s⁻¹ • x.1))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound ha.le
  have hpow : (3 : ℝ) ^ (2 * k) = s ^ 2 := by rw [show 2 * k = k * 2 by ring, zpow_mul, zpow_ofNat]
  have hnorm : (3 : ℝ) ^ (-γ * (k : ℝ)) = a⁻¹ := by rw [neg_mul, Real.rpow_neg (by norm_num)]
  rw [shellNormalizedSup, hpow, hnorm]
  have : Nonempty (Metric.closedBall z (s / 2)) :=
    ⟨⟨z, Metric.mem_closedBall_self (by positivity)⟩⟩
  rw [inv_mul_le_iff₀ ha]
  exact ciSup_le hpt

private theorem shellSup_tail_of_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (he : Measure.map X μ = Measure.map Y μ')
    (hTail : IndependentSums.IsBigOWith μ' (IndependentSums.gammaSigma 2) Y 1) :
    IndependentSums.IsBigOWith μ (IndependentSums.gammaSigma 2) X 1 := by
  rw [IndependentSums.isBigOWith_gammaSigma_iff] at hTail ⊢
  intro u hu
  have hS : MeasurableSet {v : ℝ | 1 * u < v} := measurableSet_lt measurable_const measurable_id
  have he' := congrArg (fun m : Measure ℝ ↦ m {v | 1 * u < v}) he
  rw [Measure.map_apply hX hS, Measure.map_apply hY hS] at he'
  change (μ (X ⁻¹' {v | 1 * u < v})).toReal ≤ _
  rw [he']
  exact hTail hu

/-- Equation (2.5) (unit tail). On every closed cube of side `3^k`, the normalized one-shell
supremum has finite moments of order `t ≥ 1` with norm bounded by `C √t`. -/
theorem shellNormalizedSup_unit_moment (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (z : Vec d) (t : ℝ), 1 ≤ t →
        let X := fun ω ↦ shellNormalizedSup γ k z k (ω k)
        Integrable (fun ω ↦ (X ω) ^ t) M.P.toMeasure ∧
        (∫ ω, (X ω) ^ t ∂M.P.toMeasure) ^ (1 / t) ≤ C * √t := by
  refine ⟨IndependentSums.gammaMomentConst 2, IndependentSums.gammaMomentConst_pos (by norm_num), ?_⟩
  intro M γ cstar hM k z t ht X
  have hγ : M.gamma = γ := hM.1
  let F := shellNormalizedSup γ k z k
  let y : Vec d := ((3 : ℝ) ^ k)⁻¹ • z
  let G := fun j : ShellField d ↦ ShellField.j2Observable d (ShellField.translate y j)
  have hF : Measurable F := shellSup_measurable γ k k z
  have hX : Measurable X := hF.comp (ShellField.measurable_shellCoordinate k)
  have hG : Measurable G := (ShellField.j2Observable_measurable d).comp (ShellField.measurable_translate y)
  have hmap := Cutoff.map_shellObservable_eq_zero_triadicScale M k F hF
  rw [hγ] at hmap
  have hmapG := Cutoff.map_zeroObservable_translate_eq M y (ShellField.j2Observable d)
    (ShellField.j2Observable_measurable d)
  have hTailG := shellSup_tail_of_map_eq hG (ShellField.j2Observable_measurable d)
    hmapG (isBigOWith_gammaSigma_zeroShell_j2Observable M)
  have hd : 1 ≤ d := by have := M.shellPrefix.dimension; omega
  have hY := hTailG.of_le (shellSup_scaled_le hd γ k z)
  have hTail := shellSup_tail_of_map_eq hX (hF.comp (ShellField.measurable_triadicScale γ k)) hmap hY
  have hn (ω : ℤ → ShellField d) : 0 ≤ X ω := shellSup_nonneg γ k k z (ω k)
  refine ⟨IndependentSums.integrable_rpow_of_isBigOWith_gammaSigma (by norm_num) (by norm_num)
    ht hn hX.aemeasurable hTail, ?_⟩
  have hbound := IndependentSums.integral_rpow_le_of_isBigOWith_gammaSigma (by norm_num) (by norm_num)
    ht hn hX.aemeasurable hTail
  have hnn : 0 ≤ ∫ ω, X ω ^ t ∂M.P.toMeasure := integral_nonneg fun ω ↦ Real.rpow_nonneg (hn ω) _
  have hC : 0 ≤ IndependentSums.gammaMomentConst 2 * t ^ ((2 : ℝ)⁻¹) * 1 :=
    mul_nonneg (mul_nonneg (IndependentSums.gammaMomentConst_pos (by norm_num)).le
      (Real.rpow_nonneg (by linarith) _)) zero_le_one
  have hp := Real.rpow_le_rpow hnn hbound (by positivity : 0 ≤ 1 / t)
  rw [← Real.rpow_mul hC, show t * (1 / t) = 1 by field_simp, Real.rpow_one, mul_one,
    show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hp
  exact hp

end

end AZCondensed.Prelim
