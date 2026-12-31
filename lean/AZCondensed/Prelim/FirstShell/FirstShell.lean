module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.cube
public import Algsuperdiff.Assumptions.ShellField.J2Observable
import AZCondensed.Prelim.AffineFit.ShellMoment
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Cubes.Maximum
import Homogenization.Geometry.CubeMetric
import Homogenization.Geometry.TriadicPartition

/-! Shell derivative maximum and its moment estimate. -/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

/-- M_k(Q), the normalized maximum of the shell and its two derivatives, Section 2.1. -/
noncomputable def shellMaximum (γ : ℝ) (k : ℤ) (Q : Set (Vec d))
    (j : ShellField d) : ℝ≥0∞ :=
  ⨆ x ∈ Q, ENNReal.ofReal ((3 : ℝ) ^ (-(γ * (k : ℝ))) *
    (Book.Ch02.matrixOperatorNorm (j x) +
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv j x) +
      (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x)))

private theorem shellMaximum_measurable (γ : ℝ) (k : ℤ) (Q : Set (Vec d)) :
    Measurable (shellMaximum γ k Q) := by
  unfold shellMaximum
  refine (lowerSemicontinuous_biSup fun x _ ↦ ?_).measurable
  exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
    (((ShellField.continuous_matrixOperatorNorm.comp (ShellField.continuous_eval x)).add
      (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_deriv x)))).add
      (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_secondDeriv x)))))).lowerSemicontinuous

private theorem shellMaximum_closedBall_eq (γ : ℝ) (k m : ℤ) (z : Vec d) (j : ShellField d) :
    shellMaximum γ k (Metric.closedBall z ((3 : ℝ) ^ m / 2)) j =
      ENNReal.ofReal (Prelim.shellNormalizedSup γ k z m j) ∧
    0 ≤ Prelim.shellNormalizedSup γ k z m j := by
  let Q := Metric.closedBall z ((3 : ℝ) ^ m / 2)
  let f : Vec d → ℝ := fun x ↦ Book.Ch02.matrixOperatorNorm (j x) +
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (j.deriv x) +
      (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (j.secondDeriv x)
  have hc : Continuous f :=
    ((ShellField.continuous_matrixOperatorNorm.comp j.1.1.continuous).add
      (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp j.deriv.continuous))).add
      (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp j.secondDeriv.continuous))
  have hQ : Q.Nonempty := ⟨z, Metric.mem_closedBall_self (by positivity)⟩
  have hcompact : IsCompact Q := isCompact_closedBall _ _
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn hQ hc.continuousOn
  have hbound (y : Q) : f y.1 ≤ f x := hmax y.2
  have hbdd : BddAbove (Set.range (fun y : Q ↦ f y.1)) := by
    refine ⟨f x, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hbound y
  have he : (⨆ y : Q, f y.1) = f x := by
    let : Nonempty Q := ⟨⟨x, hx⟩⟩
    exact le_antisymm (ciSup_le hbound) (le_ciSup hbdd ⟨x, hx⟩)
  have hnorm : Prelim.shellNormalizedSup γ k z m j = (3 : ℝ) ^ (-(γ * (k : ℝ))) * f x := by
    change (3 : ℝ) ^ (-γ * (k : ℝ)) * (⨆ y : Q, f y.1) = _
    rw [he, neg_mul]
  have hnon : 0 ≤ f x :=
    add_nonneg (add_nonneg (Book.Ch02.matrixOperatorNorm_nonneg _)
      (mul_nonneg (by positivity) (ShellField.matrixDerivativeNorm_nonneg _)))
      (mul_nonneg (by positivity) (ShellField.matrixSecondDerivativeNorm_nonneg _))
  rw [hnorm]
  refine ⟨?_, mul_nonneg (by positivity) hnon⟩
  change (⨆ y ∈ Q, ENNReal.ofReal ((3 : ℝ) ^ (-(γ * (k : ℝ))) * f y)) = _
  refine le_antisymm (iSup_le fun y ↦ iSup_le fun hy ↦ ?_) ?_
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hmax hy) (by positivity))
  · exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

private theorem shellMaximum_unit_moment (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (z : Vec d) (t : ℝ), 1 ≤ t →
        (∫⁻ ω, (shellMaximum γ k (Metric.closedBall z ((3 : ℝ) ^ k / 2)) (ω k)) ^ t
          ∂M.P.toMeasure) ^ (1 / t) ≤ ENNReal.ofReal (C * Real.sqrt t) := by
  obtain ⟨C, hC, hunit⟩ := Prelim.shellNormalizedSup_unit_moment d
  refine ⟨C, hC, fun M γ cstar hM k z t ht ↦ ?_⟩
  obtain ⟨hi, hb⟩ := hunit M γ cstar hM k z t ht
  let X := fun ω : ℤ → ShellField d ↦ Prelim.shellNormalizedSup γ k z k (ω k)
  have hn (ω : ℤ → ShellField d) : 0 ≤ X ω :=
    (shellMaximum_closedBall_eq γ k k z (ω k)).2
  have he (ω : ℤ → ShellField d) :
      shellMaximum γ k (Metric.closedBall z ((3 : ℝ) ^ k / 2)) (ω k) ^ t =
        ENNReal.ofReal (X ω ^ t) := by
    rw [(shellMaximum_closedBall_eq γ k k z (ω k)).1]
    exact ENNReal.ofReal_rpow_of_nonneg (hn ω) (zero_le_one.trans ht)
  simp_rw [he]
  have hi' : Integrable (fun ω ↦ X ω ^ t) M.P.toMeasure := hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hn ω) _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hn ω) _)
      (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

private theorem shellCover (z : Vec d) (m k : ℤ) :
    ∃ c : Fin (3 ^ (d * (m - k).toNat)) → Vec d, ∀ x ∈ cube z m,
      ∃ i, x ∈ Metric.closedBall (c i) ((3 : ℝ) ^ k / 2) := by
  classical
  let Q := originCube d (max m k)
  let n := (m - k).toNat
  let D := descendantsAtDepth Q n
  have hcard : D.card = 3 ^ (d * n) := by
    rw [descendantsAtDepth_card, pow_mul]
  let e : Fin (3 ^ (d * n)) ≃ D := (Fintype.equivOfCardEq (by simpa using hcard.symm))
  refine ⟨fun i ↦ z + cubeCenter (e i).1, fun x hx ↦ ?_⟩
  have hx' : x - z ∈ openCubeSet Q := by
    rw [mem_openCubeSet_originCube_iff]
    intro i
    have hi := abs_lt.mp (Prelim.mem_cube_iff_coord.mp hx i)
    have hpow : (3 : ℝ) ^ m ≤ (3 : ℝ) ^ max m k :=
      zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
    change -(1 / 2 : ℝ) * (3 : ℝ) ^ max m k < x i - z i ∧
      x i - z i < (1 / 2 : ℝ) * (3 : ℝ) ^ max m k
    constructor <;> linarith only [hi.1, hi.2, hpow]
  obtain ⟨R, hR, hRmem⟩ := exists_mem_descendantsAtDepth_of_mem_cubeSet n
    (openCubeSet_subset_cubeSet Q hx')
  have hs : R.scale = k := by
    have h := scale_eq_sub_of_mem_descendantsAtDepth hR
    change R.scale = max m k - (n : ℤ) at h
    dsimp [n] at h
    omega
  have hr := cubeSet_subset_closedBall R hRmem
  rw [Metric.mem_closedBall, cubeRadius, cubeScaleFactor, hs] at hr
  refine ⟨e.symm ⟨R, hR⟩, ?_⟩
  change dist x (z + cubeCenter (e (e.symm ⟨R, hR⟩)).1) ≤ _
  rw [e.apply_symm_apply, dist_eq_norm]
  rw [dist_eq_norm] at hr
  rw [show x - (z + cubeCenter R) = x - z - cubeCenter R by abel]
  linarith only [hr]

/-- Equation (2.5). -/
theorem shellMaximum_moment_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
    ∀ (z : Vec d) (m k : ℤ) (q : ℝ), 1 ≤ q →
      (∫⁻ ω, (shellMaximum γ k (cube z m) (ω k)) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * (Real.sqrt q + Real.sqrt ((max (m - k) 0 : ℤ) : ℝ))) := by
  obtain ⟨C, hC, hunit⟩ := shellMaximum_unit_moment d
  refine ⟨3 * C * (1 + Real.sqrt d), by positivity, ?_⟩
  intro γ cstar M hM z m k q hq
  let n := (m - k).toNat
  let N := 3 ^ (d * n)
  let t : ℝ := q + (d * n : ℕ)
  have hqt : q ≤ t := le_add_of_nonneg_right (by positivity)
  have ht : 1 ≤ t := hq.trans hqt
  obtain ⟨c, hc⟩ := shellCover z m k
  let W : Fin N → (ℤ → ShellField d) → ℝ≥0∞ := fun i ω ↦
    shellMaximum γ k (Metric.closedBall (c i) ((3 : ℝ) ^ k / 2)) (ω k)
  have hW (i : Fin N) : Measurable (W i) :=
    (shellMaximum_measurable γ k _).comp (ShellField.measurable_shellCoordinate k)
  have hmax (ω : ℤ → ShellField d) : shellMaximum γ k (cube z m) (ω k) ≤ ⨆ i, W i ω := by
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    obtain ⟨i, hi⟩ := hc x hx
    refine le_trans ?_ (le_iSup (fun i ↦ W i ω) i)
    change _ ≤ shellMaximum γ k (Metric.closedBall (c i) ((3 : ℝ) ^ k / 2)) (ω k)
    unfold shellMaximum
    exact le_iSup_of_le x (le_iSup_of_le hi le_rfl)
  have h := Prelim.moment_iSup_le (μ := M.P.toMeasure) hq hqt W hW
  have hN : (N : ℝ≥0∞) ^ (1 / t) ≤ ENNReal.ofReal 3 := by
    have hexp : ((d * n : ℕ) : ℝ) * (1 / t) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (zero_lt_one.trans_le ht)]
      dsimp [t]
      linarith only [hq]
    dsimp [N]
    push_cast
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (by norm_num)
  have hsqrt : Real.sqrt t ≤ (1 + Real.sqrt d) * (Real.sqrt q + Real.sqrt n) := by
    have hsum : Real.sqrt t ≤ Real.sqrt q + Real.sqrt ((d : ℝ) * n) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h1 := Real.sq_sqrt (show 0 ≤ q by linarith only [hq])
      have h2 := Real.sq_sqrt (show 0 ≤ (d : ℝ) * n by positivity)
      have h3 := mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg ((d : ℝ) * n))
      dsimp [t]
      push_cast
      nlinarith only [h1, h2, h3]
    rw [Real.sqrt_mul (by positivity)] at hsum
    refine hsum.trans ?_
    have h1 := mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg q)
    have h2 := Real.sqrt_nonneg (n : ℝ)
    nlinarith only [h1, h2]
  have hn : (n : ℝ) = ((max (m - k) 0 : ℤ) : ℝ) := by
    exact_mod_cast (show (n : ℤ) = max (m - k) 0 by dsimp [n]; omega)
  calc
    _ ≤ (∫⁻ ω, (⨆ i, W i ω) ^ q ∂M.P.toMeasure) ^ (1 / q) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
        ENNReal.rpow_le_rpow (hmax ω) (zero_le_one.trans hq)) (by positivity)
    _ ≤ (N : ℝ≥0∞) ^ (1 / t) * (⨆ i, (∫⁻ ω, W i ω ^ t ∂M.P.toMeasure) ^ (1 / t)) :=
      h.1.trans h.2
    _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (C * Real.sqrt t) :=
      mul_le_mul' hN (iSup_le fun i ↦ hunit M γ cstar hM k (c i) t ht)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← hn]
      apply ENNReal.ofReal_le_ofReal
      calc
        3 * (C * Real.sqrt t) = 3 * C * Real.sqrt t := by ring
        _ ≤ 3 * C * ((1 + Real.sqrt d) * (Real.sqrt q + Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
        _ = _ := by ring

end AZCondensed
