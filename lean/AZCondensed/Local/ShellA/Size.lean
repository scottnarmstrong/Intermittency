module

public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section3.Provider.Stream.ShellDerivativeControl
public import Algsuperdiff.Section3.Provider.Stream.ShellSum
import AZCondensed.Prelim.FirstShell.FirstShell
import AZCondensed.Prelim.Cubes.Geometry
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! # The value and derivative norms of the fresh field

The shellwise triangle bounds use ABK's derivative-norm API, as in
`AnomalousScaling/LocalStability/Est/Shell.lean`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section5.Support
open scoped ENNReal

namespace AZCondensed.Local

variable {d : ℕ}

private theorem measurable_shell_maximum (γ : ℝ) (k : ℤ) (W : Set (Vec d)) :
    Measurable (fun ω : ℤ → ShellField d ↦ shellMaximum γ k W (ω k)) := by
  refine ((show LowerSemicontinuous (shellMaximum γ k W) from ?_).measurable).comp
    (ShellField.measurable_shellCoordinate k)
  unfold shellMaximum
  refine lowerSemicontinuous_biSup fun x _ ↦ ?_
  exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
    (((ShellField.continuous_matrixOperatorNorm.comp
      (ShellField.continuous_eval x)).add
      (continuous_const.mul (ShellField.matrixDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_deriv x)))).add
      (continuous_const.mul (ShellField.matrixSecondDerivativeNorm_continuous.comp
        (ShellField.continuous_eval_secondDeriv x)))))).lowerSemicontinuous

private theorem fresh_field_size_le_sum (M : ABKModel d) (γ : ℝ) (z : Vec d) (L m : ℤ)
    (ω : ℤ → ShellField d) :
    let T := ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
    ENNReal.ofReal ((sigmaBar M L)⁻¹ * (Cutoff.localCubeControl m T +
      (3 : ℝ) ^ L * localCubeDerivNorm m T + (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m T)) ≤
      ENNReal.ofReal (3 * (sigmaBar M L)⁻¹) *
        ∑ k ∈ Finset.Ioc L m, ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) *
          shellMaximum γ k (cube z m) (ω k) := by
  intro K
  let I := Finset.Ioc L m
  let j := ShellField.sum I ω
  let F (k : ℤ) := ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) *
      shellMaximum γ k (cube z m) (ω k)
  let B : ℝ≥0∞ := ∑ k ∈ I, F k
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  change ENNReal.ofReal ((sigmaBar M L)⁻¹ *
    (Cutoff.localCubeControl m K + (3 : ℝ) ^ L * localCubeDerivNorm m K +
      (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m K)) ≤
      ENNReal.ofReal (3 * (sigmaBar M L)⁻¹) * B
  by_cases hB : B = ⊤
  · rw [hB, ENNReal.mul_top (by positivity)]
    exact le_top
  have hF (k : ℤ) (hk : k ∈ I) : F k ≠ ⊤ :=
    ne_top_of_le_ne_top hB (Finset.single_le_sum (fun _ _ ↦ zero_le) hk)
  have h3 (k : ℤ) (hk : k ∈ I) : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ k :=
    zpow_le_zpow_right₀ (by norm_num) (Finset.mem_Ioc.1 hk).1.le
  have hshell (k : ℤ) (hk : k ∈ I) (y : Vec d) (hy : y ∈ cube z m) :
      matrixOperatorNorm (ω k y) +
        (3 : ℝ) ^ L * ShellField.matrixDerivativeNorm ((ω k).deriv y) +
        (3 : ℝ) ^ (2 * L) * ShellField.matrixSecondDerivativeNorm ((ω k).secondDeriv y) ≤
          (F k).toReal := by
    let A := matrixOperatorNorm (ω k y)
    let D := ShellField.matrixDerivativeNorm ((ω k).deriv y)
    let H := ShellField.matrixSecondDerivativeNorm ((ω k).secondDeriv y)
    have hD : 0 ≤ D := ShellField.matrixDerivativeNorm_nonneg _
    have hH : 0 ≤ H := ShellField.matrixSecondDerivativeNorm_nonneg _
    have h3' : (3 : ℝ) ^ (2 * L) ≤ (3 : ℝ) ^ (2 * k) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := (Finset.mem_Ioc.1 hk).1; omega)
    have hc : ENNReal.ofReal (A + (3 : ℝ) ^ k * D + (3 : ℝ) ^ (2 * k) * H) ≤ F k := by
      have hh : ENNReal.ofReal
          ((3 : ℝ) ^ (-(γ * (k : ℝ))) * (A + (3 : ℝ) ^ k * D + (3 : ℝ) ^ (2 * k) * H))
          ≤ shellMaximum γ k (cube z m) (ω k) := by
        unfold shellMaximum
        exact le_iSup_of_le y (le_iSup_of_le hy le_rfl)
      change _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) * shellMaximum γ k (cube z m) (ω k)
      refine le_trans ?_ (mul_le_mul' le_rfl hh)
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add three_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
    change A + (3 : ℝ) ^ L * D + (3 : ℝ) ^ (2 * L) * H ≤ _
    refine (add_le_add (add_le_add (le_refl A) (mul_le_mul_of_nonneg_right (h3 k hk) hD))
      (mul_le_mul_of_nonneg_right h3' hH)).trans ?_
    have h := ENNReal.toReal_mono (hF k hk) hc
    have hA : 0 ≤ A := matrixOperatorNorm_nonneg _
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hpoint (y : Vec d) (hy : y ∈ cube z m) :
      matrixOperatorNorm (j y) ≤ B.toReal ∧
      (3 : ℝ) ^ L * ShellField.matrixDerivativeNorm (j.deriv y) ≤ B.toReal ∧
      (3 : ℝ) ^ (2 * L) * ShellField.matrixSecondDerivativeNorm (j.secondDeriv y) ≤ B.toReal := by
    have hc : B.toReal = ∑ k ∈ I, (F k).toReal := ENNReal.toReal_sum hF
    have h0 (A B : Mat d) : matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
      simpa only [add_sub_cancel_left] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (A + B) A
    have hval : matrixOperatorNorm (j y) ≤ ∑ k ∈ I, matrixOperatorNorm (ω k y) := by
      rw [ShellField.sum_apply]
      exact Finset.le_sum_of_subadditive _ (by simp [matrixOperatorNorm_zero]) h0 _ _
    rw [hc]
    refine ⟨hval.trans (Finset.sum_le_sum fun k hk ↦ ?_), ?_, ?_⟩
    · have h := hshell k hk y hy
      have hD := ShellField.matrixDerivativeNorm_nonneg ((ω k).deriv y)
      have hH := ShellField.matrixSecondDerivativeNorm_nonneg ((ω k).secondDeriv y)
      exact (le_add_of_nonneg_right (by positivity)).trans
        ((le_add_of_nonneg_right (by positivity)).trans h)
    · exact (mul_le_mul_of_nonneg_left (matrixDerivativeNorm_deriv_sum_le I ω y)
        (by positivity)).trans (by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro k hk
          have h := hshell k hk y hy
          have hA := matrixOperatorNorm_nonneg (ω k y)
          have hH := ShellField.matrixSecondDerivativeNorm_nonneg ((ω k).secondDeriv y)
          refine le_trans ?_ h
          linarith only [hA, mul_nonneg (by positivity : 0 ≤ (3 : ℝ) ^ (2 * L)) hH])
    · exact (mul_le_mul_of_nonneg_left (matrixSecondDerivativeNorm_secondDeriv_sum_le I ω y)
        (by positivity)).trans (by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro k hk
          have h := hshell k hk y hy
          have hA := matrixOperatorNorm_nonneg (ω k y)
          have hD := ShellField.matrixDerivativeNorm_nonneg ((ω k).deriv y)
          exact (le_add_of_nonneg_left (add_nonneg hA (by positivity))).trans h)
  have hmem {y : Vec d} (hy : y ∈ openCubeSet (originCube d m)) : y + z ∈ cube z m := by
    rw [cube, add_comm]
    exact Set.mem_vadd_set_iff_neg_vadd_mem.2 (by simpa only [vadd_eq_add, neg_add_cancel_left] using hy)
  have hV : Cutoff.localCubeControl m K ≤ B.toReal := by
    rw [Cutoff.localCubeControl, cubeScaleFactor_originCube]
    unfold ShellField.unitCubeValueNorm
    apply csSup_le (Set.range_nonempty _)
    rintro a ⟨o, rfl⟩
    cases o with
    | none => exact ENNReal.toReal_nonneg
    | some y =>
      have hy : (3 : ℝ) ^ m • (y : Vec d) ∈ openCubeSet (originCube d m) := by
        rw [openCubeSet_originCube_eq_smul_originCube_zero, cubeScaleFactor_originCube]
        exact ⟨y, y.2, rfl⟩
      change matrixOperatorNorm (ShellField.spatialScale ((3 : ℝ) ^ m) K y) ≤ B.toReal
      rw [ShellField.spatialScale_apply, ShellField.translate_apply]
      exact (hpoint _ (hmem hy)).1
  have hD : (3 : ℝ) ^ L * localCubeDerivNorm m K ≤ B.toReal := by
    rw [← le_div_iff₀' (by positivity)]
    apply localCubeDerivNorm_le_of_forall _ _ (by positivity)
    intro y hy
    rw [ShellField.translate_deriv, le_div_iff₀' (by positivity)]
    exact (hpoint _ (hmem hy)).2.1
  have hDD : (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m K ≤ B.toReal := by
    rw [← le_div_iff₀' (by positivity)]
    apply localCubeSecondDerivNorm_le_of_forall _ _ (by positivity)
    intro y hy
    rw [ShellField.translate_secondDeriv, le_div_iff₀' (by positivity)]
    exact (hpoint _ (hmem hy)).2.2
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [mul_comm (3 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hV, hD, hDD]) (by positivity))

private theorem fresh_size_lintegral_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {b : ℝ} (hb : 1 ≤ b) (I : Finset ℤ) (F : ℤ → Ω → ℝ≥0∞)
    (hF : ∀ k ∈ I, Measurable (F k)) :
    (∫⁻ ω, (∑ k ∈ I, F k ω) ^ b ∂μ) ^ (1 / b) ≤
      ∑ k ∈ I, (∫⁻ ω, F k ω ^ b ∂μ) ^ (1 / b) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [show 0 < b from zero_lt_one.trans_le hb, ENNReal.zero_rpow_of_pos]
  | insert k I hk ih =>
    simp only [Finset.sum_insert hk]
    exact (ENNReal.lintegral_Lp_add_le (hF k (Finset.mem_insert_self _ _)).aemeasurable
      (Finset.measurable_sum _ fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)).aemeasurable hb).trans
      (add_le_add le_rfl (ih fun l hl ↦ hF l (Finset.mem_insert_of_mem hl)))

/-- Equation (7.8). The normalized fresh derivative size has b-th moment bounded by
`C h^(3/2) √(b γ)` for every `b ≥ 1`. -/
theorem freshShellDerivativeNorm_moment_le_of_inputs (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (localSigma :
      ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ k k' : ℤ, 0 ≤ k' - k → k' - k ≤ 3 * (J : ℤ) * blockLength γ →
        sigmaBar M k / 2 ≤ sigmaBar M k' ∧ sigmaBar M k' ≤ 4 * sigmaBar M k ∧
        ((sigmaBar M k)⁻¹ + (sigmaBar M k')⁻¹) * (3 : ℝ) ^ (γ * (k' : ℝ)) ≤
          8 * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) :
    ∃ C C₀ γ₀ : ℝ, 0 < C ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (L m : ℤ), L < m → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ b : ℝ, 1 ≤ b →
      let K (ω : ℤ → ShellField d) := ShellField.translate z (ShellField.sum (Finset.Ioc L m) ω)
      let X ω := (sigmaBar M L)⁻¹ * (Cutoff.localCubeControl m (K ω) +
        (3 : ℝ) ^ L * localCubeDerivNorm m (K ω) +
        (3 : ℝ) ^ (2 * L) * localCubeSecondDerivNorm m (K ω))
      (∫⁻ ω, ENNReal.ofReal (X ω) ^ b ∂M.P.toMeasure) ^ (1 / b) ≤
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (b * γ)) := by
  obtain ⟨C₀, hC₀, γ₀, hγ₀, hγC, hσ⟩ := localSigma
  obtain ⟨D, hD, hmoment⟩ := shellMaximum_moment_le d hd
  let A : ℝ := 3 * J
  let S : ℝ := 24 * cstar ^ (-(1 / 2 : ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  have hc := hcstar.1
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨S * D * A * (1 + Real.sqrt A), C₀, γ₀, by positivity, hC₀, hγ₀, hγC, ?_⟩
  intro γ hγ hγle p hp hph M hM hrot z L m hLm hgap b hb K X
  let I := Finset.Ioc L m
  let H : ℝ := blockLength γ
  have hH : 1 ≤ H := by
    dsimp [H]
    exact_mod_cast (show 1 ≤ blockLength γ by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * (J : ℤ) by positivity)
        (show blockLength γ ≤ 0 by omega)
      omega)
  let F (k : ℤ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (S * Real.sqrt γ) * shellMaximum γ k (cube z m) (ω k)
  have hpoint (ω : ℤ → ShellField d) : ENNReal.ofReal (X ω) ≤ ∑ k ∈ I, F k ω := by
    refine (fresh_field_size_le_sum M γ z L m ω).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk' := Finset.mem_Ioc.1 hk
    have h := (hσ γ hγ hγle p hp hph M hM hrot L k (by omega)
      (le_trans (sub_le_sub_right hk'.2 L) hgap)).2.2
    have hpos : 0 ≤ (sigmaBar M k)⁻¹ := inv_nonneg.mpr (Annealed.sigmaBar M k).2.le
    have hσL : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    dsimp [S]
    calc
      _ ≤ 3 * (((sigmaBar M L)⁻¹ + (sigmaBar M k)⁻¹) * (3 : ℝ) ^ (γ * (k : ℝ))) := by
        rw [mul_assoc]
        gcongr
        exact le_add_of_nonneg_right hpos
      _ ≤ _ := by linarith only [h]
  have hcount : (I.card : ℝ) ≤ A * H := by
    dsimp [I, A, H]
    rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hLm.le)]
    exact_mod_cast hgap
  have hterm (k : ℤ) (hk : k ∈ I) :
      (∫⁻ ω, F k ω ^ b ∂M.P.toMeasure) ^ (1 / b) ≤
        ENNReal.ofReal (S * Real.sqrt γ *
          (D * ((1 + Real.sqrt A) * (Real.sqrt H * Real.sqrt b)))) := by
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    have hk' := Finset.mem_Ioc.1 hk
    have hkreal : (((max (m - k) 0 : ℤ)) : ℝ) ≤ A * H := by
      rw [max_eq_left (sub_nonneg.mpr hk'.2)]
      dsimp [A, H]
      exact_mod_cast (show m - k ≤ 3 * (J : ℤ) * blockLength γ by omega)
    have hsqrt : Real.sqrt b + Real.sqrt (((max (m - k) 0 : ℤ)) : ℝ) ≤
        (1 + Real.sqrt A) * (Real.sqrt H * Real.sqrt b) := by
      have hB : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb
      have hH' : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
      have h := Real.sqrt_le_sqrt hkreal
      rw [Real.sqrt_mul hA.le] at h
      nlinarith only [h, mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr hH'),
        mul_nonneg (show 0 ≤ Real.sqrt A * Real.sqrt H by positivity) (sub_nonneg.mpr hB)]
    simp only [F, ENNReal.mul_rpow_of_nonneg _ _ hb0.le]
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hb0.le ENNReal.ofReal_ne_top),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / b), one_div,
      ENNReal.rpow_rpow_inv hb0.ne',
      ENNReal.ofReal_mul (show 0 ≤ S * Real.sqrt γ by positivity)]
    apply mul_le_mul' le_rfl
    simpa only [one_div] using (hmoment γ cstar M hM z m k b hb).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsqrt hD.le))
  calc
    _ ≤ (∫⁻ ω, (∑ k ∈ I, F k ω) ^ b ∂M.P.toMeasure) ^ (1 / b) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦
        ENNReal.rpow_le_rpow (hpoint ω) (zero_le_one.trans hb)) (by positivity)
    _ ≤ ∑ k ∈ I, (∫⁻ ω, F k ω ^ b ∂M.P.toMeasure) ^ (1 / b) :=
      fresh_size_lintegral_sum_le _ hb I F fun k _ ↦ (measurable_shell_maximum γ k _).const_mul _
    _ ≤ ∑ _ ∈ I, ENNReal.ofReal (S * Real.sqrt γ *
        (D * ((1 + Real.sqrt A) * (Real.sqrt H * Real.sqrt b)))) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_eq ?_
      change _ = S * D * A * (1 + Real.sqrt A) * H ^ (3 / 2 : ℝ) * Real.sqrt (b * γ)
      rw [Real.sqrt_mul (zero_le_one.trans hb), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le hH), Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring

end AZCondensed.Local
