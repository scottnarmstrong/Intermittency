module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Homogenization.Book.Ch02.MultiscaleEllipticity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Fresh.Shell.Concentration
import Algsuperdiff.Assumptions.ShellField.J2Observable
import AnomalousScaling.Common.SubGaussian.Moments
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic
import Homogenization.Deterministic.HomogenizationBlackBoxes.DualityPositiveBridge
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Moments of a shell average on a translated cube

The spatial averaging bound at sections/10-block.tex:177 follows by testing the
shell pairing with a constant on the translated cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Block

/-- A shell averaged over a cube of scale at least its own has the volume-ratio gain
`3^{-d (Q.scale - k) / 2}` in its moments. -/
theorem blk_exists_shell_average_moment (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (Q : TriadicCube d), k ≤ Q.scale → ∀ (z : Vec d) (q : ℝ), 1 ≤ q →
        eLpNorm (fun ω : ℤ → ShellField d ↦
          matrixNorm (cubeAverageMat Q (fun x ↦ ω k (x + z)))) (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * (k : ℝ)) *
            (3 : ℝ) ^ (-(d : ℝ) * ((Q.scale : ℝ) - k) / 2)) := by
  classical
  obtain ⟨K, hK, hpair⟩ := AnomalousScaling.Fresh.exists_psi2Norm_shellPairing_le d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨2 * K * d ^ 2, by positivity, ?_⟩
  intro M γ cstar hM k Q _hk z q hq
  let V := translateSet z (openCubeSet Q)
  let c := cubeVolume Q
  have hc : 0 < c := cubeVolume_pos Q
  have hVm : MeasurableSet V := by
    dsimp only [V]
    rw [← preimage_subRight_eq_translateSet]
    exact (measurableSet_openCubeSet Q).preimage (measurable_id.sub_const z)
  have hVfin : volume V ≠ ∞ := by
    rw [volume_translateSet_eq]
    exact (volume_openCubeSet_lt_top Q).ne
  have hV : (volume V).toReal = c := by rw [volume_translateSet_eq, volume_openCubeSet_toReal]
  have hVb : Bornology.IsBounded V := by
    have hVe : V = (fun y ↦ y + z) '' openCubeSet Q := by
      ext w
      exact ⟨fun ⟨y, hy, hw⟩ ↦ ⟨y, hy, hw.symm⟩, fun ⟨y, hy, hw⟩ ↦ ⟨y, hy, hw.symm⟩⟩
    rw [hVe]
    refine (((isBounded_openCubeSet Q).isCompact_closure.image
      (continuous_id.add (continuous_const (y := z)))).isBounded).subset ?_
    exact Set.image_mono subset_closure
  let χ (i j a b : Fin d) : Vec d → ℝ :=
    if a = i then if b = j then V.indicator (fun _ ↦ c⁻¹) else 0 else 0
  have hχ (i j a b : Fin d) : MemLp (χ i j a b) 2 volume := by
    by_cases ha : a = i <;> by_cases hb : b = j
    · simpa only [χ, ha, hb, ite_true] using
        memLp_indicator_const 2 hVm c⁻¹ (Or.inr hVfin)
    all_goals simp [χ, ha, hb]
  have hχ0 (i j a b : Fin d) (x : Vec d) (hx : x ∉ V) : χ i j a b x = 0 := by
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [χ, ha, hb, hx]
  have hterm (i j : Fin d) (J : ShellField d) :
      AnomalousScaling.Fresh.shellPairing (χ i j) J = cubeAverageMat Q (fun x ↦ J (x + z)) i j := by
    have hsum (x : Vec d) : ∑ a, ∑ b, χ i j a b x * J x a b =
        V.indicator (fun y ↦ c⁻¹ * J y i j) x := by
      by_cases hx : x ∈ V
      · simp only [χ, ite_apply, Pi.zero_apply, Set.indicator_of_mem hx, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Finset.sum_const_zero, Finset.sum_ite_irrel]
      · simp only [Set.indicator_of_notMem hx, hχ0 _ _ _ _ _ hx, zero_mul, Finset.sum_const_zero]
    rw [AnomalousScaling.Fresh.shellPairing]
    simp_rw [hsum]
    rw [integral_indicator hVm, integral_const_mul]
    change _ = Homogenization.cubeAverage Q _
    rw [cubeAverage_eq_inv_cubeVolume_mul_setIntegral_openCubeSet]
    congr 1
    exact (setIntegral_comp_addRight_translateSet z (openCubeSet Q) (fun y ↦ J y i j)).symm
  have hχsize (i j : Fin d) : (∑ a, ∑ b, ∫ x, χ i j a b x ^ 2) = c⁻¹ := by
    have hentry (a b : Fin d) : (∫ x, χ i j a b x ^ 2) =
        if a = i then if b = j then c⁻¹ else 0 else 0 := by
      by_cases ha : a = i <;> by_cases hb : b = j
      · simp only [χ, ha, hb, ite_true]
        have heq : (fun x ↦ (V.indicator (fun _ ↦ c⁻¹) x) ^ 2) =
            V.indicator (fun _ ↦ (c⁻¹) ^ 2) := by
          funext x
          by_cases hx : x ∈ V <;> simp [hx]
        rw [heq, integral_indicator hVm, setIntegral_const, smul_eq_mul]
        change (volume V).toReal * c⁻¹ ^ 2 = c⁻¹
        rw [hV]
        field_simp
      all_goals simp [χ, ha, hb]
    simp_rw [hentry]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const_zero, Finset.sum_ite_irrel]
  let F : Fin d → Fin d → (ℤ → ShellField d) → ℝ :=
    fun i j ω ↦ cubeAverageMat Q (fun x ↦ ω k (x + z)) i j
  have hF (i j : Fin d) : Measurable (F i j) := by
    simp_rw [F, ← hterm]
    exact (AnomalousScaling.Fresh.measurable_shellPairing (hχ i j)).comp (measurable_pi_apply k)
  let B : ℝ := 2 * K * Real.sqrt q * (3 : ℝ) ^ (γ * (k : ℝ)) *
      (3 : ℝ) ^ (-(d : ℝ) * ((Q.scale : ℝ) - k) / 2)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hFn (i j : Fin d) : eLpNorm (fun ω ↦ |F i j ω|) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal B := by
    have hp := hpair M γ cstar hM k (χ i j) (hχ i j) V hVb (hχ0 i j)
    rw [hχsize] at hp
    simp_rw [hterm] at hp
    change AnomalousScaling.SubGaussian.psi2Norm (F i j) M.P.toMeasure ≤ _ at hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    simp_rw [← Real.norm_eq_abs]
    rw [eLpNorm_norm _ (hF i j).aestronglyMeasurable, eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top (hF i j).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    refine (AnomalousScaling.SubGaussian.eLpNorm'_le_psi2Norm hq).trans ((mul_le_mul_right hp _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hcv : Real.sqrt c⁻¹ = (3 : ℝ) ^ (-(d : ℝ) * (Q.scale : ℝ) / 2) := by
      rw [show c = cubeVolume Q from rfl, cubeVolume_eq_pow_scale, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      ring
    rw [hcv]
    congr 1
    dsimp only [B]
    rw [show -(d : ℝ) * ((Q.scale : ℝ) - k) / 2 =
      (k : ℝ) * d / 2 + (-(d : ℝ) * (Q.scale : ℝ) / 2) by ring, Real.rpow_add (by norm_num)]
    ring
  have hNm : Measurable fun ω : ℤ → ShellField d ↦
      matrixNorm (cubeAverageMat Q (fun x ↦ ω k (x + z))) := by
    simp only [matrixNorm_eq_matrixOperatorNorm]
    exact ShellField.continuous_matrixOperatorNorm.measurable.comp
      (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hF i j)
  have hs : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq
  refine (eLpNorm_mono_real (g := fun ω ↦ ∑ i, ∑ j, |F i j ω|)
    hNm.aestronglyMeasurable fun ω ↦ ?_).trans ?_
  · rw [Real.norm_of_nonneg (matrixNorm_nonneg _)]
    exact (matrixNorm_le_matNorm _).trans (matNorm_le_sum_abs_entries _)
  · have hsum (A : Fin d → (ℤ → ShellField d) → ℝ) :
        eLpNorm (fun ω ↦ ∑ i, A i ω) (ENNReal.ofReal q) M.P.toMeasure ≤
          ∑ i, eLpNorm (A i) (ENNReal.ofReal q) M.P.toMeasure := by
      rw [show (fun ω ↦ ∑ i, A i ω) = ∑ i, A i from
        funext fun ω ↦ (Finset.sum_apply ω Finset.univ A).symm]
      exact eLpNorm_sum_le hs
    refine (hsum _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (hsum _).trans
      (Finset.sum_le_sum fun j _ ↦ hFn i j)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1
    dsimp only [B]
    ring

end AnomalousScaling.Block
