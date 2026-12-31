module

public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.Potential
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Independence
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.OscCell
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.ShellOsc
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.OneShellMean
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShell
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Size

/-! # The part of a tilted shell in one cell

Step D4 of `sections/13-bshells.tex`. The product of a shell with a cutoff supported in the cell
`z + □_1` is a function of the values of the shell on this cell, and the vector of its solution has
the second moments given by the averages of `(1 + |x-z|)^{-2d}` and `(1 + |x-z|)^{-d}` on `□_l`. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 Algsuperdiff.Section3
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling AnomalousScaling.TwoLevel AnomalousScaling.Fresh AnomalousScaling.Root
open QuenchedIntermittency.OrderTiltEvent (continuous_oneShellForcing_shell)
open QuenchedIntermittency.ShellTilt QuenchedIntermittency.ShellGrowth
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ}

/-- The shell `φ 𝐣`. -/
@[expose] noncomputable def cellField (φ : Vec d → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : ShellField d) :
    ShellField d :=
  shellOfEntries (fun x ↦ φ x • j x)
    (fun a b ↦ (hφ.of_le (by simp)).mul
      ((Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.contDiff.comp j.contDiff_two))
    fun x a b ↦ by simp only [Matrix.smul_apply, smul_eq_mul, j.skew_entry x a b, mul_neg]

theorem cellField_apply (φ : Vec d → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : ShellField d) (x : Vec d) :
    cellField φ hφ j x = φ x • j x := rfl

/-- `φ 𝐣` depends only on the values of `𝐣` on a set outside which `φ = 0`. -/
theorem measurable_cellField {φ : Vec d → ℝ} (hφ : ContDiff ℝ ∞ φ) {S : Set (Vec d)}
    (hs : tsupport φ ⊆ S) : Measurable[fieldSigma S] (cellField φ hφ) := by
  refine @measurable_shellField d _ (fieldSigma S) _ fun x ↦ ?_
  refine @measurable_pi_iff _ _ _ (fieldSigma S) _ _ |>.2 fun a ↦
    @measurable_pi_iff _ _ _ (fieldSigma S) _ _ |>.2 fun b ↦ ?_
  simp only [cellField_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ S
  · exact (measurable_eval_fieldSigma hx a b).const_mul (φ x)
  · simp only [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h), zero_mul]
    exact measurable_const

variable {M : ABKModel d} {Z : Finset (Fin d → ℤ)} {A : (Fin d → ℤ) → Mat d} {β : ℝ}

private theorem shellSize_eq (γ : ℝ) (S : Set (Vec d)) (j : ShellField d) :
    shellSize γ 0 S j = shellSize 0 0 S j := by
  simp only [shellSize, Int.cast_zero, mul_zero]

/-- A vector controlled by the size of the shell on a bounded set has a second moment. -/
private theorem memLp_of_le_shellSize {E : Type*} [NormedAddCommGroup E] {T : Measure (ShellField d)}
    {Y : ShellField d → E} (hY : AEStronglyMeasurable Y T) {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) {γ : ℝ}
    (h : ∀ j, ‖Y j‖ ^ 2 ≤ c * (shellSize 0 0 S j).toReal ^ 2)
    (hm : ∫⁻ j, shellSize γ 0 S j ^ 2 ∂T ≤ ENNReal.ofReal K) :
    MemLp Y 2 T ∧ ∫ j, ‖Y j‖ ^ 2 ∂T ≤ c * K := by
  have h1 : ∫⁻ j, ENNReal.ofReal (‖Y j‖ ^ 2) ∂T ≤ ENNReal.ofReal (c * K) := by
    calc _ ≤ ∫⁻ j, ENNReal.ofReal c * shellSize γ 0 S j ^ 2 ∂T := by
          refine lintegral_mono fun j ↦ (ENNReal.ofReal_le_ofReal (h j)).trans_eq ?_
          rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (chain_shellSize_ne_top 0 j hS), shellSize_eq γ]
      _ = ENNReal.ofReal c * ∫⁻ j, shellSize γ 0 S j ^ 2 ∂T :=
          lintegral_const_mul _ ((measurable_shellSize γ 0 S).pow_const 2)
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hc]
          gcongr
  have h2 : Integrable (fun j ↦ ‖Y j‖ ^ 2) T :=
    ⟨hY.norm.pow 2, (hasFiniteIntegral_iff_ofReal (.of_forall fun j ↦ sq_nonneg _)).2
      (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq_norm hY).2 h2, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun j ↦ sq_nonneg _) h2.1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- The forcing on `□_r` of a function `g` of the tilted shell has a second moment, if the values of
`g 𝐣` on `□_r` are controlled by those of `𝐣` on a cube. -/
theorem memLp_oneShellForcing (hs : PointRangeDependence M) (hA : ∀ z ∈ Z, IsTiltMatrix (A z))
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1 / 2) {r r' : ℤ} (ξ : Vec d) (hU : Bornology.IsBounded (cube (0 : Vec d) r))
    {g : ShellField d → ShellField d} (hg : Measurable g) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, ∀ x ∈ cube (0 : Vec d) r, ∃ y ∈ cube (0 : Vec d) r',
      matrixOperatorNorm (g j x) ≤ b * matrixOperatorNorm (j y)) :
    MemLp (fun j ↦ oneShellForcing hU (g j) ξ) 2 (shellTilt M β Z A) := by
  obtain ⟨z, hz⟩ := exists_countA_cube_cover (0 : Vec d) r' 0
  obtain ⟨K, hK, hKb⟩ := exists_lintegral_shellSize_sq_le (3 ^ (d * (r' - 0).toNat))
  have hfin : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hU' : Bornology.IsBounded (cube (0 : Vec d) r') := (cube_isDomain (0 : Vec d) r').2.1
  have hm := (cube_isDomain (0 : Vec d) r).1.measurableSet
  obtain ⟨c, hc⟩ : ∃ c : NNReal, c =
    measureUnivNNReal (volumeMeasureOn (cube (0 : Vec d) r)) ^ ((2 : ℝ≥0∞).toReal)⁻¹ := ⟨_, rfl⟩
  have hcont := continuous_oneShellForcing_shell hU hm ξ
  refine (memLp_of_le_shellSize (c := (c * (b * vecNorm ξ)) ^ 2) (K := K)
    (hcont.stronglyMeasurable.comp_measurable hg).aestronglyMeasurable hU'
    (by positivity) hK.le (fun j ↦ ?_) (hKb d M hs Z A hA β hβ hβ₁ _ z hz)).1
  have hv := vecNorm_nonneg ξ
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) r), ‖oneShellForcing hU (g j) ξ x‖ ≤
      b * (shellSize 0 0 (cube (0 : Vec d) r') j).toReal * vecNorm ξ := by
    filter_upwards [coeFn_oneShellForcing hU (g j) ξ, ae_restrict_mem hm] with x h2 hx
    obtain ⟨y, hy, hxy⟩ := h j x hx
    rw [h2]
    refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hxy.trans (mul_le_mul_of_nonneg_left ?_ hb)) hv)
    exact (matrixOperatorNorm_le_shellWeight j y).trans (chain_shellWeight_le 0 j hU' hy)
  refine (Lp.norm_le_of_ae_bound (by positivity) h1).trans_eq ?_
  rw [← NNReal.coe_rpow, ← hc]
  ring

/-- **The second moment of one cell.** -/
theorem exists_cell_moment_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l r : ℤ) (h : l ≤ r) (z ξ : Vec d), vecNorm ξ = 1 →
      ∀ (φ : Vec d → ℝ) (B : ℝ), 0 ≤ B → ∀ hφ : ContDiff ℝ ∞ φ, HasCompactSupport φ →
      tsupport φ ⊆ cube z 1 → (∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ ≤ B) →
      ∀ M : ABKModel d, PointRangeDependence M →
      ∀ (Z : Finset (Fin d → ℤ)) (A : (Fin d → ℤ) → Mat d), (∀ z ∈ Z, IsTiltMatrix (A z)) →
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 / 2 →
      MemLp (fun j ↦ shellOsc h ξ (cellField φ hφ j)) 2 (shellTilt M β Z A) ∧
        ∫ j, ‖shellOsc h ξ (cellField φ hφ j)‖ ^ 2 ∂shellTilt M β Z A ≤
          C * B ^ 2 * cellWeight l z (2 * d) ∧
        ∫ j, ‖shellOsc h ξ (cellField φ hφ j)‖ ^ 2 ∂shellTilt M β Z A ≤
          C * B ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l z d) := by
  obtain ⟨C, hC, hosc⟩ := exists_cell_oscillation_le d hd
  obtain ⟨K, hK, hKb⟩ := exists_lintegral_shellSize_sq_le (3 ^ (d * ((1 : ℤ) - 0).toNat))
  refine ⟨C * K, by positivity, fun l r h z ξ hξ φ B hB hφ hcomp hs hb M hsep Z A hA β hβ hβ₁ ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_countA_cube_cover z 1 0
  have hbd : Bornology.IsBounded (cube z 1) := (cube_isDomain z 1).2.1
  have hw (q : ℝ) : 0 ≤ cellWeight l z q := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (add_nonneg zero_le_one (euclideanNorm_nonneg _)) _)
  have hpt (j : ShellField d) :
      ‖shellOsc h ξ (cellField φ hφ j)‖ ^ 2 ≤
          C * (B * (shellSize 0 0 (cube z 1) j).toReal) ^ 2 * cellWeight l z (2 * d) ∧
        ‖shellOsc h ξ (cellField φ hφ j)‖ ^ 2 ≤
          C * (B * (shellSize 0 0 (cube z 1) j).toReal) ^ 2 *
            (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l z d) := by
    have hF (x : Vec d) : φ x • matVecMul (j x) ξ = matVecMul (cellField φ hφ j x) ξ :=
      (Matrix.smul_mulVec _ _ _).symm
    obtain ⟨v, hv, h1, h2⟩ := hosc l r h z ξ hξ φ B _ hB ENNReal.toReal_nonneg hφ hcomp hs hb j
      (fun x hx ↦ (show _ ≤ shellWeight 0 j x from by
        rw [shellWeight, zpow_zero, one_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (ShellField.matrixSecondDerivativeNorm_nonneg _))).trans (chain_shellWeight_le 0 j hbd hx))
      (oneShellForcing (cube_isDomain (0 : Vec d) r).2.1 (cellField φ hφ j) ξ)
      (by simpa only [hF] using coeFn_oneShellForcing _ (cellField φ hφ j) ξ)
    simp only [hF] at hv
    rw [norm_shellOsc h hv]
    exact ⟨h1, h2⟩
  have hY : AEStronglyMeasurable (fun j ↦ shellOsc h ξ (cellField φ hφ j)) (shellTilt M β Z A) :=
    ((continuous_shellOsc h ξ).stronglyMeasurable.comp_measurable
      ((measurable_cellField hφ hs).mono (fieldSigma_le _) le_rfl)).aestronglyMeasurable
  have hm := hKb d M hsep Z A hA β hβ hβ₁ _ y hy
  have k1 := memLp_of_le_shellSize (c := C * B ^ 2 * cellWeight l z (2 * d)) hY hbd
    (mul_nonneg (by positivity) (hw _)) hK.le (fun j ↦ (hpt j).1.trans_eq (by ring)) hm
  have k2 := memLp_of_le_shellSize (c := C * B ^ 2 * (((3 : ℝ) ^ (-l)) ^ 2 * cellWeight l z d))
    hY hbd (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hw _))) hK.le
    (fun j ↦ (hpt j).2.trans_eq (by ring)) hm
  exact ⟨k1.1, k1.2.trans_eq (by ring), k2.2.trans_eq (by ring)⟩

end QuenchedIntermittency.ShellTiltLaw
