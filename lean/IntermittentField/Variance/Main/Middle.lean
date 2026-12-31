module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.innerMatrix
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.CubePair
public import IntermittentField.Frozen.Defs.cubeMatrix
public import Mathlib.Probability.Moments.Variance
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Block.Defect3.CellDefect
import AnomalousScaling.Block.Block.Matrix
import IntermittentField.Block.Factors.Scales
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.cubeMatrix_eq_innerMatrix
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Variance.Fresh.Variance
import IntermittentField.Variance.Main.Basic
import IntermittentField.Variance.Main.Cells
import IntermittentField.Variance.Main.Large
import IntermittentField.Variance.Main.Theta
import IntermittentField.Variance.Main.Zero
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Shared.ShellSigma
import AnomalousScaling.Common.SubGaussian.Moments
import AnomalousScaling.Fresh.Inner.Moments
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Fresh.Fresh.Law
import IntermittentField.Genealogy.Descent.Average

/-! # The variance bound for `1 ≤ g ≤ j₁h` (`06-genealogy.tex:182`–`190`)

Here `n = m - g - 2`, the cells are the cells `Q` of `𝒞_n(□_{m-2})`, and `Ξ = ⨍ w_Q ψ(Id + 𝐓_{□_m,g}(Q))`.
By the cell defect (AZ Lemma 10.1), `𝔹_Q = 𝔹_{y+□_{n+2},Q}(Id + 𝐓) + Δ_Q`; instead of the independence
of the two factors we use Hölder's inequality (`L⁴ × L⁴ → L²`) for `‖(𝔹_{y+□_{n+2},Q} - Id) 𝐓‖`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `‖Q - (1 + T)‖ ≤ ‖Q - U(1 + T)‖ + ‖U - 1‖ + ‖U - 1‖ ‖T‖`, in `L²` by Hölder. -/
theorem crvar2_mid_l2 [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Q U T : Ω → Mat d} (hQ : AEMeasurable Q μ) (hU : AEMeasurable U μ)
    (hT : AEMeasurable T μ) {a b c : ℝ}
    (ha : eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - U ω * (1 + T ω))) 2 μ ≤ ENNReal.ofReal a)
    (hu : eLpNorm (fun ω ↦ matrixOperatorNorm (U ω - 1)) 4 μ ≤ ENNReal.ofReal b)
    (ht : eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) 4 μ ≤ ENNReal.ofReal c) :
    eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - (1 + T ω))) 2 μ ≤
      ENNReal.ofReal a + ENNReal.ofReal b + ENNReal.ofReal b * ENNReal.ofReal c := by
  let X ω := matrixOperatorNorm (U ω - 1)
  let Y ω := matrixOperatorNorm (T ω)
  let A ω := matrixOperatorNorm (Q ω - U ω * (1 + T ω))
  have hpt : ∀ ω, ‖matrixOperatorNorm (Q ω - (1 + T ω))‖ ≤ (A + X + X • Y) ω := by
    intro ω
    have hsplit : Q ω - (1 + T ω) = (Q ω - U ω * (1 + T ω)) + (U ω - 1) * (1 + T ω) := by
      noncomm_ring
    have hadd (P R : Mat d) : matrixOperatorNorm (P + R) ≤ matrixOperatorNorm P + matrixOperatorNorm R := by
      simpa using matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (P + R) P
    have h1 : matrixOperatorNorm (1 + T ω) ≤ 1 + matrixOperatorNorm (T ω) := by
      simpa [matrixOperatorNorm_one] using hadd 1 (T ω)
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), hsplit]
    refine (hadd _ _).trans ?_
    have h2 := (matrixOperatorNorm_mul_le (U ω - 1) (1 + T ω)).trans
      (mul_le_mul_of_nonneg_left h1 (matrixOperatorNorm_nonneg _))
    simp only [Pi.add_apply, Pi.mul_apply, smul_eq_mul, A, X, Y]
    nlinarith [h2]
  have hXm : AEStronglyMeasurable X μ := Block.blk_aestronglyMeasurable_norm (hU.sub_const 1)
  have hYm : AEStronglyMeasurable Y μ := Block.blk_aestronglyMeasurable_norm hT
  have hAm : AEStronglyMeasurable A μ := Block.blk_aestronglyMeasurable_norm
    (gndesc_aemeasurable_add_sub hQ (gndesc_aemeasurable_mul hU
      (gndesc_aemeasurable_add_sub aemeasurable_const hT).1)).2
  refine (eLpNorm_mono_real (Block.blk_aestronglyMeasurable_norm
    (gndesc_aemeasurable_add_sub hQ (gndesc_aemeasurable_add_sub aemeasurable_const hT).1).2) hpt).trans ?_
  have : ENNReal.HolderTriple 4 4 2 := by
    refine ⟨?_⟩
    have h : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hH : eLpNorm (X • Y) 2 μ ≤ eLpNorm X 4 μ * eLpNorm Y 4 μ :=
    eLpNorm_smul_le_mul_eLpNorm hXm hYm
  have hX2 : eLpNorm X 2 μ ≤ eLpNorm X 4 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine add_le_add ((eLpNorm_add_le (by norm_num)).trans (add_le_add ha (hX2.trans hu))) ?_
  exact hH.trans (mul_le_mul' hu ht)

/-- The law of `‖Q_{x+□_l} - Id‖` does not depend on `x`. -/
theorem crvar2_inner_translate (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (l : ℤ) (v : Vec d)
    (p : ℝ≥0∞) :
    haveI := neZero_of_model M
    eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l v ω - 1)) p M.P.toMeasure =
      eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos l 0 ω - 1)) p M.P.toMeasure := by
  have := neZero_of_model M
  have hid := gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot v
  let c₀ : CubePair d := ⟨(((0 : Vec d), l), ((0 : Vec d), l - 2)), cube_sub_two_subset 0 l⟩
  have hΦ : Measurable fun F : CubePair d → Mat d ↦ matrixOperatorNorm (F c₀ - 1) :=
    gndesc_measurable_matrixOperatorNorm.comp ((measurable_pi_apply c₀).sub_const 1)
  have h := (hid.comp hΦ).eLpNorm_eq p
  simp only [Function.comp_def, c₀, add_zero, cubeMatrix_eq_innerMatrix] at h
  exact h

/-- The `L²` norm of `‖𝔹_Q - (Id + 𝐓_{□_m,g}(Q))‖` is at most `K √γ` for `1 ≤ g ≤ j₁h`, `g = m - n - 2`. -/
theorem crvar2_mid_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ K γ₀ : ℝ, 0 ≤ K ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (n m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) = m - (n + 2) →
    (g : ℤ) ≤ j₁ * blockLength κ γ → ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) →
    ∀ hD : MeasurableSet (cube (latticePt n y) n) ∧ cube (latticePt n y) n ⊆ cube 0 m ∧
      0 < volume (cube (latticePt n y) n),
      haveI := neZero_of_model M
      eLpNorm (fun ω ↦ matrixOperatorNorm (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω -
        (1 + freshMatrix M 0 m g (cube (latticePt n y) n) hD ω))) 2 M.P.toMeasure ≤
        ENNReal.ofReal (K * √γ) := by
  obtain ⟨J₁, hfreshAll⟩ := fresh_field d hd cstar hcstar κ hκ
  obtain ⟨δi, Ci, hδi, -, hCi, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  have : NeZero d := ⟨by omega⟩
  refine ⟨J₁, fun J j₀ j₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨Cf, cf, hCf, hcf, hcf1, hfreshC⟩ := hfreshAll J j₀ j₁ hJ hj₀ hj₁
  obtain ⟨Cd, cd, hCd, hcd, -, hdefectC⟩ := Block.blk_exists_cell_defect d hd cstar hcstar κ hκ j₁
  let c := min cf cd
  have hc : 0 < c := lt_min hcf hcd
  obtain ⟨δf, hδf, -, hfresh⟩ := hfreshC c hc (min_le_left _ _)
  obtain ⟨δd, hδd, -, hdefect⟩ := hdefectC c hc (min_le_right _ _)
  obtain ⟨δh, hδh, -, hthr⟩ := bkfac_threshold hκ.1 (c := (c / 2) ^ 2) (by positivity)
  have hCi0 : 0 ≤ Ci := zero_le_one.trans hCi
  have hCf0 : 0 ≤ Cf := zero_le_one.trans hCf
  refine ⟨2 * Cd + 2 * Ci + 8 * Ci * Cf * √j₁, min δh (min δf (min δd δi)), by positivity,
    lt_min hδh (lt_min hδf (lt_min hδd hδi)), fun γ hγ hγle M hM hRot n m g hg1 hg hgh y hy hD ↦ ?_⟩
  obtain rfl : m = n + 2 + (g : ℤ) := by omega
  have := neZero_of_model M
  have hδh' : γ ≤ δh := hγle.trans (min_le_left _ _)
  have hδf' : γ ≤ δf := hγle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδd' : γ ≤ δd := hγle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδi' : γ ≤ δi := hγle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hh0, hγh⟩ := hthr γ hγ hδh'
  have hhR : (1 : ℝ) ≤ blockLength κ γ := by exact_mod_cast hh0
  -- admissibility with `p = 2`
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have hband : 0 < γ * blockLength κ γ := mul_pos hγ (by linarith)
    rw [Real.rpow_neg hband.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hband)]
    have := Real.sqrt_le_sqrt hγh
    rw [Real.sqrt_sq (by positivity)] at this
    nlinarith
  have hrF : (γ, (2 : ℝ)) ∈ admissibleRange κ c δf := ⟨hγ, hδf', le_rfl, hp⟩
  have hrD : (γ, (2 : ℝ)) ∈ admissibleRange κ c δd := ⟨hγ, hδd', le_rfl, hp⟩
  have hgj : γ * g ≤ j₁ := by
    have h1 : (g : ℝ) ≤ j₁ * blockLength κ γ := by exact_mod_cast hgh
    have h2 : γ * blockLength κ γ ≤ 1 := hγh.trans (by
      have : c ≤ 1 := (min_le_left _ _).trans hcf1
      nlinarith)
    calc γ * g ≤ γ * (j₁ * blockLength κ γ) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ = j₁ * (γ * blockLength κ γ) := by ring
      _ ≤ j₁ * 1 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = j₁ := mul_one _
  have hy' : y - 0 ∈ cellIndex d n (n + 2 + (g : ℤ) - 2) := by simpa using hy
  have hl : n + 2 ≤ n + 2 + (g : ℤ) := by omega
  have hD' := (Block.blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hy').2
  have key : ∀ (x x' : Vec d) (E : Set (Vec d)) (hE : MeasurableSet E ∧ E ⊆ cube x (n + 2 + (g : ℤ)) ∧
      0 < volume E) (hE' : MeasurableSet E ∧ E ⊆ cube x' (n + 2 + (g : ℤ)) ∧ 0 < volume E), x = x' →
      freshMatrix M x (n + 2 + (g : ℤ)) g E hE = freshMatrix M x' (n + 2 + (g : ℤ)) g E hE' := by
    rintro x x' E hE hE' rfl
    rfl
  have hTe := key _ _ _ hD' hD (TwoLevel.latticePt_zero n)
  have hQe (ω) : cellMatrix M.nu_pos hl hy' ω =
      cubeMatrix M.nu_pos (n + 2 + (g : ℤ)) 0 (cube (latticePt n y) n) ω := by
    have := cubeMatrix_eq_cellMatrix M.nu_pos hl hy' ω
    rwa [TwoLevel.latticePt_zero, eq_comm] at this
  -- the defect
  have hd2 := hdefect γ 2 hrD M hM hRot n g hg1 hgh 0 y hy' 2 (by norm_num) (by norm_num)
  simp only [ENNReal.ofReal_ofNat, hTe, hQe] at hd2
  -- the fresh matrix
  obtain ⟨hTm, -, hψ⟩ :=
    (hfresh γ 2 hrF M hM hRot (n + 2 + (g : ℤ)) 0 g hg1 hgh).1 (cube (latticePt n y) n) hD
  have hT : AEMeasurable (freshMatrix M 0 (n + 2 + (g : ℤ)) g (cube (latticePt n y) n) hD) M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ) hTm
  have ht : eLpNorm (fun ω ↦ matrixOperatorNorm
      (freshMatrix M 0 (n + 2 + (g : ℤ)) g (cube (latticePt n y) n) hD ω)) 4 M.P.toMeasure ≤
      ENNReal.ofReal (4 * Cf * √(γ * g)) := by
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) (Block.blk_aestronglyMeasurable_norm hT)]
    norm_num only [ENNReal.toReal_ofNat]
    refine (SubGaussian.eLpNorm'_le_psi2Norm (by norm_num)).trans ?_
    calc _ ≤ ENNReal.ofReal (2 * √4) * ENNReal.ofReal (Cf * √(γ * g)) := mul_le_mul_right hψ _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), h4]; ring_nf
  -- the inner matrix
  have hu : eLpNorm (fun ω ↦ matrixOperatorNorm (innerMatrix M.nu_pos (n + 2) (latticePt n y) ω - 1)) 4
      M.P.toMeasure ≤ ENNReal.ofReal (Ci * (2 * √γ)) := by
    rw [crvar2_inner_translate d hd cstar γ hcstar M hM hRot]
    have := ((hinner γ hγ hδi' M hM hRot).1.2 (n + 2)).2 4 (by norm_num)
    rw [ENNReal.ofReal_ofNat] at this
    refine this.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
    rw [show (4 : ℝ) * γ = 2 ^ 2 * γ by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hQm : AEMeasurable (fun ω ↦ cubeMatrix M.nu_pos (n + 2 + (g : ℤ)) 0 (cube (latticePt n y) n) ω)
      M.P.toMeasure := gndesc_aemeasurable_cubeMatrix M _ _ hD.1 hD.2.1
  have hUm : AEMeasurable (innerMatrix M.nu_pos (n + 2) (latticePt n y)) M.P.toMeasure :=
    (Fresh.measurable_innerMatrix M.nu_pos (n + 2) (latticePt n y)).aemeasurable
  refine (crvar2_mid_l2 hQm hUm hT hd2 hu ht).trans ?_
  have hb : 0 ≤ Ci * (2 * √γ) := by positivity
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) hb,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : √(2 * γ) ≤ 2 * √γ := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    nlinarith [Real.sqrt_nonneg γ]
  have e2 : √(γ * g) ≤ √j₁ := Real.sqrt_le_sqrt hgj
  have t1 : Cd * √(2 * γ) ≤ Cd * (2 * √γ) := mul_le_mul_of_nonneg_left e1 hCd.le
  have t3 : Ci * (2 * √γ) * (4 * Cf * √(γ * g)) ≤ Ci * (2 * √γ) * (4 * Cf * √j₁) := by gcongr
  nlinarith [t1, t3]

/-- A bound on every cell passes to the average of the squares. -/
theorem crvar2_lintegral_avg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set (Fin d → ℤ)} (hS : S.Finite) (hne : S.Nonempty) {F : S → Ω → ℝ}
    (hF : ∀ y, AEMeasurable (F y) μ) (hn : ∀ y ω, 0 ≤ F y ω) {b : ℝ≥0∞}
    (h : ∀ y, ∫⁻ ω, ENNReal.ofReal (F y ω) ∂μ ≤ b) :
    ∫⁻ ω, ENNReal.ofReal (cellAvg S fun y ↦ F y ω) ∂μ ≤ b := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  have : Nonempty S := hne.to_subtype
  rw [gndesc_lintegral_cellAvg hS F hF hn]
  simp only [finsum_eq_sum_of_fintype]
  calc _ ≤ (Nat.card S : ℝ≥0∞)⁻¹ * ∑ _y : S, b := mul_le_mul' le_rfl (Finset.sum_le_sum fun y _ ↦ h y)
    _ = b := by
      have hc : (Nat.card S : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := S)).ne'
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← mul_assoc]
      rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), one_mul]

theorem crvar2_middle (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ j₁ * blockLength κ γ →
    ∀ w : (Fin d → ℤ) → ℝ, (∀ y, |w y| ≤ 1) → ∀ (ψ : Mat d → ℝ) (Sψ Lψ : ℝ), (∀ A, |ψ A| ≤ Sψ) →
    (∀ A B, |ψ A - ψ B| ≤ Lψ * matrixOperatorNorm (A - B)) →
      haveI := neZero_of_model M
      variance (fun ω ↦ cellAvg (cellIndex d (m - g - 2) (m - 2)) fun y ↦
          w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt (m - g - 2) y) (m - g - 2)) ω))
        M.P.toMeasure ≤ C * (Sψ ^ 2 + Lψ ^ 2) * γ := by
  obtain ⟨J₁, Hcell⟩ := crvar2_mid_cell d hd cstar hcstar κ hκ
  have : NeZero d := ⟨by omega⟩
  refine ⟨J₁, fun J j₀ j₁ hJ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨K, γc, hK, hγc, Hc⟩ := Hcell J j₀ j₁ hJ hj₀ hj₁
  obtain ⟨Cv, γv, hCv, hγv, Hv⟩ :=
    Variance.exists_variance_freshMatrix_cellAvg_le d (cstar := cstar) (B := j₁) hcstar.1
  obtain ⟨γt, hγt, -, Ht⟩ := bkfac_threshold hκ.1 (c := 1) one_pos
  refine ⟨2 * Cv + 2 * K ^ 2, min (min γc γv) γt, lt_min (lt_min hγc hγv) hγt,
    fun γ hγ hγle M hM hRot m g hg1 hgh w hw ψ Sψ Lψ hS hL ↦ ?_⟩
  have := neZero_of_model M
  have hγc' : γ ≤ γc := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγv' : γ ≤ γv := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγt' : γ ≤ γt := hγle.trans (min_le_right _ _)
  obtain ⟨hh0, hγh⟩ := Ht γ hγ hγt'
  have hgB : γ * g ≤ j₁ := by
    have h1 : (g : ℝ) ≤ j₁ * blockLength κ γ := by exact_mod_cast hgh
    calc γ * g ≤ γ * (j₁ * blockLength κ γ) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ = j₁ * (γ * blockLength κ γ) := by ring
      _ ≤ j₁ * 1 := mul_le_mul_of_nonneg_left hγh (Nat.cast_nonneg _)
      _ = j₁ := mul_one _
  set n : ℤ := m - g - 2 with hn
  set L : ℝ := |Lψ| with hLdef
  have hL0 : 0 ≤ L := abs_nonneg _
  have hLb : ∀ A B, |ψ A - ψ B| ≤ L * matrixOperatorNorm (A - B) := fun A B ↦
    (hL A B).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (matrixOperatorNorm_nonneg _))
  have hψm : Measurable ψ := crvar2_measurable_of_lipschitz hLb
  have hS0 : 0 ≤ Sψ := (abs_nonneg _).trans (hS 0)
  have hfin := finite_cellIndex d n (m - 2)
  have hD (y : cellIndex d n (m - 2)) : MeasurableSet (cube (latticePt n (y : Fin d → ℤ)) n) ∧
      cube (latticePt n (y : Fin d → ℤ)) n ⊆ cube 0 m ∧ 0 < volume (cube (latticePt n (y : Fin d → ℤ)) n) :=
    ⟨measurableSet_cube _ _, Variance.freshCell_subset y, volume_cube_pos _ _⟩
  -- `Ξ`
  let θ (y : cellIndex d n (m - 2)) (A : Mat d) : ℝ := w y * ψ (1 + A)
  have hθm (y : cellIndex d n (m - 2)) : Measurable (θ y) :=
    (hψm.comp (continuous_const.add continuous_id).measurable).const_mul _
  have hθb (y : cellIndex d n (m - 2)) (A : Mat d) : |θ y A| ≤ Sψ := by
    simp only [θ, abs_mul]
    exact (mul_le_mul (hw _) (hS _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hθL (y : cellIndex d n (m - 2)) (A A' : Mat d) :
      |θ y A - θ y A'| ≤ L * matrixOperatorNorm (A - A') := by
    have h1 := hLb (1 + A) (1 + A')
    rw [add_sub_add_left_eq_sub] at h1
    calc |θ y A - θ y A'| = |w y| * |ψ (1 + A) - ψ (1 + A')| := by
          simp only [θ]; rw [← mul_sub, abs_mul]
      _ ≤ 1 * (L * matrixOperatorNorm (A - A')) :=
          mul_le_mul (hw _) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  obtain ⟨hZ₁L2, hv⟩ := Hv γ hγ hγv' M hM m g hgB θ Sψ L hθm hθb hθL
  -- `Z`, `Z₁` and the error
  have hmeasQ (y : cellIndex d n (m - 2)) : AEMeasurable (fun ω ↦
      cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω) M.P.toMeasure :=
    gndesc_aemeasurable_cubeMatrix M m 0 (hD y).1 (hD y).2.1
  have hTm (y : cellIndex d n (m - 2)) : AEMeasurable (fun ω ↦
      freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω) M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (E := Fin d → Fin d → ℝ)
      (Fresh.freshMatrix_measurable_and_map_neg M 0 m g _ (hD y)).1
  have hZm : AEMeasurable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) M.P.toMeasure := by
    have h := gndesc_aemeasurable_cellAvg hfin (μ := M.P.toMeasure)
      (F := fun (y : cellIndex d n (m - 2)) ω ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω))
      fun y ↦ (hψm.comp_aemeasurable (hmeasQ y)).const_mul (w y)
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ rfl)
  have hZL2 : MemLp (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
      w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) 2 M.P.toMeasure := by
    refine MemLp.of_bound hZm.aestronglyMeasurable Sψ (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine crvar2_abs_cellAvg_le hfin hS0 fun y ↦ ?_
    rw [abs_mul]
    exact (mul_le_mul (hw _) (hS _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- the `L²` error
  have hN (y : cellIndex d n (m - 2)) : AEMeasurable (fun ω ↦ matrixOperatorNorm
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
        (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω))) M.P.toMeasure :=
    gndesc_measurable_matrixOperatorNorm.comp_aemeasurable
      (gndesc_aemeasurable_add_sub (hmeasQ y) (gndesc_aemeasurable_add_sub aemeasurable_const
        (hTm y)).1).2
  have hcell (y : cellIndex d n (m - 2)) : ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
        (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω)) ^ 2)
      ∂M.P.toMeasure ≤ ENNReal.ofReal ((K * √γ) ^ 2) :=
    crvar2_lintegral_sq_le (hN y).aestronglyMeasurable (by positivity) (by
      rw [ENNReal.ofReal_ofNat]
      exact Hc γ hγ hγc' M hM hRot n m g hg1 (by omega) hgh y y.2 (hD y))
  have hav := crvar2_lintegral_avg_le (μ := M.P.toMeasure) hfin ⟨0, SecondOrder.so_zero_mem_cellIndex n (m - 2)⟩
    (F := fun (y : cellIndex d n (m - 2)) ω ↦ matrixOperatorNorm
      (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
        (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω)) ^ 2)
    (fun y ↦ (hN y).pow_const 2) (fun y ω ↦ sq_nonneg _) hcell
  have hY (ω : ℤ → ShellField d) : (cellAvg (cellIndex d n (m - 2)) (fun y ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d n (m - 2)) fun y ↦ θ y
        (freshMatrix M 0 m g (cube (latticePt n y.val) n) (hD y) ω)) ^ 2 ≤
      L ^ 2 * cellAvg (cellIndex d n (m - 2)) fun y ↦ matrixOperatorNorm
        (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
          (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω)) ^ 2 :=
    crvar2_cellAvg_sq_sub_le_of hfin hw fun y ↦ by
      have h := abs_le.1 (hLb (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω)
        (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω))
      rw [← mul_pow]
      exact sq_le_sq' h.1 h.2
  have hZ₁m : AEMeasurable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦ θ y
      (freshMatrix M 0 m g (cube (latticePt n y.val) n) (hD y) ω)) M.P.toMeasure := by
    have h := gndesc_aemeasurable_cellAvg hfin (μ := M.P.toMeasure)
      (F := fun (y : cellIndex d n (m - 2)) ω ↦ θ y
        (freshMatrix M 0 m g (cube (latticePt n y.val) n) (hD y) ω))
      fun y ↦ (hθm y).comp_aemeasurable (hTm y)
    exact h.congr (Filter.Eventually.of_forall fun ω ↦ rfl)
  have herr : ∫ ω, (cellAvg (cellIndex d n (m - 2)) (fun y ↦
        w y * ψ (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)) -
      cellAvg (cellIndex d n (m - 2)) fun y ↦ θ y
        (freshMatrix M 0 m g (cube (latticePt n y.val) n) (hD y) ω)) ^ 2 ∂M.P.toMeasure ≤
      L ^ 2 * (K * √γ) ^ 2 := by
    refine crvar2_integral_le (by positivity) (fun ω ↦ sq_nonneg _)
      ((hZm.sub hZ₁m).pow_const 2).aestronglyMeasurable ?_
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          matrixOperatorNorm (cubeMatrix M.nu_pos m 0 (cube (latticePt n (y : Fin d → ℤ)) n) ω -
            (1 + freshMatrix M 0 m g (cube (latticePt n (y : Fin d → ℤ)) n) (hD y) ω)) ^ 2)
          ∂M.P.toMeasure :=
          lintegral_mono fun ω ↦ by
            rw [← ENNReal.ofReal_mul (sq_nonneg L)]; exact ENNReal.ofReal_le_ofReal (hY ω)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (L ^ 2) * ENNReal.ofReal ((K * √γ) ^ 2) := mul_le_mul' le_rfl hav
      _ = _ := (ENNReal.ofReal_mul (sq_nonneg L)).symm
  have V := Variance.variance_le_two_variance_add_two_error hZL2 hZ₁L2
  have hLL : L ^ 2 = Lψ ^ 2 := sq_abs _
  have hv' : variance (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦ θ y
      (freshMatrix M 0 m g (cube (latticePt n y.val) n) (hD y) ω)) M.P.toMeasure ≤
      Cv * Lψ ^ 2 * γ := by rw [← hLL]; exact hv
  rw [mul_pow, Real.sq_sqrt hγ.le, hLL] at herr
  have t1 := mul_nonneg hCv.le (mul_nonneg (sq_nonneg Lψ) hγ.le)
  have t2 := mul_nonneg (sq_nonneg K) (mul_nonneg (sq_nonneg Lψ) hγ.le)
  have t3 := mul_nonneg (add_nonneg (mul_nonneg two_pos.le hCv.le) (mul_nonneg two_pos.le (sq_nonneg K)))
    (mul_nonneg (sq_nonneg Sψ) hγ.le)
  nlinarith [V, herr, hv', t1, t2, t3]

end IntermittentField
