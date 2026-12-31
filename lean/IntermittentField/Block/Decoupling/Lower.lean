module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Frozen.Defs.cellMatrix
import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.Proof.Recurrence.Observations
import IntermittentField.Block.Factors.Scales
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix

/-! # The first-scale structure function is bounded below

`03:92`: `𝒮_2(n+2;n) ≥ 1/4`. Here `n+2` is the first scale, where the cell matrix `𝔹_{□_{n+2},□_n}`
differs from `I` by `Cγh` in `L²` (Theorem 4.3(7)), so its columns have unit length up to `1/4`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem dc_half_le (B : Mat d) {e' : Vec d} (he : vecNorm e' = 1) :
    1 / 2 ≤ vecNorm (matVecMul (matTranspose B) e') ^ 2 + matInner (B - 1) (B - 1) := by
  have hv : ∀ x : Vec d, vecNorm x ^ 2 = ∑ i, x i * x i := fun x ↦ by
    rw [vecNorm_sq_eq_vecNormSq]; rfl
  have h1 : (1 : ℝ) = ∑ i, e' i * e' i := by rw [← hv, he]; norm_num
  set v := matVecMul (matTranspose B) e'
  set w := matVecMul (matTranspose (B - 1)) e'
  have hw : ∀ i, e' i = v i - w i := fun i ↦ by
    simp only [v, w, matVecMul, matTranspose, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
    simp [ite_mul]
  have h2 : (1 : ℝ) ≤ 2 * ∑ i, v i * v i + 2 * ∑ i, w i * w i := by
    rw [h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hw i]
    nlinarith [sq_nonneg (v i + w i)]
  have h3 : ∑ i, w i * w i ≤ matInner (B - 1) (B - 1) := by
    have := vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq (matTranspose (B - 1)) e'
    have he2 : vecNormSq e' = 1 := by rw [← vecNorm_sq_eq_vecNormSq, he]; norm_num
    rw [he2, mul_one] at this
    refine this.trans (le_of_eq ?_)
    rw [FirstOrder.dec_matInner_eq, matrixFrobeniusNormSq, Finset.sum_comm]
    simp only [matTranspose, Matrix.transpose_apply, pow_two]
  rw [hv]
  linarith

private theorem dc_cellAvg_single {s : Set (Fin d → ℤ)} (y0 : s) (h : ∀ y : s, y = y0)
    (f : s → ℝ) : cellAvg s f = f y0 := by
  have : Unique s := ⟨⟨y0⟩, h⟩
  rw [cellAvg, finsum_unique, Nat.card_unique, Nat.cast_one, div_one]
  exact congrArg f (h _)

private theorem dc_coord_zero {y : ℤ} {n : ℤ} (h : |((3 : ℝ) ^ n * y)| < (3 : ℝ) ^ n / 2) : y = 0 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) n
  rw [abs_mul, abs_of_pos h3] at h
  have : |(y : ℝ)| < 1 / 2 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have := abs_lt.1 this
  have h1 : (y : ℝ) < 1 := by linarith [this.2]
  have h2 : (-1 : ℝ) < y := by linarith [this.1]
  have h1' : y < 1 := by exact_mod_cast h1
  have h2' : -1 < y := by exact_mod_cast h2
  omega

private theorem dc_measurable_entries {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Mat d}
    (hB : ∀ a b, Measurable fun ω ↦ B ω a b) (e' : Vec d) :
    Measurable (fun ω ↦ vecNorm (matVecMul (matTranspose (B ω)) e') ^ 2) ∧
      Measurable fun ω ↦ matInner (B ω - 1) (B ω - 1) := by
  constructor
  · have hv (ω : Ω) : vecNorm (matVecMul (matTranspose (B ω)) e') ^ 2 =
        ∑ i, (∑ j, B ω j i * e' j) * (∑ j, B ω j i * e' j) := by
      rw [vecNorm_sq_eq_vecNormSq]
      simp only [vecNormSq, vecDot, matVecMul, matTranspose, Matrix.transpose_apply]
    simp_rw [hv]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact (Finset.measurable_sum _ fun j _ ↦ (hB j i).mul_const _).mul
      (Finset.measurable_sum _ fun j _ ↦ (hB j i).mul_const _)
  · simp_rw [FirstOrder.dec_matInner_eq]
    refine Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦ ?_
    simp only [Matrix.sub_apply]
    exact ((hB a b).sub measurable_const).mul ((hB a b).sub measurable_const)

/-- `𝒮_2(n+2;n) ≥ 1/4` for every unit direction, once `γ h` is small (`03:92`). -/
theorem bkdec_structureFn_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 →
    ENNReal.ofReal (1 / 4) ≤ structureFn M e' 2 (n + 2) n le_rfl := by
  obtain ⟨J₁, hJ⟩ := block_mean_startup d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j₀ j₁ hJ₁ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, γs, hγs, hst⟩ := hJ J j₀ j₁ hJ₁ hJ1 hj₀ hj₁
  obtain ⟨γt, hγt, -, hth⟩ := bkfac_threshold hκ.1 (c := 1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨min γs γt, lt_min hγs hγt, fun γ hγ hγle M hM hrot n e' he ↦ ?_⟩
  obtain ⟨hh, hγh⟩ := hth γ hγ (hγle.trans (min_le_right _ _))
  obtain ⟨-, -, -, h4⟩ := hst γ hγ (hγle.trans (min_le_left _ _)) M hM hrot (n + 2) 0 n (by omega)
  have hCγh : C * γ * blockLength κ γ ≤ 1 / 4 := by
    have h0 : 0 ≤ γ * (blockLength κ γ : ℝ) := by positivity
    have h1 : (4 * (|C| + 1)) * (γ * (blockLength κ γ : ℝ)) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hγh
      linarith
    nlinarith [le_abs_self C, abs_nonneg C]
  have h4' := h4 (by
    have : (n + 2 - n - 2 : ℤ) = 0 := by ring
    rw [this]; exact mul_nonneg (by positivity) (by omega))
  have := neZero_of_model M
  have hz : (0 : Fin d → ℤ) - 0 ∈ cellIndex d n (n + 2 - 2) := by
    simpa only [sub_zero] using Proof.recurrence_zero_mem_cellIndex d n (n + 2 - 2)
  set B : (ℤ → ShellField d) → Mat d := fun ω ↦ cellMatrix M.nu_pos (le_refl (n + 2)) hz ω with hB
  have hBm := dc_measurable_entries (B := B) (fun a b ↦ measurable_cellMatrix M.nu_pos _ hz a b) e'
  have hcube (ω : ℤ → ShellField d) :
      cubeMatrix M.nu_pos (n + 2) (latticePt (n + 2 - 2) 0) (cube (latticePt n 0) n) ω = B ω := by
    have := cubeMatrix_eq_cellMatrix M.nu_pos (le_refl (n + 2)) hz ω
    simpa only [TwoLevel.latticePt_zero] using this
  have h0S : cube (latticePt n (0 : Fin d → ℤ)) n ⊆
      cube (latticePt (n + 2 - 2) (0 : Fin d → ℤ)) (n + 2 - 2) := by
    simp only [TwoLevel.latticePt_zero, add_sub_cancel_right]
    exact Set.Subset.rfl
  have hS : ∀ y : {y | cube (latticePt n y) n ⊆ cube (latticePt (n + 2 - 2) 0) (n + 2 - 2)},
      y = ⟨0, h0S⟩ := by
    intro y
    refine Subtype.ext (funext fun i ↦ dc_coord_zero (n := n) ?_)
    have h1 := TwoLevel.chain_mem_cube.mp (y.2 (TwoLevel.twoRem_centre_mem_cube (latticePt n y.1) n)) i
    simpa [latticePt, TwoLevel.latticePt_zero, add_sub_cancel_right] using h1
  have hI : ∀ y : cellIndex d n (n + 2 - 2), y = ⟨0, Proof.recurrence_zero_mem_cellIndex d n _⟩ := by
    intro y
    refine Subtype.ext (funext fun i ↦ dc_coord_zero (n := n) ?_)
    have h1 := (mem_openCubeSet_originCube_iff.mp y.2) i
    simp only [add_sub_cancel_right, Pi.smul_apply, smul_eq_mul] at h1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  have hf : structureFn M e' 2 (n + 2) n le_rfl =
      ∫⁻ ω, ENNReal.ofReal (vecNorm (matVecMul (matTranspose (B ω)) e') ^ 2) ∂M.P.toMeasure := by
    unfold structureFn
    refine lintegral_congr fun ω ↦ ?_
    rw [dc_cellAvg_single _ hI, Real.rpow_two]
  have hm : ∫⁻ ω, ENNReal.ofReal (matInner (B ω - 1) (B ω - 1)) ∂M.P.toMeasure ≤
      ENNReal.ofReal (1 / 4) := by
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h4'.trans (ENNReal.ofReal_le_ofReal hCγh))
    rw [dc_cellAvg_single _ hS]
    simp only [hcube]
  have hkey : ENNReal.ofReal (1 / 2) ≤ structureFn M e' 2 (n + 2) n le_rfl +
      ∫⁻ ω, ENNReal.ofReal (matInner (B ω - 1) (B ω - 1)) ∂M.P.toMeasure := by
    rw [hf]
    refine le_trans ?_ (le_of_eq (lintegral_add_left (ENNReal.measurable_ofReal.comp hBm.1) _))
    calc ENNReal.ofReal (1 / 2) = ∫⁻ _ : ℤ → ShellField d, ENNReal.ofReal (1 / 2) ∂M.P.toMeasure := by
          simp
      _ ≤ _ := lintegral_mono fun ω ↦ by
          simp only [Function.comp_apply]
          have hm0 : 0 ≤ matInner (B ω - 1) (B ω - 1) := by
            rw [FirstOrder.dec_matInner_eq]
            exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _
          rw [← ENNReal.ofReal_add (by positivity) hm0]
          exact ENNReal.ofReal_le_ofReal (dc_half_le (B ω) he)
  by_contra hlt
  push Not at hlt
  have h3 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm) hlt hm
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num]
    at h3
  exact absurd hkey (not_le.2 h3)

end IntermittentField
