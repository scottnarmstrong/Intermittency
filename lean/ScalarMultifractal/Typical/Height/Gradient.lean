module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.cubeMatrix
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Dissipation.Moments.Osc.Ancestors
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Genealogy.Split.Main.Scales
import ScalarMultifractal.Frozen.moments_order_one
import ScalarMultifractal.Growth.Directions.Viscous

/-! # The mean gradients of the cells at the orders between one and two (Proposition 10.8, Step 1)

Source: `sections/10b-heights.tex:67`. For `1 ≤ p ≤ 5/2` and `ϱ_{k+2} ≤ 1` the moment of order `p` of `|𝔹_{Q'} ξ|`, for the
ancestor `Q'` of scale `k` of a random cell `Q` of `□_{m-2}`, is `exp (A_d(p) H + O(1 + H/h))` with `H = H_m(k)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Typical.Height

/-- For small `γ` the block length is at least `B` and the orders at most `P` are admissible. -/
theorem exists_threshold {κ : ℝ} (hκ : 2 / 3 < κ) (B P : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      B ≤ (blockLength κ γ : ℝ) ∧ P * (blockLength κ γ : ℝ) * γ ≤ c ∧
        P ≤ c * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  set P' := max P 1
  have hP' : 1 ≤ P' := le_max_right _ _
  obtain ⟨γ₀, h0, h1, H⟩ := exconv_blockLength_threshold hκ (max B 1) (c := min (c / P') ((c / P') ^ 2)) (by positivity)
  refine ⟨γ₀, h0, h1, fun γ hγ hle ↦ ?_⟩
  obtain ⟨hB, hγh⟩ := H γ hγ hle
  have hh : (1 : ℝ) ≤ blockLength κ γ := (le_max_right _ _).trans hB
  have hpos : 0 < γ * (blockLength κ γ : ℝ) := by positivity
  refine ⟨(le_max_left _ _).trans hB, ?_, (le_max_left P 1).trans ?_⟩
  · have h2 := hγh.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_right (le_max_left P 1) hpos.le
    linarith only [h2, h3]
  · have h2 := Real.sqrt_le_sqrt (hγh.trans (min_le_right _ _))
    rw [Real.sqrt_sq (by positivity), le_div_iff₀ (by positivity)] at h2
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    linarith only [h2]

/-- The passage from a logarithmic bound to a two-sided bound in `ℝ≥0∞`. -/
theorem mem_Icc_of_abs_log_le {X : ℝ≥0∞} (h0 : 0 < X) (ht : X < ⊤) {a b : ℝ} (h : |Real.log X.toReal - a| ≤ b) :
    X ∈ Set.Icc (ENNReal.ofReal (Real.exp (a - b))) (ENNReal.ofReal (Real.exp (a + b))) := by
  have hX := ENNReal.toReal_pos h0.ne' ht.ne
  rw [abs_le] at h
  constructor
  · rw [ENNReal.ofReal_le_iff_le_toReal ht.ne, ← Real.le_log_iff_exp_le hX]
    linarith only [h.1]
  · rw [ENNReal.le_ofReal_iff_toReal_le ht.ne (Real.exp_pos _).le, ← Real.log_le_iff_le_exp hX]
    linarith only [h.2]

variable {d : ℕ}

/-- **Step 1.** The moments of the mean gradients of the ancestors of scale `k` of the cells of scale `n`. -/
theorem exists_ancestor_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ 5 / 2 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ n k m : ℤ, n ≤ k → k + 2 ≤ m →
      molecularRatio M.nu γ cstar (k + 2) ≤ 1 →
      let H := height M.nu γ cstar m k
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ω) ξ) ^ p)
          ∂M.P.toMeasure) ∈
        Set.Icc (ENNReal.ofReal (Real.exp (growthExponent d p * H - C * (1 + H / blockLength κ γ))))
          (ENNReal.ofReal (Real.exp (growthExponent d p * H + C * (1 + H / blockLength κ γ)))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c, C, Hs, γ₁, hc, hC, hHs, hγ₁, -, H1, -⟩ := moments_order_one d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, -, H2⟩ := exists_threshold hκ.1 (max 1 (Hs * (1 + 1))) (5 / 2) hc
  set b : ℝ := min (1 / (d : ℝ)) ((d : ℝ) ^ (-(5 / 2 : ℝ) / 2)) with hb
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
  have hlb : 0 ≤ Real.log b⁻¹ := Real.log_nonneg (by rwa [one_le_inv₀ hb0])
  refine ⟨5 * C + Real.log b⁻¹, min γ₁ (min γ₂ 1), by positivity, by positivity,
    fun γ hγ hle M hM hrot p hp hpP ξ hξ n k m hnk hkm hρ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hh, -, hord⟩ := H2 γ hγ hle.2.1
  set h : ℝ := (blockLength κ γ : ℝ)
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  intro H
  have hH0 : 0 ≤ H := gnsplit_height_nonneg hγ hcstar.1 (by omega)
  obtain ⟨hval, hx, hlog⟩ := (H1 γ hγ hle.1 M hM hrot p hp (hpP.trans hord) ξ hξ).1 1 zero_le_one
    ((le_max_right _ _).trans hh) k hρ
  obtain ⟨-, hS0, hSt⟩ := hval m hkm
  obtain ⟨-, hx0, hxt⟩ := hval (k + 2) le_rfl
  have hlog := hlog m hkm
  rw [Real.log_div (ENNReal.toReal_pos hS0.ne' hSt.ne).ne' (ENNReal.toReal_pos hx0.ne' hxt.ne).ne'] at hlog
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hA : growthExponent d p ≤ 5 / 2 := by
    unfold growthExponent
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul hpP (show p + d ≤ 5 / 2 + d by linarith) (by positivity) (by norm_num)
    linarith only [this, hd0]
  have hsq : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hle.2.2
  have h1 : C * p * Real.sqrt γ ≤ 5 / 2 * C := by
    calc C * p * Real.sqrt γ ≤ C * (5 / 2) * 1 := by gcongr
      _ = _ := by ring
  have h2 : C * growthExponent d p / h * min ((1 + 1) * H) (H + Real.log (1 + 1) / 2) ≤ 5 * C * (H / h) := by
    calc _ ≤ C * (5 / 2) / h * ((1 + 1) * H) := by gcongr; exact min_le_left _ _
      _ = _ := by ring
  have hS := mem_Icc_of_abs_log_le hS0 hSt (a := growthExponent d p * H) (b := 5 * C * (1 + H / h)) (by
    rw [abs_le] at hlog hx ⊢
    constructor <;> linarith only [hlog.1, hlog.2, hx.1, hx.2, h1, h2])
  obtain ⟨-, -, -, -, hrow, hrow', hcol, hcol'⟩ :=
    Growth.structureFn_directions d hd cstar hcstar (5 / 2) γ M hM hrot p hp hpP ξ hξ m k hkm
  have hX (ω : ℤ → ShellField d) : (cellAvg (cellIndex d n (m - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n (SecondOrder.soCentre n (k + 2) y)) k) ω) ξ) ^ p) =
      spatialAvg M p m k hkm ξ ω := by
    refine (osc_cellAvg_ancestor hnk (by omega : k ≤ m - 2) fun x : Vec d ↦
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube x k) ω) ξ) ^ p).trans ?_
    rfl
  simp only [hX]
  have e : ENNReal.ofReal (Real.exp (Real.log b⁻¹)) * ENNReal.ofReal b = 1 := by
    rw [Real.exp_log (by positivity), ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hb0.ne', ENNReal.ofReal_one]
  have hHh : 0 ≤ H / h := by positivity
  have cmp {X Y F : ℝ≥0∞} (h3 : X ≤ F) (h4 : ENNReal.ofReal b * F ≤ Y) :
      X ≤ ENNReal.ofReal (Real.exp (Real.log b⁻¹)) * Y := by
    calc X ≤ ENNReal.ofReal (Real.exp (Real.log b⁻¹)) * ENNReal.ofReal b * F := by rw [e, one_mul]; exact h3
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl h4
  have hn : 0 ≤ Real.log b⁻¹ * (H / h) := by positivity
  constructor
  · have h5 := hS.1.trans (cmp hrow' hcol)
    have h6 := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-Real.log b⁻¹)))) h5
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h6
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) h6
    linarith only [hn]
  · refine (cmp hcol' hrow).trans ((mul_le_mul' le_rfl hS.2).trans ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    linarith only [hn]

end ScalarMultifractal.Typical.Height
