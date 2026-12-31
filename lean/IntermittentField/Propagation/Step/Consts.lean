module

public import IntermittentField.Block.Factors.Mean
public import AnomalousScaling.Frozen.Defs.blockLength
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import IntermittentField.Frozen.block_mean_startup
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Block.Factors.Scales
import AnomalousScaling.Proof.Recurrence.Cells

/-! # (e.prop.cancel) and the Step 4 data of the one-step estimate

`04:112`, `04:123`, `04:132`–`04:134`.
* `pgstep_step4_data`: the block data of Step 4 (`bkfac_mean`, `block_mean_startup`): the means `∫Σ_i` are
  integrable with Frobenius norm `≤ Cγh⁴`, their average is `μ I` with `|μ| ≤ Cγh⁴`, `b_m ≥ 3/4`, `|δ| ≤ 1`
  for `δ = 1 − b_L/b_m`, and `|−δΨ + (1−δ)μΨ| ≤ Cγ F` whenever `|Ψ| ≤ F`.

**Step 4 of the one-step estimate: the cancellation.** `04:132`–`04:134` (e.prop.cancel): with `δ = (b_m − b_L)/b_m`,
`−δΨ + (1−δ) μ Ψ = (Ψ/b_m) (b_{L'} μ − (b_m − b_L) + (b_L − b_{L'}) μ)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

section

/-- (e.prop.cancel): if `b_m ≥ 3/4`, `|Ψ| ≤ F`, `|b_{L'} μ − (b_m − b_L)| ≤ c₁` and
`|μ| |b_L − b_{L'}| ≤ c₂`, then `|−δΨ + (1−δ) μ Ψ| ≤ 2 F (c₁ + c₂)` for `δ = (b_m − b_L)/b_m`. -/
theorem pgstep_cancel {bm bL bL' μ Ψ F c₁ c₂ : ℝ} (hbm : 3 / 4 ≤ bm) (hΨ : |Ψ| ≤ F)
    (h₁ : |bL' * μ - (bm - bL)| ≤ c₁) (h₂ : |μ| * |bL - bL'| ≤ c₂) :
    |-((bm - bL) / bm) * Ψ + (1 - (bm - bL) / bm) * μ * Ψ| ≤ 2 * F * (c₁ + c₂) := by
  have hb : 0 < bm := by linarith
  have e : -((bm - bL) / bm) * Ψ + (1 - (bm - bL) / bm) * μ * Ψ =
      Ψ / bm * ((bL' * μ - (bm - bL)) + (bL - bL') * μ) := by
    field_simp
    ring
  have h3 : |(bL' * μ - (bm - bL)) + (bL - bL') * μ| ≤ c₁ + c₂ := by
    refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul, mul_comm]
    exact h₂
  have hF : 0 ≤ F := (abs_nonneg _).trans hΨ
  have hc : 0 ≤ c₁ + c₂ := (abs_nonneg _).trans h3
  rw [e, abs_mul, abs_div, abs_of_pos hb]
  have h4 : |Ψ| / bm ≤ 2 * F := by
    rw [div_le_iff₀ hb]
    nlinarith
  exact mul_le_mul h4 h3 (abs_nonneg _) (by positivity)

end

variable {d : ℕ}

/-- If the average of matrices of operator norm at most `B` is `μ I`, then `|μ| ≤ B`. -/
private theorem pgstep_abs_avg_le {ι : Type*} [Finite ι] {X : ι → Mat d} {B μ : ℝ} (hd : 0 < d)
    (hX : ∀ i, matrixOperatorNorm (X i) ≤ B) (hB : 0 ≤ B)
    (h : (Nat.card ι : ℝ)⁻¹ • ∑ᶠ i, X i = μ • (1 : Mat d)) : |μ| ≤ B := by
  have := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at h
  have h00 := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at h00
  rw [← h00, abs_mul, abs_inv, Nat.abs_cast]
  have hs : |∑ i, X i ⟨0, hd⟩ ⟨0, hd⟩| ≤ Fintype.card ι * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (abs_entry_le_matrixOperatorNorm _ _ _).trans (hX i)).trans (by simp)
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [h0, hB]
  · have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * B) :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
      _ = _ := by field_simp

/-- **Step 4 data** (`04:132`–`04:134`, Theorem 4.3(5), (7)): for `δ = 1 − b_L/b_m`, `b_m ≥ 3/4`, `|δ| ≤ 1`,
the mean slopes are integrable with `|∫Σ_i|_F ≤ Cγh⁴`, their average is `μ I` with `|μ| ≤ Cγh⁴`, and
`|−δΨ + (1−δ)μΨ| ≤ C γ F` whenever `|Ψ| ≤ F`; also `1 ≤ h` and `√γ h⁵ ≤ 1` (the paper states
`√γ h⁴ ≤ C`; the proof needs the fifth power for `|δ| c₂` and `γh · γh⁴`). -/
theorem pgstep_step4_data (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ →
    j₁ = j₀ + J + 1 → ∃ C γ₀ : ℝ, 0 < γ₀ ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ m : ℤ, nflat + 2 + j₁ * blockLength κ γ ≤ m →
      let h := blockLength κ γ
      let L := m - h
      let L' := L - j₀ * h
      1 ≤ (h : ℝ) ∧ Real.sqrt γ * (h : ℝ) ^ 5 ≤ 1 ∧ 3 / 4 ≤ meanFactor M m ∧
      |1 - meanFactor M L / meanFactor M m| ≤ 1 ∧
      (∀ i ∈ pairIndex d nflat L' L m,
        Integrable (bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
        MatrixChaos.frobNorm (∫ ω, bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2) ω
          ∂M.P.toMeasure) ≤ C * γ * h ^ 4) ∧
      ∃ μ : ℝ, ((Nat.card (pairIndex d nflat L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d nflat L' L m,
            ∫ ω, bkobjSig M m L L' (latticePt nflat i.1.1, latticePt nflat i.1.2) ω
              ∂M.P.toMeasure) = μ • (1 : Mat d) ∧
        |μ| ≤ C * γ * h ^ 4 ∧ ∀ Ψ F : ℝ, |Ψ| ≤ F → ∀ δ : ℝ, δ = 1 - meanFactor M L / meanFactor M m →
          |-δ * Ψ + (1 - δ) * μ * Ψ| ≤ C * γ * F := by
  obtain ⟨Hs, hHs, J₁a, hmean⟩ := bkfac_mean d hd cstar hcstar κ hκ
  obtain ⟨J₁b, hst⟩ := block_mean_startup d hd cstar hcstar κ hκ
  obtain ⟨γ₃, hγ₃, -, hbl⟩ := bkfac_threshold_rpow hκ.1 1 (a := 1 / 2) (by norm_num) 5 one_pos
  refine ⟨Hs, hHs, max J₁a J₁b, fun J j₀ j₁ hJ h1 h2 h3 ↦ ?_⟩
  obtain ⟨C₁, γ₁, hγ₁, hmn⟩ := hmean J j₀ j₁ ((le_max_left _ _).trans hJ) h1 h2 h3
  obtain ⟨C₂, γ₂, hγ₂, hs⟩ := hst J j₀ j₁ ((le_max_right _ _).trans hJ) h1 h2 h3
  have hC1 := abs_nonneg C₁
  have hC2 := abs_nonneg C₂
  refine ⟨(d + 2) * |C₁| * (1 + 2 * |C₂|), min (min γ₁ γ₂) γ₃, lt_min (lt_min hγ₁ hγ₂) hγ₃,
    fun R hR γ hγ hγle hH M hM hRot nflat hflat m hm ↦ ?_⟩
  have := neZero_of_model M
  intro h L L'
  have hγ1 : γ ≤ γ₁ := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ2 : γ ≤ γ₂ := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨h1h, h5'⟩ := hbl γ hγ (hγle.trans (min_le_right _ _))
  have h5 : Real.sqrt γ * (blockLength κ γ : ℝ) ^ 5 ≤ 1 := by
    rw [Real.sqrt_eq_rpow]
    exact_mod_cast h5'
  obtain ⟨hint, μ, hμ, hβ⟩ := hmn R hR γ hγ hγ1 hH M hM hRot nflat hflat m hm
  obtain ⟨-, hbL, hCL, -⟩ := hs γ hγ hγ2 M hM hRot L 0 (L - 2) le_rfl
  obtain ⟨-, hbL', hCL', -⟩ := hs γ hγ hγ2 M hM hRot L' 0 (L' - 2) le_rfl
  obtain ⟨-, hbm, hCm, -⟩ := hs γ hγ hγ2 M hM hRot m 0 (m - 2) le_rfl
  have hsq := Real.sqrt_nonneg γ
  have hbm34 : 3 / 4 ≤ meanFactor M m := by linarith [(abs_le.1 hbm).1, le_abs_self C₂, mul_le_mul_of_nonneg_right (le_abs_self C₂) hsq]
  have hbm54 : meanFactor M m ≤ 5 / 4 := by linarith [(abs_le.1 hbm).2]
  have hbL34 : 3 / 4 ≤ meanFactor M L := by linarith [(abs_le.1 hbL).1]
  have hbL54 : meanFactor M L ≤ 5 / 4 := by linarith [(abs_le.1 hbL).2]
  have hγh : 0 ≤ γ * (h : ℝ) ^ 4 := by positivity
  have hB : 0 ≤ |C₁| * γ * (h : ℝ) ^ 4 := by positivity
  have hCd : (d : ℝ) * |C₁| ≤ (d + 2) * |C₁| * (1 + 2 * |C₂|) := by nlinarith [mul_nonneg hC1 hC2, Nat.cast_nonneg (α := ℝ) d]
  have hCc : 2 * |C₁| * (1 + 2 * |C₂|) ≤ (d + 2) * |C₁| * (1 + 2 * |C₂|) := by
    have : (2 : ℝ) ≤ d + 2 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h0 : 0 ≤ |C₁| * (1 + 2 * |C₂|) := by positivity
    nlinarith
  have hop : ∀ i ∈ pairIndex d nflat L' L m, matrixOperatorNorm
      (∫ ω, bkobjSig M m L L' (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure) ≤
      |C₁| * γ * (h : ℝ) ^ 4 := fun i hi ↦
    ((hint i hi).2).trans (by gcongr; exact le_abs_self _)
  have hμb : |μ| ≤ |C₁| * γ * (h : ℝ) ^ 4 := by
    have := AnomalousScaling.Proof.finite_pairIndex d nflat L' L m
    refine pgstep_abs_avg_le (X := fun i : pairIndex d nflat L' L m ↦ ∫ ω, bkobjSig M m L L' (latticePt nflat i.1.1, latticePt nflat i.1.2) ω ∂M.P.toMeasure) (by omega) (fun i ↦ hop i.1 i.2) hB ?_
    exact hμ
  refine ⟨h1h, h5, hbm34, ?_, fun i hi ↦ ⟨(hint i hi).1, ?_⟩, μ, hμ, hμb.trans ?_, ?_⟩
  · rw [abs_le]
    have hq : meanFactor M L / meanFactor M m ≤ 5 / 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hq0 : 0 ≤ meanFactor M L / meanFactor M m := div_nonneg (by linarith) (by linarith)
    constructor <;> linarith
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hsd : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    refine ((pgstep_frob_le_op _).trans (mul_le_mul_of_nonneg_left (hop i hi) (Real.sqrt_nonneg _))).trans
      ((mul_le_mul_of_nonneg_right hsd hB).trans ?_)
    calc (d : ℝ) * (|C₁| * γ * (h : ℝ) ^ 4) = (d * |C₁|) * (γ * (h : ℝ) ^ 4) := by ring
      _ ≤ ((d + 2) * |C₁| * (1 + 2 * |C₂|)) * (γ * (h : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hCd hγh
      _ = _ := by ring
  · calc |C₁| * γ * (h : ℝ) ^ 4 = |C₁| * (γ * (h : ℝ) ^ 4) := by ring
      _ ≤ ((d + 2) * |C₁| * (1 + 2 * |C₂|)) * (γ * (h : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC1 hC2]) hγh
      _ = _ := by ring
  · intro Ψ F hΨ δ hδ
    have hF : 0 ≤ F := (abs_nonneg _).trans hΨ
    have hbm0 : 0 < meanFactor M m := by linarith
    have hδ' : δ = (meanFactor M m - meanFactor M L) / meanFactor M m := by
      rw [hδ]; field_simp
    have h₁ : |meanFactor M L' * μ - (meanFactor M m - meanFactor M L)| ≤ |C₁| * γ :=
      hβ.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hγ.le)
    have hdiff : |meanFactor M L - meanFactor M L'| ≤ 2 * |C₂| * Real.sqrt γ := by
      have e : meanFactor M L - meanFactor M L' = (meanFactor M L - 1) - (meanFactor M L' - 1) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right (le_abs_self C₂) hsq
      linarith [abs_sub (meanFactor M L - 1) (meanFactor M L' - 1)]
    have h4 : (h : ℝ) ^ 4 ≤ (h : ℝ) ^ 5 := pow_le_pow_right₀ h1h (by norm_num)
    have hsh : Real.sqrt γ * (h : ℝ) ^ 4 ≤ 1 := (mul_le_mul_of_nonneg_left h4 hsq).trans h5
    have h₂ : |μ| * |meanFactor M L - meanFactor M L'| ≤ 2 * |C₁| * |C₂| * γ := by
      calc _ ≤ (|C₁| * γ * (h : ℝ) ^ 4) * (2 * |C₂| * Real.sqrt γ) :=
            mul_le_mul hμb hdiff (abs_nonneg _) hB
        _ = (2 * |C₁| * |C₂| * γ) * (Real.sqrt γ * (h : ℝ) ^ 4) := by ring
        _ ≤ (2 * |C₁| * |C₂| * γ) * 1 :=
            mul_le_mul_of_nonneg_left hsh (by positivity)
        _ = _ := mul_one _
    have := pgstep_cancel hbm34 hΨ h₁ h₂
    rw [hδ']
    calc _ ≤ 2 * F * (|C₁| * γ + 2 * |C₁| * |C₂| * γ) := this
      _ = (2 * |C₁| * (1 + 2 * |C₂|)) * (γ * F) := by ring
      _ ≤ ((d + 2) * |C₁| * (1 + 2 * |C₂|)) * (γ * F) :=
        mul_le_mul_of_nonneg_right hCc (by positivity)
      _ = _ := by ring

end IntermittentField
