module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairIndex
public import IntermittentField.Block.Objects.Basic
import AnomalousScaling.Frozen.block_independence
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Scales

/-! # The lagged factor of a block (Theorem 4.3(3))

`sections/03-block.tex:70` (Step 1): AZ Proposition 3.13(b) at `p' = 1`, on `bkobjP`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- A measurable matrix-valued function is a.e. strongly measurable (`Mat d` has no default
pseudo-metrizable instance, so we go through the pi type). -/
theorem bkfac_aestronglyMeasurable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Mat d} (h : Measurable P) : AEStronglyMeasurable P μ := by
  have key : ∀ Q : Ω → Fin d → Fin d → ℝ, Measurable Q → AEStronglyMeasurable Q μ :=
    fun Q hQ ↦ hQ.aestronglyMeasurable
  exact key P h

/-- Integrability of a matrix-valued function from that of the operator norm of `P − 1`. -/
theorem bkfac_integrable_of_norm_sub_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Ω → Mat d} (hP : AEStronglyMeasurable P μ)
    (h : Integrable (fun ω ↦ Book.Ch02.matrixOperatorNorm (P ω - 1)) μ) : Integrable P μ := by
  refine Integrable.mono' ((integrable_const 1).add h) hP (ae_of_all _ fun ω ↦ ?_)
  have hnn := Book.Ch02.matrixOperatorNorm_nonneg (P ω - 1)
  simp only [Pi.add_apply]
  rw [Matrix.norm_le_iff (by linarith)]
  intro i j
  have h1 := Book.Ch02.abs_entry_le_matrixOperatorNorm (P ω - 1) i j
  have h2 : |(1 : Mat d) i j| ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  calc ‖P ω i j‖ = |(P ω - 1) i j + (1 : Mat d) i j| := by simp
    _ ≤ _ := (abs_add_le _ _).trans (by simp only [Matrix.sub_apply] at h1 ⊢; linarith)

/-- A nonnegative function with `‖f‖_4² ≤ K` has `E f² ≤ K` and is integrable. -/
theorem bkfac_sq_of_eLpNorm_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    {K : ℝ} (h : eLpNorm f 4 μ ^ 2 ≤ ENNReal.ofReal K) :
    Integrable f μ ∧ ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤ ENNReal.ofReal K := by
  have h4 : eLpNorm f 4 μ < ⊤ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    simp [hc] at h
  refine ⟨MemLp.integrable (by norm_num) h4, ?_⟩
  have h2 : eLpNorm f 2 μ ≤ eLpNorm f 4 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left' h2 2).trans h)
  have e : eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂μ) ^ (1 / ((2 : ℝ≥0) : ℝ)) :=
    eLpNorm_nnreal_eq_lintegral (p := 2) two_ne_zero (aestronglyMeasurable_of_eLpNorm_ne_top h4.ne)
  rw [e, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [NNReal.coe_ofNat, one_div, Nat.cast_ofNat, inv_mul_cancel₀ (two_ne_zero' ℝ),
    ENNReal.rpow_one]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.enorm_eq_ofReal (hf0 ω), ENNReal.ofReal_pow (hf0 ω)]
  simp

/-- Theorem 4.3(3): the lagged factor `P_i` has mean `1` and `E |P_i − 1|² ≤ C γ h`. -/
theorem bkfac_lagged (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
      ∀ i ∈ pairIndex d nflat L' L m,
        Integrable (bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2)) M.P.toMeasure ∧
        ∫ ω, bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2) ω ∂M.P.toMeasure = 1 ∧
        ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
            (bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2) ω - 1) ^ 2)
          ∂M.P.toMeasure ≤ ENNReal.ofReal (C * γ * h) := by
  obtain ⟨J₁, hJ⟩ := block_independence d hd cstar hcstar κ hκ
  refine ⟨1, le_rfl, J₁, fun J j₀ j₁ hJ₁ _ hj₀ hj₁ ↦ ?_⟩
  obtain ⟨c₀, γ₁, A₁, C, hc₀, -, hγ₁, -, -, hC, hmain⟩ := (hJ J j₀ j₁ hJ₁ hj₀ hj₁).2
  obtain ⟨γ₂, hγ₂, hγ₂1, hth⟩ := bkfac_threshold hκ.1 (div_pos hc₀ (Nat.cast_add_one_pos j₀))
  refine ⟨C * (j₀ + 1), min (min γ₁ γ₂) (1 / 256), lt_min (lt_min hγ₁ hγ₂) (by norm_num),
    fun R _ γ hγ hγle _ M hM hrot nflat _ m hm ↦ ?_⟩
  have hγM : M.gamma = γ := hM.1
  subst hγM
  have hγ₁' : M.gamma ≤ γ₁ := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγ₂' : M.gamma ≤ γ₂ := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ256 := hγle.trans (min_le_right _ _)
  obtain ⟨hh, hγh⟩ := hth M.gamma hγ hγ₂'
  obtain ⟨r, b, hb, hmr, hL, hL'⟩ := bkobj_residue (j₀ := j₀) hh hm
  have hs := bkfac_scale_le hh.le (by omega : j₀ + 1 ≤ j₁) hm
  intro h L L' i hi
  have hP : bkobjP M m L L' (latticePt nflat i.1, latticePt nflat i.2) = laggedFactor M hs ⟨i, hi⟩ :=
    bkobj_eq_laggedFactor M hs ⟨i, hi⟩
  have hjh : (0 : ℤ) ≤ j₀ * blockLength κ M.gamma := mul_nonneg (by positivity) hh.le
  obtain ⟨hint, -, hmom, -⟩ := hmain M.gamma hγ hγ₁' hγ256 1 le_rfl (by
    have := mul_le_mul_of_nonneg_left hγh (Nat.cast_add_one_pos j₀).le
    rw [mul_div_cancel₀ _ (Nat.cast_add_one_pos j₀).ne'] at this
    linarith) M hM hrot nflat r b hb m L L' hmr hL hL' hs ⟨i, hi⟩ m
    (by dsimp only [L', L, h]; omega) le_rfl
  obtain ⟨hf, hsq⟩ := bkfac_sq_of_eLpNorm_four (fun ω ↦ Book.Ch02.matrixOperatorNorm_nonneg _)
    hmom
  have hPm : AEStronglyMeasurable (laggedFactor M hs ⟨i, hi⟩) M.P.toMeasure := by
    rw [← hP]
    exact bkfac_aestronglyMeasurable (bkobj_measurable_P M m L L' _)
  rw [hP]
  refine ⟨bkfac_integrable_of_norm_sub_one hPm hf, hint, hsq.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))⟩

end IntermittentField
