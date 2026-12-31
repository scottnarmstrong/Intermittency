module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.pairIndex
public import IntermittentField.Block.Objects.Basic
public import IntermittentField.Frozen.Defs.profile
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.covTensor
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Proof.Recurrence.Parameters
import AnomalousScaling.Proof.Recurrence.Partition
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Block.Factors.Scales
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Block.Objects.Scales
import IntermittentField.Frozen.height_eq_log_profile_div
import MatrixChaos.Frozen.chat_apply

/-! # The fresh factor of a block (Theorem 4.3(2))

`sections/03-block.tex:70` (Step 1): AZ Theorem 3.7(a),(b) (`fresh_field`) with `V = □_m`, `g = h`,
`D = I_z`, on `bkobjT`; the sub-Gaussian bound gives the fourth moment and `tau = log (S_m / S_L)`
is `height_eq_log_profile_div`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- A nonnegative `X` with `‖X‖_{ψ₂} ≤ B` has `E X⁴ ≤ 64 B⁴` (`e^x ≥ x²/2`). -/
theorem bkfac_lintegral_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {B : ℝ} (hB : 0 < B)
    (h : AnomalousScaling.SubGaussian.psi2Norm X μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ ≤ ENNReal.ofReal (64 * B ^ 4) := by
  have hlt : AnomalousScaling.SubGaussian.psi2Norm X μ < ENNReal.ofReal (2 * B) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have h2 := AnomalousScaling.SubGaussian.lintegral_exp_sq_le_two_of_lt hlt
  have hpt (ω : Ω) : ENNReal.ofReal (X ω ^ 4) ≤
      ENNReal.ofReal (2 * (2 * B) ^ 4) *
        ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / (2 * B) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set x := ‖X ω‖ ^ 2 / (2 * B) ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have := Real.quadratic_le_exp_of_nonneg hx0
    have hX4 : X ω ^ 4 = (2 * B) ^ 4 * x ^ 2 := by
      rw [hx, Real.norm_of_nonneg (hX ω)]
      field_simp
    rw [hX4]
    nlinarith [pow_pos (show 0 < 2 * B by positivity) 4]
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 4) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * (2 * B) ^ 4) *
          ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / (2 * B) ^ 2)) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * (2 * B) ^ 4) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / (2 * B) ^ 2)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 * (2 * B) ^ 4) * 2 := by gcongr
    _ = ENNReal.ofReal (64 * B ^ 4) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Theorem 4.3(2): the fresh factor `T_z` is symmetric, `E |T_z|⁴ ≤ C (γ h)²`, and its covariance
is `log (S_m / S_L) Ĉ` up to `C γ`. -/
theorem bkfac_fresh (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
        IdentDistrib (fun ω ↦ -bkobjT M m L (latticePt nflat i.1) ω)
          (bkobjT M m L (latticePt nflat i.1)) M.P.toMeasure M.P.toMeasure ∧
        ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (bkobjT M m L (latticePt nflat i.1) ω) ^ 4)
            ∂M.P.toMeasure ≤ ENNReal.ofReal (C * (γ * h) ^ 2) ∧
        ∀ a b c e : Fin d,
          |MatrixChaos.covTensor M.P.toMeasure (bkobjT M m L (latticePt nflat i.1)) a b c e -
            Real.log (profile M.nu γ cstar m / profile M.nu γ cstar L) *
              MatrixChaos.chat d a b c e| ≤ C * γ := by
  obtain ⟨J₁, hJ⟩ := fresh_field d hd cstar hcstar κ hκ
  refine ⟨1, le_rfl, J₁, fun J j₀ j₁ hJ₁ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, -, hmain⟩ := hJ J j₀ j₁ hJ₁ hj₀ hj₁
  obtain ⟨γ₁, hγ₁, -, hmain'⟩ := hmain c₀ hc₀ le_rfl
  obtain ⟨γ₂, hγ₂, -, hth⟩ := bkfac_threshold hκ.1 (show 0 < (c₀ / 2) ^ 2 by positivity)
  refine ⟨max (64 * C ^ 4) C, min γ₁ γ₂, lt_min hγ₁ hγ₂,
    fun R _ γ hγ hγle _ M hM hrot nflat _ m hm ↦ ?_⟩
  have hγM : M.gamma = γ := hM.1
  subst hγM
  have hγ₁' : M.gamma ≤ γ₁ := hγle.trans (min_le_left _ _)
  have hγ₂' : M.gamma ≤ γ₂ := hγle.trans (min_le_right _ _)
  obtain ⟨hh, hγh⟩ := hth M.gamma hγ hγ₂'
  have hs := bkfac_scale_le hh.le (by omega : j₀ + 1 ≤ j₁) hm
  intro h L L' i hi
  have hrange : (M.gamma, (2 : ℝ)) ∈ admissibleRange κ c₀ γ₁ := by
    refine ⟨hγ, hγ₁', le_rfl, ?_⟩
    have hpos : 0 < M.gamma * blockLength κ M.gamma := by positivity
    have hsq : Real.sqrt (M.gamma * blockLength κ M.gamma) ≤ c₀ / 2 :=
      Real.sqrt_le_iff.2 ⟨by positivity, hγh⟩
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hpos)]
    linarith
  have hg : ((m - L).toNat : ℤ) = h := by dsimp only [L]; omega
  have hF := hmain' M.gamma 2 hrange M hM hrot m (latticePt nflat 0) (m - L).toNat
    (by omega) (show (((m - L).toNat : ℕ) : ℤ) ≤ j₁ * h by
      have : (1 : ℤ) ≤ j₁ := by omega
      rw [hg]
      nlinarith [hh])
  obtain ⟨hEq, hSub⟩ := AnomalousScaling.Proof.recurrence_child_freshCube hs ⟨i, hi⟩
  have hQ : MeasurableSet (sideCube (latticePt nflat i.1) ((3 : ℝ) ^ (L - 2))) ∧
      sideCube (latticePt nflat i.1) ((3 : ℝ) ^ (L - 2)) ⊆ cube (latticePt nflat 0) m ∧
      0 < volume (sideCube (latticePt nflat i.1) ((3 : ℝ) ^ (L - 2))) := by
    rw [hEq]
    exact ⟨measurableSet_cube _ _, hSub.trans (cube_sub_two_subset _ _), volume_cube_pos _ _⟩
  have hFB := AnomalousScaling.Proof.recurrence_freshMatrix_eq_blockFresh M hs ⟨i, hi⟩
    (m - L).toNat rfl hEq hQ
  have hT : bkobjT M m L (latticePt nflat i.1) = blockFresh M hs ⟨i, hi⟩ :=
    bkobj_eq_blockFresh M hs ⟨i, hi⟩
  obtain ⟨-, hmap, hpsi⟩ := hF.1 _ hQ
  have hcov := (hF.2 (latticePt nflat i.1) ((3 : ℝ) ^ (L - 2)) (by positivity)
    (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by rw [hEq]; exact hSub) hQ).1
  rw [hFB] at hmap hpsi hcov
  have hTm : Measurable (blockFresh M hs ⟨i, hi⟩) :=
    hT ▸ bkobj_measurable_T M m L (latticePt nflat i.1)
  rw [hT]
  have htau : tau M.nu M.gamma cstar (m - (((m - L).toNat : ℕ) : ℤ)) (m - L).toNat =
      Real.log (profile M.nu M.gamma cstar m / profile M.nu M.gamma cstar L) := by
    have e := height_eq_log_profile_div M.nu hγ hcstar.1 (m := m) (l := L - 2) (by omega)
    simp only [height, show L - 2 + 2 = L by omega, show m - (L - 2) - 2 = m - L by omega,
      show ((L - 2 : ℤ) : ℝ) + 2 = L by push_cast; ring] at e
    rw [← e, show m - (((m - L).toNat : ℕ) : ℤ) = L by omega]
  have hBpos : 0 < C * Real.sqrt (M.gamma * (m - L).toNat) := by
    have : (1 : ℤ) ≤ (m - L).toNat := by omega
    have : (0 : ℝ) < ((m - L).toNat : ℕ) := by exact_mod_cast (by omega : 0 < (m - L).toNat)
    positivity
  refine ⟨⟨?_, ?_, hmap⟩, ?_, fun a b c e ↦ ?_⟩
  · exact hTm.neg.aemeasurable
  · exact hTm.aemeasurable
  · refine (bkfac_lintegral_pow_four_le (fun ω ↦ Book.Ch02.matrixOperatorNorm_nonneg _) hBpos
      hpsi).trans (ENNReal.ofReal_le_ofReal ?_)
    have hgR : (((m - L).toNat : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hg
    have hx : 0 ≤ M.gamma * (h : ℝ) := by positivity
    rw [mul_pow, hgR, show (4 : ℕ) = 2 * 2 from rfl, pow_mul (Real.sqrt _), Real.sq_sqrt hx,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hchat : MatrixChaos.chat d a b c e = freshC d a b c e := by
      rw [MatrixChaos.chat_apply hd]
      simp only [freshC, Matrix.one_apply]
      ring
    rw [hchat, ← htau]
    exact (hcov a b c e).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hγ.le)

end IntermittentField
