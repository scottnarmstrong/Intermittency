module

public import AnomalousScaling.FirstOrder.OneShell4.LowerForcing
public import AnomalousScaling.FirstOrder.OneShell4.Forcing
import AnomalousScaling.FirstOrder.OneShell3.Differences
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Model.Core.Facts

/-!
# Inner forcing estimates

On the chain below the child scale, the forcing in (e.fo.band) is the
difference of the two partition forcings plus the upper-band drift.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The two inner-chain forcing bounds of AZ 13:398 and 13:403, with the
geometric factor retained for the sum over testing scales. -/
theorem oneShell_band_inner_forcing (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z y : Vec d) (L t k : ℤ), k ≤ L → t ≤ L →
      cube y t ⊆ cube z L →
      ∀ η : CoeffField d, IsUniformlyElliptic (cube z L) η →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ p ∂volume.restrict (cube z L), symmPart (η p) = ν • (1 : Mat d)) →
      foError (s / 8) σ y t η ≤ 1 →
      ∀ (J J' : ShellField d) (B : ℝ), 0 ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube z L)) J).toReal ≤ B →
      σ⁻¹ * (Root.shellSize 0 k (foNbhd k (cube z L)) J').toReal ≤ B →
      ∀ (w v : H1Function (cube z L)) (g : Vec d → Vec d) (θ : ℝ), 0 ≤ θ →
      IsDivFormWeakSolutionOn η (cube z L) v g → HasFoAmplitude σ s θ y t k g →
      ∀ Γ : ℝ, (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) ≤ Γ →
      ∀ A₀ A₁ : ℝ, 0 ≤ A₀ → 0 ≤ A₁ →
      foB0 z L k y t w.toFun ≤ ENNReal.ofReal A₀ → foB s z L k y t w.toFun ≤ ENNReal.ofReal A₁ →
      ∀ (f : Vec d → Vec d), Continuous f →
      (∀ p ∈ cube z L, vecNorm (f p) ≤ σ * B * (3 : ℝ) ^ (-L)) →
      (∀ p ∈ cube z L, ∀ q ∈ cube z L,
        vecNorm (f p - f q) ≤ σ * B * (3 : ℝ) ^ (-(2 * L)) * vecNorm (p - q)) →
      let G := fun p ↦ partitionForcing J k z L w.toFun p - partitionForcing J' k z L w.toFun p
      let R := B * (3 : ℝ) ^ (t - L) * (foEnergy σ ν (cube y t) v.grad + Γ * θ)
      ∃ F : Vec d → Vec d,
        (F =ᵐ[volume.restrict (cube y t)] fun p ↦
          G p + (v.toFun p - volumeAverage (cube y t) v.toFun) • f p) ∧
        MemVectorL2 (cube y t) F ∧ fracSeminorm s (cube y t) F ≠ ∞ ∧
        foNegForcing σ y t F ≤ C * (B * A₀ + R) ∧
        foForcing σ s y t F ≤ C * (Γ * B * A₁ + R) := by
  obtain ⟨Cg, hCg, HG⟩ := exists_oneShell_band_partition_forcing_le d hs (hs4.trans (by norm_num))
  obtain ⟨Cd, hCd, HD⟩ := oneShell_band_drift_rep d hs hs4
  let C := 4 * (Cg + Cd)
  refine ⟨C, by positivity, ?_⟩
  intro z y L t k hk ht hU η hη ν σ hν hσ hsymm hε J J' B hB hJs hJ's w v g θ hθ
    hv hamp Γ hΓ A₀ A₁ hA₀ hA₁ hosc₀ hosc₁ f hf hsize hlip G R
  let U := cube y t
  let vU := v.restrict (isBox_cube y t).isDomain.isOpen hU
  have hvU := isDivFormWeakSolutionOn_restrict (isBox_cube y t).isDomain.isOpen hU hv
  obtain ⟨D, hae, hD, hDf, hDq⟩ := HD y t L k ht η (compare_isUniformlyElliptic_mono hη hU)
    ν σ hν hσ (ae_restrict_of_ae_restrict_of_subset hU hsymm) hε vU g θ hvU hamp Γ hΓ f B hB hf
    (fun p hp ↦ hsize p (hU hp)) (fun p hp q hq ↦ hlip p (hU hp) q (hU hq))
  have hgrad : vU.grad = v.grad := rfl
  have hDq' : foNegForcing σ y t D + foForcing σ s y t D ≤ Cd * R := by
    simpa only [R, hgrad, mul_assoc] using hDq
  obtain ⟨hG, hGf, -, hGq, hGF⟩ := HG z L k hk y t hU w J J' σ hσ
  obtain ⟨hL, hF, hq, hFF⟩ := oneShell_band_add_forcing hσ y t hG hD hGf hDf
  let Z := σ⁻¹ * ((Root.shellSize 0 k (foNbhd k U) J).toReal +
    (Root.shellSize 0 k (foNbhd k U) J').toReal)
  have hZ : Z ≤ 2 * B := by
    dsimp only [Z]
    rw [mul_add, two_mul]
    exact add_le_add ((os3_shellSize_mono hσ k J hU).trans hJs)
      ((os3_shellSize_mono hσ k J' hU).trans hJ's)
  have hΓ₀ : 0 ≤ Γ := (Real.rpow_nonneg zero_le_three _).trans hΓ
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact mul_nonneg (mul_nonneg hB (zpow_nonneg zero_le_three _))
      (add_nonneg (foEnergy_nonneg ..) (mul_nonneg hΓ₀ hθ))
  have hgq : foNegForcing σ y t G ≤ Cg * (2 * B) * A₀ :=
    hGq.trans (mul_le_mul (mul_le_mul_of_nonneg_left hZ hCg.le)
      (ENNReal.toReal_le_of_le_ofReal hA₀ hosc₀) ENNReal.toReal_nonneg (by positivity))
  have hgF : foForcing σ s y t G ≤ Cg * Γ * (2 * B) * A₁ :=
    hGF.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΓ hCg.le)
      hZ (by positivity) (by positivity))
      (ENNReal.toReal_le_of_le_ofReal hA₁ hosc₁) ENNReal.toReal_nonneg (by positivity))
  refine ⟨G + D, Filter.EventuallyEq.rfl.add hae, hL, hF, ?_, ?_⟩
  · have hdq := (le_add_of_nonneg_right (foForcing_nonneg hσ.le s y t D)).trans hDq'
    unfold C
    nlinarith only [hq, hgq, hdq, mul_nonneg hCg.le hR, mul_nonneg hCd.le (mul_nonneg hB hA₀),
      mul_nonneg hCg.le (mul_nonneg hB hA₀), mul_nonneg hCd.le hR]
  · have hdF := (le_add_of_nonneg_left (foNegForcing_nonneg hσ.le y t D)).trans hDq'
    unfold C
    nlinarith only [hFF, hgF, hdF, mul_nonneg hCg.le hR,
      mul_nonneg hCd.le (mul_nonneg (mul_nonneg hΓ₀ hB) hA₁), mul_nonneg hCd.le hR]

end AnomalousScaling.FirstOrder
