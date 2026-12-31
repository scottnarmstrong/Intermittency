module

public import AnomalousScaling.FirstOrder.OneShell4.ForcedDrift
import all AnomalousScaling.FirstOrder.OneShellA.Add
import AnomalousScaling.FirstOrder.OneShell3.Tools
import AnomalousScaling.Prelim.HomogDet.Energy
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Regularity.MeasurableRepresentative

/-!
# Forcing on the lower chain

Both the shell forcing and the drift contribute to the negative and fractional
norms in the propagation estimate (AZ 13:398–403).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- Adding the lower-chain shell forcing and drift preserves their square
integrability and fractional regularity. -/
theorem oneShell_band_add_forcing {d : ℕ} [NeZero d] {s σ : ℝ} (hσ : 0 < σ)
    (x : Vec d) (t : ℤ) {g D : Vec d → Vec d}
    (hg : MemVectorL2 (cube x t) g) (hD : MemVectorL2 (cube x t) D)
    (hgf : fracSeminorm s (cube x t) g ≠ ∞) (hDf : fracSeminorm s (cube x t) D ≠ ∞) :
    MemVectorL2 (cube x t) (g + D) ∧ fracSeminorm s (cube x t) (g + D) ≠ ∞ ∧
      foNegForcing σ x t (g + D) ≤ foNegForcing σ x t g + foNegForcing σ x t D ∧
      foForcing σ s x t (g + D) ≤ 2 * (foForcing σ s x t g + foForcing σ s x t D) := by
  have hn (U : Set (Vec d)) (f : Vec d → Vec d) :
      volumeAverageVec U (fun p ↦ -f p) = -volumeAverageVec U f := by
    funext a
    simp only [volumeAverageVec, volumeAverage, Pi.neg_apply, integral_neg, mul_neg]
  have hq : foNegForcing σ x t (fun p ↦ -D p) = foNegForcing σ x t D := by
    unfold foNegForcing
    simp only [hn, neg_sub_neg, ← neg_sub (D _) (volumeAverageVec (cube x t) D)]
    simp only [besovNegSeminorm, hn, vecNormSq, vecDot, Pi.neg_apply, neg_mul_neg]
  have hneg := os3_negForcing_sub_le hσ x t hg
    (show MemVectorL2 (cube x t) (fun p ↦ -D p) from hD.neg)
  simp only [sub_neg_eq_add, hq] at hneg
  have hsadd := osa_fracSeminorm_add_le s (cube x t) hg.aemeasurable hD.aemeasurable
  have hsumf := ENNReal.add_ne_top.mpr ⟨hgf, hDf⟩
  have htwo := ENNReal.mul_ne_top (show (2 : ℝ≥0∞) ≠ ⊤ from ENNReal.ofNat_ne_top) hsumf
  refine ⟨hg.add hD, ne_top_of_le_ne_top htwo hsadd, hneg, ?_⟩
  have hf := ENNReal.toReal_mono htwo hsadd
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hgf hDf, ENNReal.toReal_ofNat] at hf
  unfold foForcing
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf
    (Real.rpow_nonneg zero_le_three _)) (inv_nonneg.2 hσ.le)).trans_eq ?_
  ring

/-- The drift estimate applied to an arbitrary Sobolev representative of the
child response. The returned forcing agrees with the product in (e.fo.band)
on the testing cube. -/
theorem oneShell_band_drift_rep (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t L k : ℤ), t ≤ L →
      ∀ η : CoeffField d, IsUniformlyElliptic (cube x t) η →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ y ∂volume.restrict (cube x t), symmPart (η y) = ν • (1 : Mat d)) →
      foError (s / 8) σ x t η ≤ 1 →
      ∀ (v : H1Function (cube x t)) (g : Vec d → Vec d) (θ : ℝ),
      IsDivFormWeakSolutionOn η (cube x t) v g → HasFoAmplitude σ s θ x t k g →
      ∀ Γ : ℝ, (3 : ℝ) ^ (s * max ((t : ℝ) - k) 0) ≤ Γ →
      ∀ (f : Vec d → Vec d) (B : ℝ), 0 ≤ B → Continuous f →
      (∀ y ∈ cube x t, Homogenization.Book.Ch02.vecNorm (f y) ≤ σ * B * (3 : ℝ) ^ (-L)) →
      (∀ y ∈ cube x t, ∀ z ∈ cube x t,
        Homogenization.Book.Ch02.vecNorm (f y - f z) ≤
          σ * B * (3 : ℝ) ^ (-(2 * L)) * Homogenization.Book.Ch02.vecNorm (y - z)) →
      ∃ D : Vec d → Vec d,
        (D =ᵐ[volume.restrict (cube x t)] fun y ↦
          (v.toFun y - volumeAverage (cube x t) v.toFun) • f y) ∧
        MemVectorL2 (cube x t) D ∧ fracSeminorm s (cube x t) D ≠ ∞ ∧
        foNegForcing σ x t D + foForcing σ s x t D ≤
          C * B * (3 : ℝ) ^ (t - L) * (foEnergy σ ν (cube x t) v.grad + Γ * θ) := by
  obtain ⟨C, hC, HC⟩ := exists_oneShell_band_child_drift_le d hs hs4
  refine ⟨C, hC, ?_⟩
  intro x t L k ht η hη ν σ hν hσ hsymm hε v g θ hsol hamp Γ hΓ f B hB hf hsize hlip
  obtain ⟨w, hwm, hw, hgrad⟩ := Homogenization.exists_measurableRep v
  have hsol' : IsDivFormWeakSolutionOn η (cube x t) w g := by
    intro φ
    rw [hgrad]
    exact hsol φ
  have hen : foEnergy σ ν (cube x t) w.grad = foEnergy σ ν (cube x t) v.grad := by
    rw [hgrad]
  have havg : volumeAverage (cube x t) w.toFun = volumeAverage (cube x t) v.toFun := by
    unfold volumeAverage
    rw [integral_congr_ae hw]
  refine ⟨fun y ↦ (w.toFun y - volumeAverage (cube x t) w.toFun) • f y, ?_, ?_⟩
  · exact hw.mono fun y hy ↦ by simp only [hy, havg]
  · exact HC x t L k ht η hη ν σ hν hσ hsymm hε w hwm g θ hsol' hamp Γ hΓ
      (foEnergy σ ν (cube x t) v.grad) hen.le f B hB hf hsize hlip

end AnomalousScaling.FirstOrder
