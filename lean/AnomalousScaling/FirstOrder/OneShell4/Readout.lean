module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.ChainA.Boxes
public import Algsuperdiff.Section4.Support.Dirichlet
public import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Core.Facts
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseMeanComparison

/-!
# Propagation across the child scale

The chain and Dirichlet estimates in AZ 13:369–375 bound the slope of the
difference on the grandchild. The forcing on the lower chain may change
with the testing scale since its additive constant does not affect the
equation.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
  (isDivFormWeakSolutionOn_restrict normalizedL2On_sub_volumeAverage_le)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The three propagation estimates of AZ 13:369–375, before bounding the
error-weighted summands and splitting off the centred shell terms. -/
theorem exists_oneShell_band_readout_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x z y : Vec d) (L' L m : ℤ),
      L' ≤ L - 6 → ∀ hmax : L - 6 ≤ m - 2,
      ∀ (hP : cube y (m - 2) ⊆ cube x m) (hV : cube y (L - 6) ⊆ cube z L),
      ∀ (a b : CoeffField d), IsUniformlyElliptic (cube x m) a →
        IsUniformlyElliptic (cube z L) b →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ w ∂volume.restrict (cube x m), symmPart (a w) = ν • (1 : Mat d)) →
      (∀ᵐ w ∂volume.restrict (cube z L), symmPart (b w) = ν • (1 : Mat d)) →
      ∀ (u : H10Function (cube x m)) (v : H10Function (cube z L))
        (gP gV : Vec d → Vec d) (gB : ℤ → Vec d → Vec d),
      let ho (t : ℤ) := (isBox_cube y t).isDomain.isOpen
      let hPu : cube y (L - 6) ⊆ cube x m :=
        (compare_cube_mono y hmax).trans hP
      let w := u.toH1Function.restrict (ho (L - 6)) hPu -
        v.toH1Function.restrict (ho (L - 6)) hV
      IsDivFormWeakSolutionOn a (cube x m) u.toH1Function gP →
      IsDivFormWeakSolutionOn b (cube z L) v.toH1Function gV →
      MemVectorL2 (cube x m) gP → fracSeminorm s (cube x m) gP ≠ ∞ →
      MemVectorL2 (cube z L) gV → fracSeminorm s (cube z L) gV ≠ ∞ →
      (∀ t ∈ Finset.Ioc (L - 6) (m - 2), fracSeminorm s (cube y t) gP ≠ ∞) →
      (∀ t ∈ Finset.Ioc L' (L - 6), MemVectorL2 (cube y t) (gB t) ∧
        fracSeminorm s (cube y t) (gB t) ≠ ∞) →
      (∀ t ∈ Finset.Ioc L' (L - 6), ∀ ht : t ≤ L - 6,
        IsDivFormWeakSolutionOn a (cube y t) (w.restrict (ho t) (compare_cube_mono y ht)) (gB t)) →
      ∀ hw : MemLp w.toFun 2 (volume.restrict (cube y L')),
      let term (z₀ : Vec d) (t : ℤ) (η : CoeffField d) (G g : Vec d → Vec d) :=
        let e := foError (s / 8) σ z₀ t η
        e * foEnergy σ ν (cube z₀ t) G + e * (1 + e) * foForcing σ s z₀ t g + foNegForcing σ z₀ t g
      vecNorm (affineSlope (cube y L') (isBox_cube y L').affineDomain (hw.toLp w.toFun)) ≤ C *
        (term x m a u.toH1Function.grad gP +
          (∑ t ∈ Finset.Ioc (L - 6) (m - 2), term y t a u.toH1Function.grad gP) +
          term z L b v.toH1Function.grad gV +
          ∑ t ∈ Finset.Ioc L' (L - 6), term y t a w.grad (gB t)) := by
  obtain ⟨A, hA, HA⟩ := fo_propagation_chain d hd hs hs8
  obtain ⟨B, hB, HB⟩ := fo_propagation_dirichlet d hd hs hs8
  let V : ℝ := (3 : ℝ) ^ (6 + 3 * (d : ℝ))
  have hV0 : 0 < V := Real.rpow_pos_of_pos three_pos _
  refine ⟨A * (A * (14 * 3 ^ d * B + 1) + V * B + 1), by positivity, ?_⟩
  intro x z y L' L m hmin hmax hP hV a b ha hb ν σ hν hσ hsa hsb u v gP gV gB ho hPu w
    hu hv hgP hfsP hgV hfsV hfb hgB hwB hw term
  let U := u.toH1Function
  let W := v.toH1Function
  let A₁ := term x m a U.grad gP
  let A₂ := ∑ t ∈ Finset.Ioc (L - 6) (m - 2), term y t a U.grad gP
  let A₃ := term z L b W.grad gV
  let A₄ := ∑ t ∈ Finset.Ioc L' (L - 6), term y t a w.grad (gB t)
  have ht0 (z₀ : Vec d) (t : ℤ) (η : CoeffField d) (G g : Vec d → Vec d) :
      0 ≤ term z₀ t η G g := by
    have he := foError_nonneg (by linarith only [hs] : 0 < s / 8) σ z₀ t η
    exact add_nonneg
      (add_nonneg (mul_nonneg he (foEnergy_nonneg ..))
        (mul_nonneg (mul_nonneg he (by linarith only [he])) (foForcing_nonneg hσ.le ..)))
      (foNegForcing_nonneg hσ.le ..)
  have hA₁ : 0 ≤ A₁ := ht0 ..
  have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ ↦ ht0 ..
  have hA₃ : 0 ≤ A₃ := ht0 ..
  have hA₄ : 0 ≤ A₄ := Finset.sum_nonneg fun _ _ ↦ ht0 ..
  have hzero (z₀ : Vec d) (t : ℤ) (g : Vec d → Vec d) :
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube z₀ t) 0 (g - g) := by
    rw [sub_self]
    intro φ
    simp only [H1Function.zero_grad, Pi.zero_apply, matVecMul_zero, vecDot_zero_left, integral_zero,
      neg_zero]
  have hzb (z₀ : Vec d) (t : ℤ) (h : H10Function (cube z₀ t)) :
      ∃ w : H10Function (cube z₀ t), w.toH1Function.toFun
        =ᵐ[volume.restrict (cube z₀ t)] fun y ↦ h.toH1Function.toFun y - (0 : H1Function (cube z₀ t)).toFun y :=
    ⟨h, Filter.Eventually.of_forall fun _ ↦ by
      simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero]⟩
  have hp := HB x m a ha ν hν hsa σ hσ gP gP hgP hfsP hgP U 0 hu (hzero x m gP) (hzb x m u)
    (s / 8) (Or.inl rfl)
  have hv := HB z L b hb ν hν hsb σ hσ gV gV hgV hfsV hgV W 0 hv (hzero z L gV) (hzb z L v)
    (s / 8) (Or.inl rfl)
  simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] at hp hv
  change _ ≤ B * A₁ at hp
  change _ ≤ B * A₃ at hv
  have hcut (z₀ y₀ : Vec d) (j k : ℤ) (hsu : cube y₀ k ⊆ cube z₀ j)
      {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube z₀ j))) :
      cubeOscillation (cube y₀ k) k f ≤
        ((3 : ℝ) ^ (1 + (d : ℝ) / 2)) ^ (j - k) *
          ((3 : ℝ) ^ (-j) * normalizedL2On (cube z₀ j) f) := by
    let V := cube y₀ k
    let W := cube z₀ j
    have hW := isBox_cube z₀ j
    have hV := isBox_cube y₀ k
    have hVR := hV.isDomain.isOpen.measurableSet
    have hVf : MemLp f 2 (volume.restrict V) := hf.mono_measure (Measure.restrict_mono hsu le_rfl)
    have hvol : Real.sqrt ((volume W).toReal / (volume V).toReal) =
        (3 : ℝ) ^ ((d : ℝ) / 2 * ((j : ℝ) - k)) := by
      rw [(compare_cube_domain z₀ j).2.2.2, (compare_cube_domain y₀ k).2.2.2, ← div_pow,
        ← zpow_sub₀ (three_ne_zero' ℝ), Real.sqrt_eq_rpow, ← Real.rpow_intCast 3 (j - k),
        ← Real.rpow_natCast _ d, ← Real.rpow_mul zero_le_three, ← Real.rpow_mul zero_le_three]
      congr 1
      push_cast
      ring
    have : IsFiniteMeasure (volume.restrict V) :=
      isFiniteMeasure_restrict.2 (volume_cube_lt_top y₀ k).ne
    have hosc := normalizedL2On_sub_volumeAverage_le hVR hV.volume_toReal_pos
      (volume_cube_lt_top y₀ k).ne (hVf.integrable one_le_two) hVf.integrable_sq 0
    simp only [sub_zero] at hosc
    have hcmp := normalizedL2On_le_of_subset hsu hW.volume_toReal_pos hV.volume_toReal_pos
      hf.integrable_sq
    refine (mul_le_mul_of_nonneg_left (hosc.trans hcmp) (zpow_nonneg zero_le_three _)).trans_eq ?_
    rw [hvol, ← Real.rpow_intCast 3 (-k), ← Real.rpow_intCast _ (j - k),
      ← Real.rpow_mul zero_le_three, ← Real.rpow_intCast 3 (-j)]
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 2
    push_cast
    ring
  have hp0 : cubeOscillation (cube y (m - 2)) (m - 2) U.toFun ≤ 9 * 3 ^ d * (B * A₁) := by
    refine (hcut x y m (m - 2) hP U.memL2).trans ?_
    have he : ((3 : ℝ) ^ (1 + (d : ℝ) / 2)) ^ (m - (m - 2)) = 9 * 3 ^ d := by
      rw [show m - (m - 2) = 2 by omega, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three,
        show (1 + (d : ℝ) / 2) * ((2 : ℤ) : ℝ) = 2 + d by push_cast; ring,
        Real.rpow_add three_pos, Real.rpow_natCast]
      norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hv0 : cubeOscillation (cube y (L - 6)) (L - 6) W.toFun ≤ V * (B * A₃) := by
    refine (hcut z y L (L - 6) hV W.memL2).trans ?_
    have he : ((3 : ℝ) ^ (1 + (d : ℝ) / 2)) ^ (L - (L - 6)) = V := by
      rw [show L - (L - 6) = 6 by omega, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three]
      congr 1
      push_cast
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hv hV0.le
  let UP := U.restrict (ho (m - 2)) hP
  have hUP t (ht : t ≤ m - 2) : cube y t ⊆ cube x m := (compare_cube_mono y ht).trans hP
  have hmP t (ht : t ≤ m - 2) :
      MemVectorL2 (cube y t) gP := hgP.mono_measure (Measure.restrict_mono (hUP t ht) le_rfl)
  have hpchain := HA y (L - 6) (m - 2) hmax a (compare_isUniformlyElliptic_mono ha hP) ν hν
    (ae_restrict_of_ae_restrict_of_subset hP hsa) σ hσ UP 0 (fun _ ↦ gP) (fun _ ↦ gP)
    (fun t ht ↦ ⟨hmP t (Finset.mem_Ioc.1 ht).2, hfb t ht, hmP t (Finset.mem_Ioc.1 ht).2⟩)
    (fun t _ ht ↦ ⟨isDivFormWeakSolutionOn_restrict (ho t) (hUP t ht) hu, hzero y t gP⟩)
    (s / 8) (Or.inl rfl)
    ((U.memL2.mono_measure (Measure.restrict_mono hPu le_rfl)).sub (MemLp.zero))
  simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] at hpchain
  have hP₀ : cubeOscillation (cube y (L - 6)) (L - 6) U.toFun ≤ A * (9 * 3 ^ d * (B * A₁) + A₂) := by
    refine (le_add_of_nonneg_right (vecNorm_nonneg _)).trans (hpchain.trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left hp0 _) hA.le
  have hsplit : cubeOscillation (cube y (L - 6)) (L - 6) w.toFun ≤
      cubeOscillation (cube y (L - 6)) (L - 6) U.toFun +
        cubeOscillation (cube y (L - 6)) (L - 6) W.toFun := by
    rw [H1Function.sub_toFun]
    exact osa_cubeOscillation_sub_le y (L - 6)
      (U.memL2.mono_measure (Measure.restrict_mono hPu le_rfl))
      (W.memL2.mono_measure (Measure.restrict_mono hV le_rfl))
  have hBchain := HA y L' (L - 6) hmin a (compare_isUniformlyElliptic_mono ha hPu) ν hν
    (ae_restrict_of_ae_restrict_of_subset hPu hsa) σ hσ w 0 gB gB
    (fun t ht ↦ ⟨(hgB t ht).1, (hgB t ht).2, (hgB t ht).1⟩)
    (fun t ht hle ↦ ⟨hwB t ht hle, hzero y t (gB t)⟩)
    (s / 8) (Or.inl rfl) (hw.sub MemLp.zero)
  simp only [H1Function.zero_toFun, Pi.zero_apply, sub_zero] at hBchain
  have hO : 0 ≤ cubeOscillation (cube y L') L' w.toFun := by
    exact mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  calc
    _ ≤ A * (cubeOscillation (cube y (L - 6)) (L - 6) w.toFun + A₄) :=
      (le_add_of_nonneg_left hO).trans hBchain
    _ ≤ A * (A * (9 * 3 ^ d * (B * A₁) + A₂) + V * (B * A₃) + A₄) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (hsplit.trans (add_le_add hP₀ hv0)) _) hA.le
    _ ≤ _ := by
      have hterms : A * (9 * 3 ^ d * (B * A₁) + A₂) + V * (B * A₃) + A₄ ≤
          (A * (14 * 3 ^ d * B + 1) + V * B + 1) * (A₁ + A₂ + A₃ + A₄) := by
        have hn : (0 : ℝ) ≤ 3 ^ d := by positivity
        have hK : 0 ≤ A * (14 * 3 ^ d * B + 1) + V * B + 1 := by positivity
        nlinarith only [mul_nonneg hA.le (mul_nonneg (mul_nonneg hn hB.le) hA₁),
          mul_nonneg (by positivity : 0 ≤ A + V * B + 1) hA₁,
          mul_nonneg (by positivity : 0 ≤ A * (14 * 3 ^ d * B) + V * B + 1) hA₂,
          mul_nonneg (by positivity : 0 ≤ A * (14 * 3 ^ d * B + 1) + 1) hA₃,
          mul_nonneg (by positivity : 0 ≤ A * (14 * 3 ^ d * B + 1) + V * B) hA₄]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterms hA.le

end AnomalousScaling.FirstOrder
