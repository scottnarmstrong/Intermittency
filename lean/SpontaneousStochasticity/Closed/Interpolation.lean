module

public import SpontaneousStochasticity.Pairing.ClosedMapL2
public import SpontaneousStochasticity.Resolvent.Killed.Variational
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpontaneousStochasticity.Classical.CubeInterpolation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Interpolation for the closed-cube representatives

The half-Hölder seminorm and supremum of a continuous representative give
the interpolation bound on a side-three cube in the closed-map norm.
-/

public section

namespace SpontaneousStochasticity.Closed

open Algsuperdiff.Section4.Support Homogenization MeasureTheory Pairing Resolvent Set
open scoped ENNReal

/-- A bound for the full half-Hölder norm bounds each closed-cube value and
each half-Hölder difference. -/
theorem closedCube_holderBounds {d : ℕ} {Q : Set (Vec d)}
    {v : C(closure Q, ℝ)} {H : ℝ} (hH : 0 ≤ H)
    (h : (⨆ x : closure Q, ENNReal.ofReal |v x|) +
      pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension v) ≤
      ENNReal.ofReal H) :
    (∀ x, |v x| ≤ H) ∧
      (∀ x y : closure Q, |v x - v y| ≤ H * euclideanDist x.1 y.1 ^ (1 / 2 : ℝ)) := by
  classical
  constructor
  · intro x
    apply (ENNReal.ofReal_le_ofReal_iff hH).mp
    exact (le_iSup (fun x => ENNReal.ofReal |v x|) x).trans
      ((le_self_add (α := ℝ≥0∞) ..).trans h)
  · intro x y
    by_cases hxy : x.1 = y.1
    · have he : x = y := Subtype.ext hxy
      rw [he, sub_self, abs_zero]
      exact mul_nonneg hH (Real.rpow_nonneg (euclideanDist_nonneg _ _) _)
    have hdist : 0 < euclideanDist x.1 y.1 :=
      lt_of_le_of_ne (euclideanDist_nonneg _ _) (Ne.symm (euclideanDist_eq_zero_iff.not.mpr hxy))
    have hquot : ENNReal.ofReal (|v x - v y| / euclideanDist x.1 y.1 ^ (1 / 2 : ℝ)) ≤
        pairingHolderSeminormOn (closure Q) (1 / 2) (pairingClosedMapExtension v) := by
      unfold pairingHolderSeminormOn
      refine le_iSup_of_le x.1 (le_iSup_of_le x.2 (le_iSup_of_le y.1 (le_iSup_of_le y.2
        (le_iSup_of_le hxy ?_))))
      simp only [pairingClosedMapExtension, dite_eq_left x.2, dite_eq_left y.2, Real.norm_eq_abs, Subtype.coe_eta, le_refl]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hdist _)).mp
    exact (ENNReal.ofReal_le_ofReal_iff hH).mp
      (hquot.trans ((le_add_self (α := ℝ≥0∞) ..).trans h))

private theorem closedCube_abs_le_essSup {d : ℕ} {Q : Set (Vec d)} (hQ : IsOpen Q)
    {w : Vec d → ℝ} (hw : ContinuousOn w (closure Q))
    (hf : eLpNormEssSup w (volume.restrict Q) ≠ ⊤) :
    ∀ x ∈ closure Q, |w x| ≤ (eLpNormEssSup w (volume.restrict Q)).toReal := by
  let W := (eLpNormEssSup w (volume.restrict Q)).toReal
  have he : (fun x => min |w x| W) =ᵐ[volume.restrict Q] (fun x => |w x|) := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := volume.restrict Q)] with x hx
    apply min_eq_left
    simpa only [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hf hx
  have hmin : ContinuousOn (fun x => min |w x| W) (closure Q) :=
    hw.abs.inf' continuousOn_const
  have hQe := Measure.eqOn_open_of_ae_eq he hQ (hmin.mono subset_closure)
    (hw.abs.mono subset_closure)
  intro x hx
  exact min_eq_left_iff.mp
    (hQe.of_subset_closure hmin hw.abs subset_closure (Subset.rfl : closure Q ⊆ closure Q) hx)

/-- Interpolation at p = 2 and α = 1/2, in the closed-cube supremum norm. -/
theorem closedCube_interpolation (d : ℕ) :
    let Q := openCube (0 : Vec d) 3
    let hQ := killed_openCube_domain (0 : Vec d) 3
    let : CompactSpace (closure Q) :=
      isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
    letI : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : C(closure Q, ℝ)) (H : ℝ), 0 ≤ H →
        (∀ x, |v x| ≤ H) →
        (∀ x y : closure Q, |v x - v y| ≤ H * euclideanDist x.1 y.1 ^ (1 / 2 : ℝ)) →
        ‖v‖ ≤ C * ‖pairingClosedMapToL2 hQ.isOpen.measurableSet v‖ ^ (1 / ((d : ℝ) + 1)) *
          H ^ (1 - 1 / ((d : ℝ) + 1)) := by
  intro Q hQ
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Q) := hQ.isFiniteMeasure_restrict_volume
  obtain ⟨C, hC⟩ := Classical.cube_interpolation d
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro v H hH hv hh
  classical
  let w := pairingClosedMapExtension v
  let μ := volume.restrict Q
  have hw : ContinuousOn w (closure Q) := continuousOn_pairingClosedMapExtension v
  have hwb : eLpNormEssSup w μ ≤ ENNReal.ofReal H := by
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (μ := volume) hQ.isOpen.measurableSet] with x hx
    simpa only [w, pairingClosedMapExtension, dite_eq_left (subset_closure hx), Real.norm_eq_abs]
      using hv ⟨x, subset_closure hx⟩
  let W := (eLpNormEssSup w μ).toReal
  have hW : W ≤ H :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hwb).trans_eq (ENNReal.toReal_ofReal hH)
  have hnorm : ‖v‖ ≤ W := by
    apply (ContinuousMap.norm_le _ ENNReal.toReal_nonneg).mpr
    intro x
    have hx := closedCube_abs_le_essSup hQ.isOpen hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwb)
      x.1 x.2
    simpa only [w, pairingClosedMapExtension, dite_eq_left x.2, Real.norm_eq_abs] using hx
  have hholder (x : Vec d) (hx : x ∈ closure Q) (y : Vec d) (hy : y ∈ closure Q) :
      |w x - w y| ≤ H * euclideanDist x y ^ (1 / 2 : ℝ) := by
    simpa only [w, pairingClosedMapExtension, dite_eq_left hx, dite_eq_left hy] using
      hh ⟨x, hx⟩ ⟨y, hy⟩
  have hscale : (3 : ℝ) ^ (-(1 / 2 : ℝ) * (1 : ℤ)) * W ≤ H :=
    (mul_le_of_le_one_left ENNReal.toReal_nonneg
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))).trans hW
  have h := hC 1 0 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num) w
    (by simpa only [zpow_one] using hw) H (by simpa only [zpow_one] using hholder)
    (by simpa only [zpow_one] using hscale)
  have hL : ‖pairingClosedMapToL2 hQ.isOpen.measurableSet v‖ =
      (∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
    have hmem : MemLp w 2 μ := memLp_pairingClosedMapExtension hQ.isOpen.measurableSet v
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_pairingClosedMapToL2 hQ.isOpen.measurableSet v),
      hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)) _)]
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
  dsimp only at h
  rw [zpow_one] at h
  change W ≤ C * ((∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^
    (2 * (1 / 2) / ((d : ℝ) + 2 * (1 / 2))) * H ^ (1 - 2 * (1 / 2) / ((d : ℝ) + 2 * (1 / 2))) at h
  rw [← hL, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  exact hnorm.trans (h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    (Real.rpow_nonneg hH _)))

end SpontaneousStochasticity.Closed
