module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.AffineExcess
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Prelim.Compare.Comparison
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Descent.Harmonic
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative

/-!
# Comparison and excess contraction for increment solutions

Section 14 of AZ, lines 159–166. The homogenization error controls the distance to the harmonic
replacement at the selected scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

namespace AnomalousScaling

open FirstOrder TwoLevel

/-- Homogeneous comparison with the energy normalization of Lemma 14.2. -/
theorem inc_compare_harmonic (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (i : ℤ) (a : CoeffField d),
      let U := cube y i
      IsUniformlyElliptic U a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ u v : H1Function U,
      IsDivFormWeakSolutionOn a U u 0 → IsWeaklyHarmonicOn U v →
      (∃ w : H10Function U, w.toH1Function.toFun =ᵐ[volume.restrict U] (u - v).toFun) →
      let B := C * (homogErrorS (1 / 16) 1 y i a σ * foEnergy σ ν U u.grad)
      (3 : ℝ) ^ (-i) * normalizedL2On U (fun x ↦ u.toFun x - v.toFun x) ≤ B ∧
        ∀ ψ : Vec d → Vec d, MemVectorL2 U ψ → fracSeminorm (1 / 4) U ψ ≠ ⊤ →
          |volumeAverage U (fun x ↦ vecDot (u.grad x - v.grad x) (ψ x))| ≤
            B * (3 : ℝ) ^ ((i : ℝ) / 4) * fracFullNorm (1 / 4) i U ψ := by
  obtain ⟨C, hC, hc⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨C, hC, ?_⟩
  intro y i a U ha ν hν hsymm σ hσ u v hu hv htrace B
  have hc' := hc 1 (one_mem _) y i a
  rw [compare_rotCube_one] at hc'
  have hb : B = C * (homogErrorS (1 / 16) 1 y i a σ * (Real.sqrt σ)⁻¹ *
        (Real.sqrt ν * Real.sqrt (volumeAverage U fun x ↦ vecNormSq (u.grad x))) +
      homogErrorS ((1 / 8) / 8) 1 y i a σ *
        (1 + homogErrorS ((1 / 8) / 8) 1 y i a σ) * σ⁻¹ *
        ((3 : ℝ) ^ ((1 / 8) * (i : ℝ)) * (fracSeminorm (1 / 8) U (0 : Vec d → Vec d)).toReal)) := by
    rw [foGood_fracSeminorm_zero, ENNReal.toReal_zero, mul_zero, mul_zero, add_zero]
    simp only [B, foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq, mul_assoc]
  exact hc' ha ν hν hsymm σ hσ 0 MemLp.zero
    (by rw [foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top)
    u v hu (laplacian_of_harmonic σ hv)
    (by simpa only [H1Function.sub_toFun] using htrace) B hb

/-- The excess contracts by a factor of one third after a fixed integer step,
up to the product of the homogenization error and the local energy. -/
theorem inc_excess_one_step (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (y : Vec d) (i : ℤ) (a : CoeffField d),
      let U := cube y i
      IsUniformlyElliptic U a →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ u : H1Function U, IsDivFormWeakSolutionOn a U u 0 →
      affineExcessScaled (i - t) (cube y (i - t)) u.toFun ≤
        (1 / 3 : ℝ) * affineExcessScaled i U u.toFun +
          C * (homogErrorS (1 / 16) 1 y i a σ * foEnergy σ ν U u.grad) := by
  obtain ⟨K, hK, k₀, hstep⟩ := exists_descent_excess_step d
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (3 * K) (by norm_num : (1 : ℝ) < 3)
  let t := max (max 1 k₀) L
  have ht1 : 1 ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht₀ : k₀ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hθ : K * (3 : ℝ) ^ (-(t : ℤ)) ≤ 1 / 3 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) three_pos]
    calc
      K * 3 = 3 * K := mul_comm _ _
      _ ≤ 3 ^ L := hL.le
      _ ≤ 1 * 3 ^ t := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  obtain ⟨B, hB, hcmp⟩ := inc_compare_harmonic d hd
  let T := K + (3 : ℝ) ^ t * Real.sqrt (((3 : ℝ) ^ t) ^ d)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨t, ht1, T * B, mul_nonneg hT hB.le, ?_⟩
  intro y i a U ha ν hν hsymm σ hσ u hu
  obtain ⟨v, hv, htrace, -⟩ := harmonic_replacement u
  have hU := (compare_cube_domain y i).1.isOpen
  obtain ⟨w, hw, hwa⟩ := exists_harmonicRepresentative_full hU hv
  have hwv : w =ᵐ[volume.restrict U] v.toFun := by
    filter_upwards [ae_restrict_of_ae hwa, ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [hx, Set.indicator_of_mem hxU]
  have hsub : (fun x ↦ u.toFun x - v.toFun x) =ᵐ[volume.restrict U] (fun x ↦ u.toFun x - w x) :=
    hwv.mono fun x hx ↦ congrArg (u.toFun x - ·) hx.symm
  have hmem := (u.memL2.sub v.memL2).ae_eq hsub
  have hnorm : normalizedL2On U (fun x ↦ u.toFun x - w x) =
      normalizedL2On U (fun x ↦ u.toFun x - v.toFun x) := by
    unfold normalizedL2On volumeAverage
    rw [integral_congr_ae (hsub.symm.mono fun x hx ↦ congrArg (· ^ (2 : ℕ)) hx)]
  have he := (hcmp y i a ha ν hν hsymm σ hσ u v hu hv htrace).1
  have h := hstep y i t ht₀ u.toFun w hw u.memL2 hmem
  rw [hnorm] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_right hθ ?_)
    (mul_le_mul_of_nonneg_left he hT)).trans_eq ?_)
  · exact mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)
  · simp only [mul_assoc]
    rfl

end AnomalousScaling
