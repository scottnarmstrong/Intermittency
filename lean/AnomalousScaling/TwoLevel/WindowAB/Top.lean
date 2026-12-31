module

public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.TwoLevel.ChainC.HarmonicSplit
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Affine data on the whole domain

The deterministic estimate for AZ Lemma 9.5(a) (09:272–275). The difference
with the affine datum has zero trace, so the harmonic part in the split vanishes.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- On the whole domain, the affine defect is bounded by the error at order
(1/16) times the affine energy bound. This estimate holds for every unit datum. -/
theorem exists_two_window_top_defect (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (m : ℤ) (a : CoeffField d),
      let D := cube z m
      IsUniformlyElliptic D a → ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict D, symmPart (a x) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (e : Vec d), vecNorm e = 1 →
      ∀ u : H1Function D, IsDivFormWeakSolutionOn a D u 0 →
      (∃ w : H10Function D, w.toH1Function.toFun =ᵐ[volume.restrict D]
        fun x ↦ u.toFun x - vecDot e x) →
      let E := homogErrorS (1 / 16) 1 z m a σ
      (3 : ℝ) ^ (-m) * normalizedL2On D (fun x ↦ u.toFun x - vecDot e x) ≤
        C * E * (1 + 2 * E) := by
  obtain ⟨C, hC, HC⟩ := exists_chain_harmonic_split d hd (s := 1 / 8) (by norm_num) le_rfl
  refine ⟨C, hC, ?_⟩
  intro z m a D ha ν hν hsym σ hσ e he u hu hbc E
  let : IsFiniteMeasure (volumeMeasureOn D) :=
    (isBox_cube z m).isDomain.isBoundedDomain.isFiniteMeasure_restrict_volume
  let ℓ : H1Function D := H1Function.affineOnIsSobolevRegularDomain (isBox_cube z m).isDomain.isSobolevRegularDomain e
  have hℓ (x : Vec d) : ℓ.toFun x = vecDot e x :=
    H1Function.affineOnIsSobolevRegularDomain_apply _ _ x
  have hℓg : ℓ.grad =ᵐ[volume.restrict D] fun _ ↦ e :=
    .of_forall fun x ↦ H1Function.affineOnIsSobolevRegularDomain_grad _ _ x
  have hzero : (0 : H1Function D).toFun = 0 := rfl
  have hψ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) D (0 : H1Function D)
      ((0 : Vec d → Vec d) - 0) := by
    intro φ
    simp [vecDot, show matVecMul (σ • (1 : Mat d)) 0 = 0 from Matrix.mulVec_zero _]
  have hfrac : fracSeminorm (1 / 8) D (0 : Vec d → Vec d) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  obtain ⟨H, -, hH, hsplit⟩ := HC z m a ha ν hν hsym σ hσ ℓ ⟨e, hℓg⟩ 0 0
    MemLp.zero (hfrac ▸ ENNReal.zero_ne_top) MemLp.zero u 0 hu hψ
  have htr : ∃ w : H10Function D, w.toH1Function.toFun =ᵐ[volume.restrict D]
      fun x ↦ u.toFun x - ℓ.toFun x - (0 : H1Function D).toFun x := by
    obtain ⟨w, hw⟩ := hbc
    exact ⟨w, hw.mono fun x hx ↦ by simpa only [hℓ, hzero, Pi.zero_apply, sub_zero] using hx⟩
  rw [hH htr] at hsplit
  have hnorm : normalizedL2On D (fun _ ↦ vecNorm (0 : Vec d)) = 0 := by
    simp [normalizedL2On, vecNorm, volumeAverage]
  have hfrac' : fracSeminorm (1 / 8) (cube z m) (0 : Vec d → Vec d) = 0 := hfrac
  have hnorm' : normalizedL2On (cube z m) (fun _ ↦ vecNorm (0 : Vec d)) = 0 := hnorm
  simp only [hℓ, hzero, Pi.zero_apply, sub_zero, hfrac', ENNReal.toReal_zero, mul_zero,
    add_zero, hnorm'] at hsplit
  have henergy : (Real.sqrt σ)⁻¹ *
      (Real.sqrt ν * Real.sqrt (volumeAverage D fun x ↦ vecNormSq (u.grad x))) ≤ 1 + 2 * E := by
    have Henergy : ∀ v : H1Function (rotCube (1 : Mat d) z m),
        IsDivFormWeakSolutionOn a (rotCube 1 z m) v 0 →
        (∃ w : H10Function (rotCube 1 z m), w.toH1Function.toFun =ᵐ[volume.restrict (rotCube 1 z m)]
          fun x ↦ v.toFun x - vecDot e x) →
        Real.sqrt ν * Real.sqrt (volumeAverage (rotCube 1 z m) fun x ↦ vecNormSq (v.grad x)) ≤
          (1 + 2 * E) * Real.sqrt σ := by
      have ha' : IsUniformlyElliptic (rotCube 1 z m) a := by rwa [compare_rotCube_one]
      have hsym' : ∀ᵐ x ∂volume.restrict (rotCube 1 z m), symmPart (a x) = ν • (1 : Mat d) := by
        rwa [compare_rotCube_one]
      intro v hv hbcv
      have h := compare_energy_affine_le (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
        ha' hσ e v hv hbcv (t := 1 / 16) (by norm_num)
      rwa [compare_sqrt_energy hν.le hsym', he, mul_one] at h
    rw [compare_rotCube_one] at Henergy
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ), mul_comm (Real.sqrt σ)]
    exact Henergy u hu hbc
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hmain := mul_le_mul_of_nonneg_left henergy (mul_nonneg hC.le hE)
  exact hsplit.trans (by simpa only [E, mul_assoc] using hmain)

end AnomalousScaling.TwoLevel
