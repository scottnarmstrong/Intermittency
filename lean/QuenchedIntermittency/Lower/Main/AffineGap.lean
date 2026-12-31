module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid

/-! # The solution with affine datum on a cube of small error

`05-lower.tex:40`: for a cube with error at most `ε`, the solution `F(W, ζ, 0; a)` is within
`C ε |ζ|` of the affine function `ℓ_ζ` in oscillation (AZ Lemma 5.7(a), through
`osa_oscillation_affine`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder

namespace QuenchedIntermittency

/-- A weak solution with affine datum `ζ` on a cube `x + □_l` whose error is at most `ε ≤ 1` has
oscillation of `v - ℓ_ζ` (a function in `L²`) at most `C ε |ζ|`, with `C` depending on `d` only. -/
theorem qilowC_affine_gap (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (x : Vec d) (l : ℤ) {ε : ℝ},
      ε ≤ 1 → pathError M.nu (sigmaBar M) ∅ 1 ω x l l ≤ ε → ∀ ζ : Vec d,
      ∀ v : H1Function (cube x l), IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube x l) v 0 →
      (∃ z : H10Function (cube x l), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube x l)] fun y ↦ v.toFun y - vecDot ζ y) →
      MemLp (fun y ↦ v.toFun y - vecDot ζ y) 2 (volume.restrict (cube x l)) ∧
        cubeOscillation (cube x l) l (fun y ↦ v.toFun y - vecDot ζ y) ≤ C * ε * vecNorm ζ := by
  obtain ⟨C, hC, H⟩ := osa_oscillation_affine d hd
  refine ⟨3 * C, by positivity, fun M ω x l ε hε1 hε ζ v hv hbc ↦ ?_⟩
  set a : CoeffField d := (coeffField M.nu l ω).toFun with ha
  set σ := sigmaBar M l with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hell := coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain x l).2.1
  have hsymm : ∀ᵐ y ∂volume.restrict (cube x l), symmPart (a y) = M.nu • (1 : Mat d) :=
    Filter.Eventually.of_forall (osa_symmPart_coeffField M.nu l ω)
  obtain ⟨hmem, hosc⟩ := H x l a hell M.nu M.nu_pos hsymm σ hσ ζ v hv hbc
  -- the error
  have hE0 : homogErrorS (1 / 32) 1 x l a σ ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    have h0 : volumeAverageMat (rotCube (1 : Mat d) x l) (fun _ ↦ (0 : Mat d)) = 0 := by
      ext i j
      simp [volumeAverageMat, volumeAverage]
    simp only [pathError, pathCentre_empty, ha, sub_self, h0, sub_zero]
    rfl
  have hEnn : 0 ≤ homogErrorS (1 / 32) 1 x l a σ := homogErrorS_nonneg (by norm_num) ..
  have hfo : foError (1 / 16) σ x l a ≤ ε := by
    refine (ciInf_le ⟨0, ?_⟩ (⟨0, by simp [matTranspose]⟩ : {H : Mat d // matTranspose H = -H})).trans ?_
    · rintro _ ⟨H, rfl⟩
      exact homogErrorS_nonneg (by norm_num) ..
    · refine le_trans ?_ hE0
      simp only [sub_zero]
      exact homogErrorS_antitone (by norm_num) (by norm_num) 1 x l a σ
  have : Nonempty {H : Mat d // matTranspose H = -H} := ⟨⟨0, by simp [matTranspose]⟩⟩
  have hfo0 : 0 ≤ foError (1 / 16) σ x l a :=
    le_ciInf fun H ↦ homogErrorS_nonneg (by norm_num) ..
  -- the energy
  have hen : foEnergy σ M.nu (cube x l) v.grad ≤ 3 * vecNorm ζ := by
    have hrot : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have key := compare_energy_affine_le (d := d) (R := 1) hrot (x := x) (l := l) (a := a)
    rw [compare_rotCube_one] at key
    have h1 := key hell hσ ζ v hv hbc (t := 1 / 32) (by norm_num)
    rw [compare_sqrt_energy M.nu_pos.le hsymm] at h1
    have hnorm : normalizedL2On (cube x l) (fun y ↦ vecNorm (v.grad y)) =
        Real.sqrt (volumeAverage (cube x l) fun y ↦ vecNormSq (v.grad y)) := by
      unfold normalizedL2On
      simp only [vecNorm_sq_eq_vecNormSq]
    unfold foEnergy
    rw [hnorm]
    have hs := Real.sqrt_pos.2 hσ
    calc (Real.sqrt σ)⁻¹ * (Real.sqrt M.nu * Real.sqrt (volumeAverage (cube x l) fun y ↦ vecNormSq (v.grad y)))
        ≤ (Real.sqrt σ)⁻¹ * ((1 + 2 * homogErrorS (1 / 32) 1 x l a σ) * (Real.sqrt σ * vecNorm ζ)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hs.le)
      _ = (1 + 2 * homogErrorS (1 / 32) 1 x l a σ) * vecNorm ζ := by field_simp
      _ ≤ 3 * vecNorm ζ := mul_le_mul_of_nonneg_right (by linarith only [hE0, hε1]) (vecNorm_nonneg _)
  refine ⟨hmem, hosc.trans ?_⟩
  calc C * (foError (1 / 16) σ x l a * foEnergy σ M.nu (cube x l) v.grad)
      ≤ C * (ε * (3 * vecNorm ζ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfo hen (foEnergy_nonneg _ _ _ _) (hfo0.trans hfo)) hC.le
    _ = 3 * C * ε * vecNorm ζ := by ring

end QuenchedIntermittency
