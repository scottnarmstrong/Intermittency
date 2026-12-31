module

public import SpontaneousStochasticity.Omit.HarmonicInterior
public import SpontaneousStochasticity.Omit.ForcedFamily
import SpontaneousStochasticity.Omit.SpatialTriangle
import SpontaneousStochasticity.Omit.MeanFree
import SpontaneousStochasticity.Dirmean.PatchAverage
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Casts

/-! # The combined interior energy of the two-scale remainder -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book Homogenization.Book.Ch03 MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Energy Pairing
open scoped ENNReal

private theorem omission_energy_inner_cube {d : ℕ} (j : ℤ) (ν σ : ℝ)
    (w : H1Function (openCube (0 : Vec d) ((3 : ℝ) ^ j))) :
    blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1))) w.grad ≤
      Real.sqrt ((3 : ℝ) ^ d) * blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ j)) w.grad := by
  let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
  let V := openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1))
  have hv : 0 < (volume V).toReal := by
    change 0 < (volume (openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1)))).toReal
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hu : 0 < (volume U).toReal := by
    change 0 < (volume (openCube (0 : Vec d) ((3 : ℝ) ^ j))).toReal
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hm : MemLp (fun x => HilbertVec.ofVec (w.grad x)) 2 (volume.restrict U) := by
    rw [memLp_piLp_iff]
    exact w.gradMemL2
  have hI := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have h := normalizedL2On_le_of_subset (Dirmean.dirichlet_openCube_mono (0 : Vec d) (show j - 1 ≤ j by omega))
    hu hv hI
  have hratio : (volume U).toReal / (volume V).toReal = (3 : ℝ) ^ d := by
    have H := Dirmean.dirichlet_cube_volume_ratio (0 : Vec d) 0 (j - 1) 1
    rw [sub_add_cancel, zpow_one] at H
    exact (div_eq_iff hv.ne').2 H
  rw [hratio] at h
  unfold Interfaces.Common.blockNormalizedEnergy
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (ν / σ))]

/-- Given the large-cube oscillation of the exact expansion error,
the zero-trace and harmonic estimates add to the energy bound on the
window containing all pairing patches. -/
theorem exists_omission_interior_remainder (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (a : CoeffFamily d) (F : Vec d → Vec d)
      (ν σ β B X W : ℝ), 0 < ν → 0 < σ → 0 < β → β ≤ 1 / 4 → 0 ≤ B →
      let Q := originCube d j
      let U := openCube (0 : Vec d) ((3 : ℝ) ^ j)
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1))
      let A := (a.coeffOn Q).toCoeffField
      let L := σ * (Ch02.lambdaSq Q (1 / 4) (.finite 2) a)⁻¹
      let Z := Ch02.LambdaS Q (1 / 4) a / σ + σ / Ch02.lambdaS Q (1 / 4) a
      ∀ (w : H10Function U) (η : H1Function U),
        (∀ᵐ x ∂volume.restrict U, symmPart (A x) = ν • (1 : Mat d)) →
        IsZeroTraceDirichletRhsWeakSolution A U w (-F) →
        IsDivFormWeakSolutionOn A U η 0 → ContinuousOn F (closure U) →
        ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (j : ℝ))) *
          pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ F) ≤ ENNReal.ofReal B →
        (3 : ℝ) ^ (-j) * normalizedL2On U (fun x =>
          (η + w.toH1Function).toFun x - volumeAverage U (η + w.toH1Function).toFun) ≤ X →
        C * (1 + L) * B ≤ W →
        blockNormalizedEnergy ν σ V (η + w.toH1Function).grad ≤ C * Z ^ 2 * (X + W) + C * W ∧
        blockNormalizedEnergy ν σ V η.grad ≤ C * Z ^ 2 * (X + W) ∧
        blockNormalizedEnergy ν σ U w.toH1Function.grad ≤ W ∧
        (3 : ℝ) ^ (-j) * normalizedL2On U w.toH1Function.toFun ≤ W := by
  obtain ⟨Cw, hCw, Hw⟩ := exists_omission_forced_family_bound d
  obtain ⟨Cη, hCη, Hη⟩ := exists_omission_harmonic_interior_bound d
  let c := Real.sqrt ((3 : ℝ) ^ d)
  let C := 1 + Cw + Cη + c
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hCcw : Cw ≤ C := by dsimp [C]; linarith
  have hCcη : Cη ≤ C := by dsimp [C]; linarith
  have hCc : c ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro j a F ν σ β B X W hν hσ hβ hβ₁ hB Q U V A L Z w η hs hw hη hF hload hx hW
  obtain ⟨hwd, hwo⟩ := Hw j a F ν σ β B hν hσ hβ hβ₁ hB w hs hw hF hload
  have hL : 0 ≤ L := mul_nonneg hσ.le
    (inv_nonneg.mpr (Ch02.lambdaSq_finite_nonneg Q a (by norm_num) (by norm_num)))
  have hsqrt : Real.sqrt L ≤ 1 + L := by
    nlinarith only [Real.sq_sqrt hL, sq_nonneg (Real.sqrt L - 1)]
  have hwenergy : blockNormalizedEnergy ν σ U w.toH1Function.grad ≤ W :=
    hwd.trans ((mul_le_mul (mul_le_mul hCcw hsqrt (Real.sqrt_nonneg _) hC.le)
      le_rfl hB (by positivity)).trans hW)
  have hwosc : (3 : ℝ) ^ (-j) * normalizedL2On U w.toH1Function.toFun ≤ W :=
    hwo.trans ((mul_le_mul (mul_le_mul hCcw (le_add_of_nonneg_left zero_le_one) hL hC.le)
      le_rfl hB (by positivity)).trans hW)
  have hconv : U = openCubeSet Q := by
    change openCube (0 : Vec d) ((3 : ℝ) ^ j) = openCubeSet (originCube d j)
    rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube, translateSet_zero]
  let η' := castH1Domain hconv η
  let hsol : ForcedCubeSolution Q a 0 := ⟨η', by
    intro v
    let v' : H10Function U := castH10Domain hconv.symm v
    have H := hη v'
    have hvg : v'.toH1Function.grad = v.toH1Function.grad := castH10Domain_toH1Function_grad _ _
    rw [hvg] at H
    change (∫ x in U, vecDot (matVecMul (A x) (η.grad x)) (v.toH1Function.grad x)) =
      -(∫ x in U, vecDot ((0 : Vec d → Vec d) x) (v.toH1Function.grad x)) at H
    change (∫ x in openCubeSet Q, vecDot (matVecMul (A x) (η'.grad x)) (v.toH1Function.grad x)) =
      ∫ x in openCubeSet Q, vecDot ((0 : Vec d → Vec d) x) (v.toH1Function.grad x)
    rw [castH1Domain_grad, ← hconv]
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at H ⊢
    exact H⟩
  have hsub : V ⊆ U := Dirmean.dirichlet_openCube_mono 0 (by omega)
  have hdi := Hη j a ν σ hν hσ hsol (hs.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  change blockNormalizedEnergy ν σ V η'.grad ≤ Cη * Z ^ 2 *
    ((3 : ℝ) ^ (-j) * normalizedL2On (openCubeSet Q)
      (fun x => η'.toFun x - volumeAverage (openCubeSet Q) η'.toFun)) at hdi
  rw [castH1Domain_grad, castH1Domain_toFun, ← hconv] at hdi
  have hvol : volume U = ENNReal.ofReal (((3 : ℝ) ^ j) ^ d) :=
    Classical.volume_openCube_side _ (by positivity)
  have hcenter := omission_centered_oscillation_le
    (by rw [hvol]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (hvol.trans_ne ENNReal.ofReal_ne_top) η.memL2 (η + w.toH1Function).memL2
  have he (x : Vec d) : η.toFun x - (η + w.toH1Function).toFun x = -w.toH1Function.toFun x := by
    change η.toFun x - (η.toFun x + w.toH1Function.toFun x) = _
    ring
  simp_rw [he] at hcenter
  have hneg : normalizedL2On U (fun x => -w.toH1Function.toFun x) =
      normalizedL2On U w.toH1Function.toFun := by simp only [normalizedL2On, neg_sq]
  rw [hneg, add_comm] at hcenter
  have hosc : (3 : ℝ) ^ (-j) * normalizedL2On U (fun x => η.toFun x - volumeAverage U η.toFun) ≤ X + W := by
    refine (mul_le_mul_of_nonneg_left hcenter (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add hx hwosc
  have hwi := (omission_energy_inner_cube j ν σ w.toH1Function).trans
    (mul_le_mul_of_nonneg_left hwenergy hc)
  let v := η.restrict (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (j - 1))).isOpen hsub
  let w' := w.toH1Function.restrict (Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ (j - 1))).isOpen hsub
  have hηenergy := hdi.trans (mul_le_mul_of_nonneg_left hosc (by positivity))
  have hXW : 0 ≤ X + W :=
    (mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-j)) (normalizedL2On_nonneg _ _)).trans hosc
  have hW₀ : 0 ≤ W := (by positivity : 0 ≤ C * (1 + L) * B).trans hW
  have hηenergy' := hηenergy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCcη (sq_nonneg _)) hXW)
  exact ⟨(omission_energy_add_le ν σ v w').trans
    (add_le_add hηenergy' (hwi.trans (mul_le_mul_of_nonneg_right hCc hW₀))), hηenergy', hwenergy, hwosc⟩

end SpontaneousStochasticity.Omit
