module

public import SpontaneousStochasticity.Omit.NeutralCoarseTile
public import SpontaneousStochasticity.Omit.BaseCoarseTile
import SpontaneousStochasticity.Omit.MovingValueMoment
import SpontaneousStochasticity.Omit.AffineTileOscillation
import SpontaneousStochasticity.Omit.SlopeErrorMoment
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The uniform moving-average approximation for the stationary potentials -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Blocks
open Interfaces.Blocksetup Interfaces.Energy Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem omission_moving_tile_radius {d : ℕ} (a : ℤ) (R : TriadicCube d) :
    openCube (cubeCenter R) (3 * (3 : ℝ) ^ a) = openCube (cubeCenter R) ((3 : ℝ) ^ (a + 1)) := by
  rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]

/-- On one common event the signed neutral potential and all the base
basis potentials give an expansion whose moving approximation has
order-eight normalized value error (C3^{a-b}). -/
theorem exists_omission_moving_tile_assembly (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH A : ℝ) (hA : 0 ≤ A) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ a b : ℤ),
        a < b → m ≤ a + 1 → a ≤ m + h₀ →
        IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
        let h := blockWidth c1 γ
        let k := retainedShellSum (d := d) (m + h) (Finset.Ioc m (m + h₀)) ∅
        ∀ {ρ : ℝ} (hk : IsStationarySkewField P (fun ω x => k ω x) ρ),
        ∀ (e : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
        let F := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
        let Fᵢ := fun i : Fin d => stationaryCorrection hP
          (omission_signed_stationary_skew (retainedShellSum_cutoff_isStationarySkewField hP m) adjoint) ν (basisVec i)
        let U := openCube (0 : Vec d) ((3 : ℝ) ^ (b + 1))
        let W := openCube (0 : Vec d) ((3 : ℝ) ^ b)
        ∀ p : ShellSequence d → Vec d,
          (∀ i, MemLp (fun ω => p ω i) 24 P.toMeasure ∧
            eLpNorm (fun ω => p ω i) 24 P.toMeasure ≤ ENNReal.ofReal A) →
          ∃ M : ShellSequence d → ℝ, MemLp M 8 P.toMeasure ∧
            eLpNorm M 8 P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (a - b)) ∧
            ∀ᵐ ω ∂P.toMeasure, ∀ (u : H1Function U) (ui : Fin d → H1Function U),
              isBlockPotentialOn e F ω u → (∀ i, isBlockPotentialOn (basisVec i) (Fᵢ i) ω (ui i)) →
              let ξ := u - ∑ i, p ω i • ui i
              ∀ v : H1Function W, (∀ x ∈ W, v.toFun x = volumeAverage (openCube x ((3 : ℝ) ^ a)) ξ.toFun) →
              (3 : ℝ) ^ (-b) * normalizedL2On W (fun x => ξ.toFun x - v.toFun x) ≤ M ω := by
  classical
  obtain ⟨gU, CU, hgU, hgU32, hCU, HU⟩ :=
    exists_omission_neutral_coarse_tile d cstar hd hcstar Creg K1 cH hreg hconstants
  obtain ⟨gB, CB, hgB, _, hCB, HB⟩ := exists_omission_base_coarse_tile d cstar hcstar
  let c := CU + (d : ℝ) * (A * CB)
  let C := Real.sqrt (4 * (3 : ℝ) ^ d) * (3 * c)
  have hc : 0 < c := add_pos_of_pos_of_nonneg hCU (by positivity)
  refine ⟨min gU gB, C, lt_min hgU hgB, (min_le_left _ _).trans hgU32, by dsimp [C]; positivity, ?_⟩
  intro γ hsmall hγ P hP ν m c1 h₀ a b hab ham ha₀ hblock h k ρ hk e he adjoint F Fᵢ U W p hp
  let T := descendantsAtDepth (originCube d b) (b - a).toNat
  have H (R : TriadicCube d) : ∃ V : ShellSequence d → ℝ,
      MemLp V 8 P.toMeasure ∧ eLpNorm V 8 P.toMeasure ≤ ENNReal.ofReal (3 * c) ∧
      ∀ᵐ ω ∂P.toMeasure, ∀ (u : H1Function (openCube (cubeCenter R) ((3 : ℝ) ^ (a + 1))))
        (ui : Fin d → H1Function (openCube (cubeCenter R) ((3 : ℝ) ^ (a + 1)))),
        isBlockPotentialOn e F ω u → (∀ i, isBlockPotentialOn (basisVec i) (Fᵢ i) ω (ui i)) →
        let ξ := u - ∑ i, p ω i • ui i
        let Z := openCube (cubeCenter R) ((3 : ℝ) ^ (a + 1))
        (3 : ℝ) ^ (-a) * normalizedL2On Z (fun x => ξ.toFun x - volumeAverage Z ξ.toFun) ≤ V ω := by
    obtain ⟨V, hV, hVn, hVp⟩ := HU γ (hsmall.trans (min_le_left _ _)) hγ P hP ν m c1 h₀ (a + 1)
      ham (by omega) hblock hk e (cubeCenter R) he adjoint
    have Hᵢ (i : Fin d) := HB γ hγ.1 (hsmall.trans (min_le_right _ _)) P hP ν m (a + 1) ham
      (basisVec i) (cubeCenter R) (by simp [vecNormSq, basisVec, vecDot_single_left]) adjoint
    choose Vᵢ hVᵢ hVᵢn hVᵢp using Hᵢ
    let : ENNReal.HolderTriple 24 12 8 := by
      have K : (24 : ℝ).HolderTriple 12 8 := by norm_num [Real.holderTriple_iff]
      simpa only [ENNReal.ofReal_ofNat] using K.ennrealOfReal
    let X := fun ω => ∑ i, |p ω i| * |Vᵢ i ω|
    obtain ⟨hX, hXn⟩ := omission_slope_error_moment (by norm_num : (1 : ℝ≥0∞) ≤ 8) (fun i ω => p ω i)
      Vᵢ hA hCB.le (fun i => (hp i).1) hVᵢ (fun i => (hp i).2) hVᵢn
    have hV₈ := hV.mono_exponent (by norm_num : (8 : ℝ≥0∞) ≤ 12)
    have hV₈n := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (8 : ℝ≥0∞) ≤ 12)).trans hVn
    let S := (3 : ℝ) • (V + X)
    refine ⟨S, (hV₈.add hX).const_smul 3, ?_, ?_⟩
    · change eLpNorm ((3 : ℝ) • (V + X)) 8 P.toMeasure ≤ _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul' le_rfl ((eLpNorm_add_le (by norm_num)).trans ((add_le_add hV₈n hXn).trans_eq (by
        rw [Fintype.card_fin, ← ENNReal.ofReal_add hCU.le (by positivity)])))
    filter_upwards [hVp, ae_all_iff.2 hVᵢp] with ω hω hωᵢ
    intro u ui hu huᵢ ξ Z
    let : IsFiniteMeasure (volume.restrict Z) := isFiniteMeasure_restrict.mpr
      ((Classical.volume_openCube_side _ (by positivity)).trans_ne ENNReal.ofReal_ne_top)
    have Hξ := omission_affine_tile_oscillation u ui (p ω)
    have Hscaled := mul_le_mul_of_nonneg_left Hξ (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(a + 1)))
    rw [mul_add, Finset.mul_sum] at Hscaled
    have hSum : ∑ i, (3 : ℝ) ^ (-(a + 1)) * (|p ω i| *
        normalizedL2On Z (fun x => (ui i).toFun x - volumeAverage Z (ui i).toFun)) ≤ X ω := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((hωᵢ i (ui i) (huᵢ i)).trans (le_abs_self _)) (abs_nonneg _)
    have hTotal := Hscaled.trans (add_le_add (hω u hu) hSum)
    have he : (3 : ℝ) ^ (-a) = 3 * (3 : ℝ) ^ (-(a + 1)) := by
      calc
        (3 : ℝ) ^ (-a) = (3 : ℝ) ^ (1 + -(a + 1)) := by congr 1; omega
        _ = _ := by rw [zpow_add₀ (by norm_num), zpow_one]
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left hTotal (by norm_num)
  choose V hV hVn hVp using H
  obtain ⟨M, hM, hMn, hMp⟩ := omission_moving_value_moment (μ := P.toMeasure) a b hab V
    (by norm_num : (2 : ℝ) ≤ 8) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hc.le)
    (fun R _ => (hV R).aestronglyMeasurable) (fun R _ => by simpa only [ENNReal.ofReal_ofNat] using hVn R)
  rw [ENNReal.ofReal_ofNat] at hM hMn
  refine ⟨M, hM, hMn.trans_eq (by congr 1; dsimp [C]; ring), ?_⟩
  filter_upwards [ae_all_iff.2 fun R : T => hVp R.1] with ω hω
  intro u ui hu huᵢ ξ v hv
  refine hMp ω ξ v hv ?_
  intro R hR
  have hs : R.scale = a :=
    (scale_eq_sub_of_mem_descendantsAtDepth hR).trans (by
      change b - (↑(b - a).toNat : ℤ) = a
      rw [Int.toNat_of_nonneg (by omega)]
      omega)
  have hkpos : 0 < (b - a).toNat := by omega
  have hsub := omission_moving_tile_padding b hkpos hR
  rw [hs] at hsub
  let Z := openCube (cubeCenter R) ((3 : ℝ) ^ (a + 1))
  have hZo := (Resolvent.killed_openCube_domain (cubeCenter R) ((3 : ℝ) ^ (a + 1))).isOpen
  let u' := u.restrict hZo hsub
  let ui' := fun i => (ui i).restrict hZo hsub
  have hμ := ae_mono (Measure.restrict_mono hsub (le_rfl : (volume : Measure (Vec d)) ≤ volume))
  have hξ : (u' - ∑ i, p ω i • ui' i).toFun = ξ.toFun := by
    simp only [ξ, u', ui', H1Function.sub_toFun, H1Function.sum_toFun, H1Function.smul_toFun]
    rfl
  have H := hω ⟨R, hR⟩ u' ui' (hu.filter_mono hμ) (fun i => (huᵢ i).filter_mono hμ)
  dsimp only at H
  rw [hξ] at H
  simpa only [omission_moving_tile_radius] using H

end SpontaneousStochasticity.Omit
