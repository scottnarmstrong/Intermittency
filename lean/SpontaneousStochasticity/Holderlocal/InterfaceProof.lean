module

public import SpontaneousStochasticity.Interfaces.Holderlocal
import SpontaneousStochasticity.Holderlocal.AdmissibleDepthMoment
import SpontaneousStochasticity.Holderlocal.InterfaceBridge
import SpontaneousStochasticity.Holderlocal.EnergyBound
import all SpontaneousStochasticity.Holderlocal.PrefactorMoment
import SpontaneousStochasticity.Composite.CutoffOwnScale
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The local Hölder interface at each admissible regularity constant -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization MeasureTheory CoarseObservables
open Algsuperdiff.Section4.Support
open Interfaces.Holderlocal
open scoped ENNReal

private theorem holderlocal_seminorm_le_closure {d : ℕ} (U : Set (Vec d)) (α : ℝ)
    (F : Vec d → HilbertVec d) :
    Pairing.pairingHolderSeminormOn U α F ≤ Pairing.pairingHolderSeminormOn (closure U) α F := by
  unfold Pairing.pairingHolderSeminormOn
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  exact le_iSup_of_le x (le_iSup_of_le (subset_closure hx)
    (le_iSup_of_le y (le_iSup_of_le (subset_closure hy) le_rfl)))

/-- The Hölder estimate and prefactor bounds hold when the regularity constant
is fixed in advance and satisfies the common cutoff regularity property. -/
theorem localHolderBoundStmt_holds : Interfaces.Holderlocal.localHolderBoundStmt := by
  intro d inst cstar hcstar Creg hreg
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, h, _⟩ := hreg
    exact h
  have hCreg₀ := zero_le_one.trans hCreg
  obtain ⟨g₂, D, hg₂, hg₂', hβ₂, hD, hmN⟩ :=
    holderlocal_depth_factor_moment_of_admissible d cstar Creg hreg
  obtain ⟨B, g₁, hB, hg₁, _, hmL⟩ :=
    holderlocal_index_moment_cond d cstar hcstar (Composite.cutoff_fields_own_scale d cstar hcstar)
  obtain ⟨C₀, hC₀, hE⟩ := holderlocal_energy_bound d
  let γ₀ := min g₁ g₂
  let Cpref := C₀ * Creg
  have hCpref : 0 < Cpref := mul_pos hC₀ (zero_lt_one.trans_le hCreg)
  have hc : Creg * Real.sqrt γ₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_le_right _ _)) hCreg₀).trans hβ₂
  let M := (2 * Cpref) ^ (16 : ℕ) * (D + 2 ^ (32 : ℕ) * (1 + B ^ (32 : ℕ)))
  obtain ⟨A, hA, htest⟩ := holderlocal_prefactors_event_bound (d := d)
  let C := max M (A * Cpref)
  have hAC : A * Cpref ≤ C := le_max_right _ _
  refine ⟨γ₀, Cpref, C, lt_min hg₁ hg₂, (min_le_right _ _).trans hg₂', hc, hCpref,
    (mul_pos hA hCpref).trans_le hAC, ?_⟩
  intro γ hg hγ P hP ν m z s β U V Z L R Rt
  have hβ : β ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) hCreg₀).trans hc
  have hβpos : 0 < β := mul_pos (zero_lt_one.trans_le hCreg) (Real.sqrt_pos.mpr hg)
  have hZ (ω) : Z ω = holderTileDepthFactor hP ν Creg m z ω :=
    localHolderDepthFactor_eq_holderTileDepthFactor hP ν hβpos m z ω
  have hL (ω) : L ω = holderlocalInverseEllipticity hP ν m z ω :=
    localHolderEllipticity_eq_holderlocal_lambdaSq hP ν m z ω (1 / 4) (.finite 2)
  have eqR : R = holderlocalEnergyPrefactor hP ν Cpref Creg m z := by
    funext ω
    change ENNReal.ofReal (Cpref * Real.sqrt (L ω)) * Z ω = _
    rw [hZ, hL]
    rfl
  have eqRt : Rt = holderlocalForcingPrefactor hP ν Cpref Creg m z := by
    funext ω
    change ENNReal.ofReal (Cpref * (1 + L ω)) * Z ω = _
    rw [hZ, hL]
    rfl
  obtain ⟨hfin, hN⟩ := hmN hP (hγ.trans (min_le_right _ _)) m z ν
  have hLm := hmL γ hg (hγ.trans (min_le_left _ _)) P hP m ν z
  obtain ⟨hR, hRt, hmom⟩ := prefactor_bound_both hP m z ν hCpref.le hCreg₀
    (hβ.trans_lt (by norm_num)) hD.le hB.le hN hLm
  rw [eqR, eqRt]
  refine ⟨hR, hRt, hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_, ?_⟩
  · intro T hT ω ht hd
    rw [localHolderEllipticity_eq_holderlocal_lambdaSq] at ht
    rw [hZ] at hd
    have hh := htest hP ν Cpref Creg m z T hT ω ht hd
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [max_eq_left hCpref.le]
    exact mul_le_mul_of_nonneg_right hAC (by linarith only [hT])
  have hΩ := (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2
    (Model.omegaReg_measure_eq_one P hP)
  filter_upwards [hΩ, hfin] with ω hω hdepth
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  intro sign F f hF hseminorm hweak
  have hseminormU := (holderlocal_seminorm_le_closure U (1 - β)
    (HilbertVec.ofVec ∘ F)).trans_lt hseminorm
  have hweak' : IsDivFormWeakSolutionOn (holderlocalSignedCoeff m (m + 2) z ν sign ω) U f F := by
    rw [holderlocalSignedCoeff_eq_interface]
    exact hweak
  obtain ⟨v, hv, hbound⟩ := hE hP hg ν m z Creg hCreg hβ ⟨ω, hω⟩ hdepth
    sign f F hF hseminormU hweak'
  refine ⟨v, hv, ?_⟩
  have hs : (effectiveDiffusivity P hP m ν : ℝ) ^ (-1 / 2 : ℝ) =
      (Real.sqrt (effectiveDiffusivity P hP m ν))⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg
      (effectiveDiffusivity P hP m ν).2.le, Real.sqrt_eq_rpow]
  simpa only [hs, Homogenization.euclideanNorm, ← mul_assoc] using hbound

end SpontaneousStochasticity.Holderlocal
