module

public import SpontaneousStochasticity.Omit.CoarseTileMoment
public import SpontaneousStochasticity.Omit.SignedOrientation
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Fixed.Membership

/-! # The uniform coarse oscillation on neutral moving tiles -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory
open Algsuperdiff.Section4.Support Interfaces.Energy Interfaces.Blocksetup Grad Diffstat Blocks
open scoped ENNReal

/-- The neutral potential has a uniform normalized order-12 oscillation
on the padded moving tiles. The upper endpoint for its inverse
ellipticity uses the omitted lower shell band. -/
theorem exists_omission_neutral_coarse_tile (d : ℕ) [NeZero d] (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar)
    (Creg K1 cH : ℝ) (hreg : Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg)
    (hconstants : Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1) :
    ∃ γ₀ C : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧
      ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ ℓ : ℤ),
        m ≤ ℓ → ℓ ≤ m + h₀ + 1 →
        IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
        let h := blockWidth c1 γ
        let k := retainedShellSum (d := d) (m + h) (Finset.Ioc m (m + h₀)) ∅
        ∀ {ρ : ℝ} (hk : IsStationarySkewField P (fun ω x => k ω x) ρ),
        ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 → ∀ adjoint : Bool,
        let F := stationaryCorrection hP (omission_signed_stationary_skew hk adjoint) ν e
        let U := openCube z ((3 : ℝ) ^ ℓ)
        ∃ V : ShellSequence d → ℝ, MemLp V 12 P.toMeasure ∧
          eLpNorm V 12 P.toMeasure ≤ ENNReal.ofReal C ∧
          ∀ᵐ ω ∂P.toMeasure, ∀ u : H1Function U, isBlockPotentialOn e F ω u →
            (3 : ℝ) ^ (-ℓ) * normalizedL2On U (fun x => u.toFun x - volumeAverage U u.toFun) ≤ V ω := by
  obtain ⟨Ce, hCe, HE⟩ := exists_omission_coarse_tile_moment d
  obtain ⟨gD, hgD, hgD32, _, _, HD⟩ :=
    Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH hconstants Creg hreg
  obtain ⟨gL, hgL, _, _, _, HL⟩ :=
    Blocksetup.blockHolderEllipticityStmt_cond Fixed.fixedCutoffIStmt_holds d cstar hd hcstar Creg hreg K1 cH hconstants
  obtain ⟨CL, hCL, HL⟩ := HL 24 (by norm_num)
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := lt_of_lt_of_le hconstants.2.2.1 (le_max_left _ _)
  refine ⟨min gD gL, Ce * (1 + CL) * K, lt_min hgD hgL, (min_le_left _ _).trans hgD32, by positivity, ?_⟩
  intro γ hsmall hγ P hP ν m c1 h₀ ℓ hℓ hm₁ hblock h k ρ hk e z he adjoint F U
  have hL := HL γ (hsmall.trans (min_le_right _ _)) hγ P hP ν m c1 h₀ hblock z ℓ hℓ
    (m + h) (Finset.Ioc m (m + h₀)) ∅ (Or.inr (Or.inr ⟨rfl, hm₁, rfl, rfl⟩)) adjoint
  rw [ENNReal.ofReal_ofNat] at hL
  let σ := effectiveDiffusivity P hP m ν
  let κ := fun ω x => k ω x
  have hmem : κ ∈ blockSkewChoices d m h h₀ := by simp [κ, k, Interfaces.Common.blockSkewChoices]
  have hF := stationaryCorrection_spec hP (omission_signed_stationary_skew hk adjoint) ν e
  have hcoeff : (fun ω => Interfaces.Compare.comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) =
      fun ω => ν.1 • (1 : Mat d) + (if adjoint then -1 else 1 : ℝ) • κ ω 0 :=
    funext fun ω => omission_orientation_eq adjoint ν _ (hk.2.2.1 ω 0)
  rw [← hcoeff] at hF
  have hhq := hblock.2.2.2.2.2
  have hh₀ := hblock.2.2.2.2.1
  have hℓh : ℓ ≤ m + h := by omega
  have H := HD γ (hsmall.trans (min_le_left _ _)) hγ P hP ν m c1 h₀ hblock κ hmem adjoint e he
    z (ℓ : ℝ) (by exact_mod_cast hℓ) (by exact_mod_cast hℓh) F hF
  rw [Real.rpow_intCast] at H
  let D := fun ω => blockNormalizedEnergy ν σ U (blockGradientRealization e F ω)
  have hD : MemLp D 24 P.toMeasure := H.1.mono_exponent (by norm_num)
  have hDn : eLpNorm D 24 P.toMeasure ≤ ENNReal.ofReal K :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (24 : ℝ≥0∞) ≤ 64)).trans H.2
  have hsol := (ae_omission_signed_potential hP hk ν e adjoint F hF).mono fun ω hω => (hω z ℓ).2
  exact HE hP ν σ z ℓ k (retainedShellSum_skew _ _ _) adjoint e F hCL.le hL.1 hL.2 hD hDn hsol

end SpontaneousStochasticity.Omit
