module

public import SpontaneousStochasticity.Reinsert.BlockFluxDifference
public import SpontaneousStochasticity.Reinsert.LocalizedFluxExpectation
import SpontaneousStochasticity.Reinsert.BlockFluxIntegrability
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceExistence
import Algsuperdiff.Section5.Support.SkewTransfer

/-! # The reinsertion diffusivity identity with the localized load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch03 MeasureTheory Grad Blocks Interfaces
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section5.Support
open scoped ENNReal

private theorem reinsertion_flux_lower_regular {d : ℕ} (j : ShellSequence d) (m n : ℤ)
    (i l : Fin d) : ContDiff ℝ 1 (fun x => finiteShellIncrement j m n x i l) := by
  simp only [finiteShellIncrement_apply_entry]
  exact ContDiff.sum fun k _ => contDiff_one_shellField_entry (j k) i l

/-- The localized identity of sections/05-contraction.tex:354–360 for the
actual neutral and restored block fields. The local potentials realize
the correction and the neutral adjoint gradient on the testing cube.
The factor two corresponds to the normalized mass of the test. -/
theorem reinsertion_block_flux_identity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, γ ≤ γ₀ → Blocksetup.IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      ∀ hb : Energy.IsActiveEnergyBlock γ cstar ν (Blocksetup.contractionBlockK K1 Creg cH)⁻¹ m c1 h₀,
      let h := blockWidth c1 γ
      let κ := fun (ω : ShellSequence d) x => retainedShellSum (m + h) ∅ ∅ ω x
      let k := fun (ω : ShellSequence d) x =>
        retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
      let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
        (by have := hb.2.2.2.2.1; omega) (by have := hb.2.2.2.2.2; have := hb.2.2.2.2.1; omega) false
      ∀ (e : Vec d), vecNormSq e = 1 →
      ∀ (F F₀ Ft : ShellGradientL2 P),
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F₀ →
        IsShellStationaryGradient P (fun ω => (ν.1 • (1 : Mat d) + k ω 0).transpose) e Ft →
      let Q := openCube (0 : Vec d) ((3 : ℝ) ^ m)
      let H := fun (ω : ShellSequence d) => (F ω - F₀ ω).toVec
      let V := fun (ω : ShellSequence d) => (HilbertVec.ofVec e + Ft ω).toVec
      let K : ShellSequence d → CoeffField d := fun ω x => finiteShellIncrement ω m (m + h₀) x
      ∀ (u v : ShellSequence d → H1Function Q),
        (∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict Q,
          (u ω).grad x = shellRealization H ω x ∧ (v ω).grad x = shellRealization V ω x) →
      ∀ (χ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        tsupport χ ⊆ Q → volumeAverage Q χ = 1 / 2 →
        (effectiveDiffusivity P hP (m + h) ν : ℝ) -
          shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) =
          2 * ∫ ω, volumeAverage Q (fun x => vecDot
            (((u ω) x - volumeAverage Q (u ω).toFun) •
              (χ x • Blocksetup.blockColumnDivergence (K ω) x +
                matVecMul (K ω x).transpose (fun i => (fderiv ℝ χ x) (basisVec i))))
            ((v ω).grad x)) ∂P.toMeasure := by
  let : NeZero d := ⟨by omega⟩
  intro K1 cH henergy Creg hreg
  obtain ⟨γ₁, hγ₁, hγ₁', hdiff⟩ := reinsertion_block_flux_difference d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, _, _, _, hE⟩ :=
    SpontaneousStochasticity.Blocksetup.contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hγreg P hP ν m c1 h₀ hb h κ k hκ e he F F₀ Ft hF hF₀ hFt Q H V K u v hgrad χ hχ hχc hχQ hχmass
  have hc1 := hb.2.1
  have hc1K := hb.2.2.1
  have hh := hb.2.2.2.1
  have hh₀ := hb.2.2.2.2.1
  have hh₀₄ := hb.2.2.2.2.2
  have hc1' : c1 ≤ 1 := by
    have hcH := henergy.2.1
    have hc : 1 ≤ cH⁻¹ := (one_le_inv₀ henergy.1).2 hcH
    have hK : 1 ≤ Blocksetup.contractionBlockK K1 Creg cH :=
      hc.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact hc1K.trans (inv_le_one_of_one_le₀ hK)
  have htEq : (fun ω => (ν.1 • (1 : Mat d) + k ω 0).transpose) =
      fun ω => ν.1 • (1 : Mat d) + -k ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      show (k ω 0).transpose = -k ω 0 from hκ.2.2.1 ω 0]
  have hunit : ‖HilbertVec.ofVec e‖ = 1 := by
    have hsq : ‖HilbertVec.ofVec e‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
      exact he
    nlinarith only [hsq, norm_nonneg (HilbertVec.ofVec e)]
  have hscale : (m : ℝ) ≤ ((m + h : ℤ) : ℝ) := by exact_mod_cast (show m ≤ m + h by omega)
  have hposmem : κ ∈ Energy.blockSkewChoices d m h h₀ := by
    exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hneumem : k ∈ Energy.blockSkewChoices d m h h₀ := by exact Set.mem_insert _ _
  have hE₀ := hE γ (hγ.trans (min_le_right _ _)) hγreg P hP ν m c1 h₀ hb
  have hforward := (hE₀ κ hposmem false e hunit 0 m le_rfl hscale F hF).1
  have hadjoint := (hE₀ k hneumem true e hunit 0 m le_rfl hscale Ft hFt).1
  have hQscale : (3 : ℝ) ^ (m : ℝ) = (3 : ℝ) ^ m := Real.rpow_intCast 3 m
  rw [hQscale] at hforward hadjoint
  let σ := effectiveDiffusivity P hP m ν
  have hJ := reinsertion_flux_memLp_of_block_energy hP
    (retainedShellSum_cutoff_isStationarySkewField hP (m + h)) ν.1 σ ν.2 σ.2
    (by positivity) e F (hforward.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 64))
  have hJt := reinsertion_flux_memLp_of_block_energy hP (stationarySkewField_neg hκ) ν.1 σ ν.2 σ.2
    (by positivity) e Ft (hadjoint.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 64))
  have ⟨hi, hJdiff⟩ := hdiff γ hγreg.1 (hγ.trans (min_le_left _ _)) P hP ν m c1 hc1 hc1'
    hh h₀ hh₀ hh₀₄ e he F F₀ Ft hF hF₀ (htEq ▸ hFt) hJ hJt
  have hQ : IsOpenBoundedConvexDomain Q := by
    have hx := Algsuperdiff.Section3.Provider.Diffusivity.Corrector.isOpenBoundedConvexDomain_openCubeAtScale
      (0 : Vec d) m
    rw [openCubeAtScale_eq_pi_Ioo, show Real.rpow 3 (m : ℝ) = (3 : ℝ) ^ m from
      Real.rpow_intCast 3 m] at hx
    exact hx
  let hlo := finiteShellIncrement_isStationarySkewField hP m (m + h₀) (m + h₀) (by omega) le_rfl
  have hstat (x : Vec d) (ω : ShellSequence d) :
      K (Algsuperdiff.Frozen.Assumptions.ShellField.translateSequence x ω) 0 = K ω x := by
    simpa only [zero_add] using hlo.2.2.2.1 x ω (0 : Vec d)
  have hregK : ∀ᵐ ω ∂P.toMeasure,
      (∀ i j, ContDiff ℝ 1 (fun x => K ω x i j)) ∧ (∀ x, (K ω x).transpose = -K ω x) :=
    Filter.Eventually.of_forall fun ω =>
      ⟨reinsertion_flux_lower_regular ω m (m + h₀), hlo.2.2.1 ω⟩
  exact hJdiff.trans (reinsertion_expectation_localized_skew_flux hP hQ u v H V K hstat hregK
    hgrad χ hχ hχc hχQ hχmass hi)

end SpontaneousStochasticity.Reinsert
