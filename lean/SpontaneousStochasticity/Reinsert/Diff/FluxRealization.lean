module

public import SpontaneousStochasticity.Reinsert.Close.CutoffLoadFactor
public import SpontaneousStochasticity.Composite.BlockClass
public import SpontaneousStochasticity.Grad.EffectiveConductivity
import SpontaneousStochasticity.Reinsert.Diff.SamplePotential
import SpontaneousStochasticity.Reinsert.BlockFluxIdentity
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The common realizations for the flux identity and load moment -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Interfaces Interfaces.Blocksetup
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support Algsuperdiff.Section3.Cutoff
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_flux_gradient_pair {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {U : Set (Vec d)} (e : Vec d) (F F₀ Ft : ShellGradientL2 P)
    (w v : ShellSequence d → H1Function U)
    (hw : ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict U,
      (w ω).grad x = shellRealization (fun j => (F j - F₀ j).toVec) ω x)
    (hv : ∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e Ft ω (v ω)) :
    ∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict U,
      (w ω).grad x = shellRealization (fun j => (F j - F₀ j).toVec) ω x ∧
        (v ω).grad x = shellRealization (fun j => (HilbertVec.ofVec e + Ft j).toVec) ω x := by
  filter_upwards [hw, hv] with ω hwω hvω
  filter_upwards [hwω, hvω] with x hx hvx
  refine ⟨hx, hvx.trans ?_⟩
  change e + (Ft _).toVec = (HilbertVec.ofVec e + Ft _).toVec
  simpa only [HilbertVec.continuousLinearEquivVec_apply, HilbertVec.toVec_ofVec] using
    ((HilbertVec.continuousLinearEquivVec d).map_add (HilbertVec.ofVec e)
      (Ft (ShellField.translateSequence x ω))).symm

private theorem exists_reinsertion_restricted_correction (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg K1 cH : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∃ (w : ShellSequence d → H1Function U) (δ : OmegaReg d γ → H1Function V)
      (G : OmegaReg d γ → Vec d → Vec d),
      (∀ ω : OmegaReg d γ, (w ω.1).toFun = (δ ω).toFun) ∧
      (∀ᵐ ω ∂P.toMeasure, ∀ᵐ x ∂volume.restrict U,
        (w ω).grad x = shellRealization (fun j => (F (some false) j - F none j).toVec) ω x) ∧
      let T (ω : ShellSequence d) : CoeffField d := finiteShellIncrement ω m (m + h₀)
      let L (ω : OmegaReg d γ) :=
        (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm U (T ω.1)) + forcingHolderGauge m σ U (T ω.1)) *
          Pairing.holderPairNorm m β σ V (δ ω).toFun (G ω)
      MemLp L 3 μ ∧ eLpNorm L 3 μ ≤ ENNReal.ofReal (C * γ * (h₀ : ℝ)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨C, gl, hC, hgl, hgl32, HL⟩ :=
    exists_reinsertion_cutoff_load_factor_moment d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨C, gl, hC, hgl, hgl32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h σ β U V μ e he F hF
  have hdom := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ m)
  have hUV : U ⊆ V := Dirmean.dirichlet_openCube_mono 0 (by omega)
  obtain ⟨u, G, hu, hG⟩ := HL γ hr.1 hγ hr P hP ν m c1 h₀ hb e 0 he F hF false
  simp only [Bool.false_eq_true, ite_false, id_eq] at hu hG
  obtain ⟨w, hw, hwgrad⟩ := exists_reinsertion_flux_correction_potential hP e
    (F (some false)) (F none) hdom.isOpen hUV (u (some false)) (u none)
    (hu.mono fun ω hω => ⟨hω.1 (some false), hω.1 none⟩)
  exact ⟨w, fun ω => u (some false) ω - u none ω, G false, hw, hwgrad, hG false⟩

/-- The load moment and the localized flux identity use the same
correction potential. Its restriction from scale (m+1) is centered
in the integral on scale (m). -/
theorem exists_reinsertion_flux_realization (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg K1 cH : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ)
      (hb : Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀),
    let h := blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ m)
    let V := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 1))
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let κ := fun (ω : ShellSequence d) x => retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
    let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by have := hb.2.2.2.2.1; omega) (by have := hb.2.2.2.2.1; have := hb.2.2.2.2.2; omega) false
    ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 → vecNormSq e = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ Ft : ShellGradientL2 P,
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -κ ω 0) e Ft →
    ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ U → volumeAverage U χ = 1 / 2 →
    ∃ (w v : ShellSequence d → H1Function U) (δ : OmegaReg d γ → H1Function V)
      (G : OmegaReg d γ → Vec d → Vec d),
      (∀ ω : OmegaReg d γ, (w ω.1).toFun = (δ ω).toFun) ∧
      (∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e Ft ω (v ω) ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + -κ ω x) U (v ω) 0) ∧
      let T (ω : ShellSequence d) : CoeffField d := finiteShellIncrement ω m (m + h₀)
      let L (ω : OmegaReg d γ) :=
        (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm U (T ω.1)) + forcingHolderGauge m σ U (T ω.1)) *
          Pairing.holderPairNorm m β σ V (δ ω).toFun (G ω)
      (MemLp L 3 μ ∧ eLpNorm L 3 μ ≤ ENNReal.ofReal (C * γ * (h₀ : ℝ))) ∧
      let f (ω : ShellSequence d) := volumeAverage U (fun x => vecDot
        (((w ω) x - volumeAverage U (w ω).toFun) •
          (χ x • blockColumnDivergence (T ω) x +
            matVecMul (T ω x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)))) ((v ω).grad x))
      (effectiveDiffusivity P hP (m + h) ν : ℝ) - shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) =
        2 * ∫ ω, f ω ∂P.toMeasure := by
  let : NeZero d := ⟨by omega⟩
  intro Creg K1 cH hreg henergy
  obtain ⟨C, gl, hC, hgl, hgl32, HL⟩ :=
    exists_reinsertion_restricted_correction d cstar hd hcstar Creg K1 cH hreg henergy
  obtain ⟨gi, hgi, _, HI⟩ := reinsertion_block_flux_identity d hd cstar hcstar K1 cH henergy Creg hreg
  refine ⟨C, min gl gi, hC, lt_min hgl hgi, (min_le_left _ _).trans hgl32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h σ β U V μ κ hκ e he he₂ F hF Ft hFt χ hχ hχc hχs hχm
  obtain ⟨w, δ, G, hw, hwgrad, hG⟩ :=
    HL γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e he F hF
  obtain ⟨v, hv⟩ :=
    exists_reinsertion_flux_test_potential hP (stationarySkewField_neg hκ) ν e Ft hFt m
  have hgrad := reinsertion_flux_gradient_pair e (F (some false)) (F none) Ft w v hwgrad
    (hv.mono fun ω hω => hω.1)
  have ht (ω : ShellSequence d) : (ν.1 • (1 : Mat d) + κ ω 0).transpose =
      ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      show (κ ω 0).transpose = -κ ω 0 from hκ.2.2.1 ω 0]
  have hFt' : IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e Ft := by
    simp only [ht]
    exact hFt
  refine ⟨w, v, δ, G, hw, hv, hG, ?_⟩
  have identity := HI γ (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e he₂
    (F (some false)) (F none) Ft
  have hRestored : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + retainedShellSum (m + h) ∅ ∅ ω 0) e (F (some false)) :=
    hF (some false)
  have hNeutral : IsShellStationaryGradient P
      (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e (F none) := hF none
  have identityOfGradients := identity hRestored hNeutral hFt'
  have identityOnCube := identityOfGradients w v
  have identityWithRealization := identityOnCube hgrad
  have identityWithCutoff := identityWithRealization χ hχ hχc hχs hχm
  exact identityWithCutoff

end SpontaneousStochasticity.Reinsert
