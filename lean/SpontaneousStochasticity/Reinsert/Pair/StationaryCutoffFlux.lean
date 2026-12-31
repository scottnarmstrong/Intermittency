module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.EvenCutoffFlux
import SpontaneousStochasticity.Reinsert.Close.FirstCutoffFluxMoment
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocks.CutoffMoments

/-! # The cutoff flux estimate on the stationary shell law -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Algsuperdiff.Section3.Cutoff Gauge Radial
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- The order-four normalized cutoff flux in sections/05-contraction.tex:346,
on the original shell law for the even correction. -/
theorem exists_reinsertion_stationary_even_cutoff_flux (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ sign, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e (F sign)) →
    let Q := openCube z ((3 : ℝ) ^ (m + 1))
    let A : ShellSequence d → CoeffField d := fun ω x => ν.1 • (1 : Mat d) +
      Blocks.retainedShellSum m ∅ ∅ ω x - scalarMatrix σ
    let g (s : Bool) := fun ω x => (shellRealization (F (some s)) ω x).toVec -
      (shellRealization (F none) ω x).toVec
    let V (ω : ShellSequence d) x := (1 / 2 : ℝ) • (g false ω x + g true ω x)
    let R := fun ω => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (z - y) •
      HilbertVec.ofVec (matVecMul (A ω y) (V ω y))
    MemLp R 4 P.toMeasure ∧ eLpNorm R 4 P.toMeasure ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, g₀, hC, hg₀, h32, H⟩ :=
    exists_reinsertion_even_cutoff_flux_moment d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass
      Creg hreg K1 cH henergy
  refine ⟨C, g₀, hC, hg₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e z he F hF Q A g V R
  obtain ⟨hR, hRn⟩ := H γ hg hγ hr P hP ν m c1 h₀ hb e z he F hF false
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  have hmap := reinsertion_regular_orientation_preserving P hP false
  have hAm : Measurable (Function.uncurry A) := by
    have H := reinsertion_retained_field_joint (d := d) m ∅ ∅
    exact ((measurable_const (a := ν.1 • (1 : Mat d))).add H).sub_const _
  have hgm (s : Bool) : Measurable (Function.uncurry (g s)) :=
    reinsertion_correction_gradient_joint (F (some s)) (F none)
  have hVm : Measurable (Function.uncurry V) :=
    ((hgm false).add (hgm true)).const_smul (1 / 2 : ℝ)
  have hk : Measurable (fun x : Vec d => radialMollifier ζ m (z - x)) := by
    change Measurable (fun x => (((3 : ℝ) ^ m) ^ d)⁻¹ * ζ (((3 : ℝ) ^ m)⁻¹ • (z - x)))
    exact (hζ.continuous.measurable.comp
      ((measurable_const.sub measurable_id).const_smul (((3 : ℝ) ^ m)⁻¹))).const_mul _
  have hm : Measurable R := (reinsertion_flux_integral_measurable Q hAm hVm hk).const_smul σ⁻¹
  have hEq : (fun ω : OmegaReg d γ => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (z - y) •
      HilbertVec.ofVec (matVecMul
        (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) y - scalarMatrix σ)
        (V ω.1 y))) = R ∘ Subtype.val := by
    funext ω
    dsimp only [R, Function.comp_apply]
    apply congrArg (σ⁻¹ • ·)
    congr 1
    funext y
    rw [coefficientCutoff_apply, ← Blocks.retainedShellSum_eq_abk_cutoff hg]
  change MemLp (fun ω : OmegaReg d γ => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (z - y) •
      HilbertVec.ofVec (matVecMul
        (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) y - scalarMatrix σ)
        (V ω.1 y))) 4 μ at hR
  change eLpNorm (fun ω : OmegaReg d γ => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (z - y) •
      HilbertVec.ofVec (matVecMul
        (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) y - scalarMatrix σ)
        (V ω.1 y))) 4 μ ≤ _ at hRn
  rw [hEq] at hR hRn
  have heq : eLpNorm (R ∘ Subtype.val) 4 μ = eLpNorm R 4 P.toMeasure :=
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hmap
  rw [← heq]
  exact ⟨memLp_iff.mpr (heq.symm.trans_lt hR.eLpNorm_lt_top), hRn⟩

end SpontaneousStochasticity.Reinsert
