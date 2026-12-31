module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.FirstCutoffFluxMoment
import SpontaneousStochasticity.Reinsert.Close.FirstRadialInputs
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The cutoff flux estimate on the stationary shell law -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Algsuperdiff.Section3.Cutoff Gauge Radial
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- The order-ten normalized cutoff flux in sections/05-contraction.tex:331,
on the original shell law and for either restored sign. -/
theorem exists_reinsertion_stationary_first_cutoff_flux (d : ℕ) (cstar : ℝ)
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
    ∀ reverse : Bool,
    let Q := openCube z ((3 : ℝ) ^ (m + 1))
    let A : ShellSequence d → CoeffField d := fun ω x => ν.1 • (1 : Mat d) +
      Blocks.retainedShellSum m ∅ ∅ ω x - scalarMatrix σ
    let g := fun ω x => (shellRealization (F (some reverse)) ω x).toVec -
      (shellRealization (F none) ω x).toVec
    let R₁ := fun ω => σ⁻¹ • ∫ y in Q, radialMollifier ζ m (z - y) •
      HilbertVec.ofVec (matVecMul (A ω y) (g ω y))
    MemLp R₁ 10 P.toMeasure ∧ eLpNorm R₁ 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Cr, g₀, hCr, hg₀, h32, HR⟩ :=
    exists_reinsertion_first_radial_inputs d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨K, hK, HK⟩ := exists_reinsertion_first_cutoff_flux_moment d hd ζ hζ hζc hζn hζr hζs hζmass
  let C := 1 + K.toReal * Cr
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, g₀, hC, hg₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e z he F hF reverse Q A g R₁
  obtain ⟨u, hU, _, hB⟩ := HR γ hg hγ hr P hP ν m c1 h₀ hb e z he (m + 1) (Or.inl rfl) F hF false
  let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
  let v : OmegaReg d γ → Vec d → Vec d := g ∘ Subtype.val
  let w (ω : OmegaReg d γ) := u (some reverse) ω - u none ω
  let G (ω : OmegaReg d γ) := reinsertionFirstLoad Q reverse
    (finiteShellIncrement ω.1 m (m + h₀)) (finiteShellIncrement ω.1 (m + h₀) (m + h))
    (u (some reverse) ω).toFun (w ω).toFun
  have hgMeas := reinsertion_correction_gradient_joint (F (some reverse)) (F none)
  have hv : Measurable (Function.uncurry v) :=
    hgMeas.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hhw := hU.mono fun ω hw => reinsertion_local_correction_gradient e
    (F (some reverse)) (F none) ω.1 (u (some reverse) ω) (u none ω)
    (hw.1 (some reverse)) (hw.1 none)
  have hG := hU.mono fun ω hω => hω.2 reverse
  let hγ' : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hg, hγ.trans h32⟩
  obtain ⟨hR, hRn⟩ := HK P hP hγ' ν false m z
    (reinsertion_regular_cutoff_joint hg ν.1 m id measurable_id) w G v hv hhw hG (hB reverse).1
  have hmap := reinsertion_regular_orientation_preserving P hP false
  let f (ω : OmegaReg d γ) := σ⁻¹ • (radialMollifier ζ m
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator
      (fun x => HilbertVec.ofVec (matVecMul
        (coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) x - scalarMatrix σ) (v ω x)))) z
  have hfn : eLpNorm f 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
    refine hRn.trans ?_
    have he := mul_le_mul_right (hB reverse).2 K
    refine he.trans ?_
    rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    nlinarith only [Real.sqrt_nonneg γ]
  have hQ : MeasurableSet Q :=
    (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))).isOpen.measurableSet
  have hfn_eq : f = R₁ ∘ Subtype.val := by
    funext ω
    dsimp only [f, R₁, Function.comp_apply]
    apply congrArg (σ⁻¹ • ·)
    rw [convolution_lsmul_swap, ← integral_indicator hQ]
    congr 1
    funext x
    have hh : coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg ω) x - scalarMatrix σ = A ω.1 x := by
      rw [coefficientCutoff_apply, ← Blocks.retainedShellSum_eq_abk_cutoff hg]
    by_cases hx : x ∈ Q
    · simp only [Set.indicator_of_mem hx, hh, v, Function.comp_apply]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  have hAm : Measurable (Function.uncurry A) := by
    have H := reinsertion_retained_field_joint (d := d) m ∅ ∅
    exact ((measurable_const (a := ν.1 • (1 : Mat d))).add H).sub_const _
  have hk : Measurable (fun x : Vec d => radialMollifier ζ m (z - x)) := by
    change Measurable (fun x => (((3 : ℝ) ^ m) ^ d)⁻¹ * ζ (((3 : ℝ) ^ m)⁻¹ • (z - x)))
    exact (hζ.continuous.measurable.comp
      ((measurable_const.sub measurable_id).const_smul (((3 : ℝ) ^ m)⁻¹))).const_mul _
  have hR₁ : Measurable R₁ := (reinsertion_flux_integral_measurable Q hAm hgMeas hk).const_smul σ⁻¹
  have hnorm : eLpNorm f 10 μ = eLpNorm R₁ 10 P.toMeasure := by
    rw [hfn_eq]
    exact eLpNorm_comp_measurePreserving hR₁.aestronglyMeasurable hmap
  rw [← hnorm]
  exact ⟨memLp_iff.mpr (hnorm.symm.trans_lt hR.eLpNorm_lt_top), hfn⟩

end SpontaneousStochasticity.Reinsert
