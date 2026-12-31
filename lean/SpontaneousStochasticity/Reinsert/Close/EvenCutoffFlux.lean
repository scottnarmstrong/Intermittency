module

public import SpontaneousStochasticity.Reinsert.Close.EvenRadialBudget
public import SpontaneousStochasticity.Reinsert.Close.EvenWeakLoad
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Close.FirstCutoffFluxMoment
import SpontaneousStochasticity.Reinsert.Close.FirstLoadSpatial
import SpontaneousStochasticity.Reinsert.CutoffFluxEstimate
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The cutoff flux term in the even mollified comparison -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge Radial
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal Convolution Matrix.Norms.Elementwise

/-- The order-four moment of the normalized, mollified cutoff flux
of the even correction on the regular sample law. -/
theorem exists_reinsertion_even_cutoff_flux_moment (d : ℕ) (cstar : ℝ)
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
    let _β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    let j := m + 1
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let U := openCube z ((3 : ℝ) ^ j)
    let A : OmegaReg d γ → CoeffField d :=
      fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let g (s : Bool) (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
      (shellRealization (F none) (T ω).1 x).toVec
    let V (ω : OmegaReg d γ) x := (1 / 2 : ℝ) • (g false ω x + g true ω x)
    let R (ω : OmegaReg d γ) := σ⁻¹ • ∫ x in U, radialMollifier ζ m (z - x) •
      HilbertVec.ofVec (matVecMul (A ω x - scalarMatrix σ) (V ω x))
    MemLp R 4 μ ∧ eLpNorm R 4 μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨CB, γ₀, hCB, hg₀, h32, HB⟩ :=
    exists_reinsertion_even_radial_budget d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨K, hK, HK⟩ := exists_reinsertion_cutoff_flux_estimate d hd ζ hζ hζc hζn hζr hζs hζmass
  let C := (1 + K.toReal) * CB
  refine ⟨C, γ₀, by dsimp only [C]; positivity, hg₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he j F hF adjoint μ T U A g V R
  obtain ⟨δ, hδ, ⟨hB, hBn⟩, hFsp⟩ := HB γ hg hγ hr P hP ν m c1 h₀ hb e z he j (Or.inl rfl) F hF adjoint
  let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
  let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
  let G (ω : OmegaReg d γ) := reinsertionFirstLoad U false
    (finiteShellIncrement (T ω).1 m (m + h₀))
    (finiteShellIncrement (T ω).1 (m + h₀) (m + h)) (v ω).toFun (w ω).toFun
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  have hWeak := reinsertion_even_cutoff_equation_of_corrections hg hP ν m h h₀ j hh₀ h₀h e z F hF adjoint δ hδ
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  have hA : Measurable (Function.uncurry A) := by
    exact reinsertion_regular_cutoff_joint hg ν.1 m T
      (by cases adjoint
          · exact measurable_id
          · exact (Cellprob.cellprob_measurePreserving_negateOmegaReg P hP).measurable)
  have hgM (s : Bool) : Measurable (Function.uncurry (g s)) :=
    (reinsertion_correction_gradient_joint (F (some s)) (F none)).comp
      ((hpres.measurable.comp measurable_fst).prodMk measurable_snd)
  have hVm : Measurable (Function.uncurry V) := ((hgM false).add (hgM true)).const_smul (1 / 2 : ℝ)
  have hρ : Measurable (fun x => radialMollifier ζ m (z - x)) := by
    change Measurable (fun x => (((3 : ℝ) ^ m) ^ d)⁻¹ * ζ (((3 : ℝ) ^ m)⁻¹ • (z - x)))
    exact (hζ.continuous.measurable.comp
      ((measurable_const.sub measurable_id).const_smul (((3 : ℝ) ^ m)⁻¹))).const_mul _
  have hM : Measurable R :=
    (reinsertion_flux_integral_measurable U (hA.sub_const _) hVm hρ).const_smul σ⁻¹
  have hU : MeasurableSet U := (Resolvent.killed_openCube_domain z ((3 : ℝ) ^ j)).isOpen.measurableSet
  have hconv (f : Vec d → HilbertVec d) :
      (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator f) z =
        ∫ x in U, radialMollifier ζ m (z - x) • f x := by
    rw [convolution_lsmul_swap, ← integral_indicator hU]
    congr 1
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, smul_zero]
  let a (ω : OmegaReg d γ) := coefficientCutoffCoeffOn (CoarseObservables.cutoffABKModel P hP ν) m
    (cutoffSampleOfOmegaReg hg (translateOmegaReg z (if adjoint then negateOmegaReg ω else ω))) (originCube d j)
  let B (ω : OmegaReg d γ) := radialPhysicalBudget z j (a ω) ν.1 σ (w ω) (G ω)
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hpoint : ∀ᵐ ω ∂μ, ‖R ω‖ₑ ≤ K * ‖B ω‖ₑ := by
    filter_upwards [hδ, hWeak, hFsp] with ω hδω hWω hFsω
    have hgEq : (w ω).grad =ᵐ[volumeMeasureOn U] V ω := by
      change ((1 / 2 : ℝ) • (δ false ω + δ true ω)).grad =ᵐ[volumeMeasureOn U] V ω
      rw [H1Function.smul_grad, H1Function.add_grad]
      exact ((hδω false).add (hδω true)).fun_comp ((1 / 2 : ℝ) • ·)
    obtain ⟨hL, hL'⟩ := reinsertion_first_load_spatial_l2 z (by positivity : 0 < (3 : ℝ) ^ j)
      (T ω).1 m h h₀ false (v ω) (w ω)
    have hAeq : A ω = coefficientCutoff ν.1 m
        (cutoffSampleOfOmegaReg hg (if adjoint then negateOmegaReg ω else ω)) := by
      cases adjoint <;> rfl
    change IsDivFormWeakSolutionOn (A ω) U (w ω) (G ω) at hWω
    rw [hAeq] at hWω
    have h := HK P hP ⟨hg, hγ.trans h32⟩ ω ν adjoint m z (G ω) hL hL' hFsω (w ω) hWω
    let f (x : Vec d) := HilbertVec.ofVec (matVecMul (A ω x - scalarMatrix σ) ((w ω).grad x))
    have hEq : R ω = σ⁻¹ • (radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U.indicator f) z := by
      rw [hconv]
      apply congrArg (σ⁻¹ • ·)
      exact integral_congr_ae (hgEq.symm.mono fun x hx =>
        congrArg (fun y => radialMollifier ζ m (z - x) • HilbertVec.ofVec (matVecMul (A ω x - scalarMatrix σ) y)) hx)
    rw [hEq, enorm_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hσ.le),
      ENNReal.ofReal_inv_of_pos hσ, enorm_eq_self]
    simpa only [f, hAeq] using h
  have hn := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 4 hM.aestronglyMeasurable hpoint
  refine ⟨memLp_iff.mpr (hn.trans_lt (ENNReal.mul_lt_top hK hB.eLpNorm_lt_top)), hn.trans ?_⟩
  refine (mul_le_mul_right hBn K).trans ?_
  rw [← ENNReal.ofReal_toReal hK.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  have hx : 0 ≤ γ * (h₀ : ℝ) := mul_nonneg hg.le (by exact_mod_cast hh₀)
  rw [mul_assoc (1 + K.toReal) CB]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hCB.le hx)

end SpontaneousStochasticity.Reinsert
