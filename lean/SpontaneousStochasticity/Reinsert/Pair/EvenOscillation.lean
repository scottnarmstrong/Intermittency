module

public import SpontaneousStochasticity.Reinsert.Close.EvenRadialBudget
public import SpontaneousStochasticity.Radial.Mollifier
import SpontaneousStochasticity.Reinsert.Pair.EvenGradientRealization
import SpontaneousStochasticity.Reinsert.Pair.EvenMollifiedInverse
import SpontaneousStochasticity.Reinsert.Pair.CenteredOscillationMoment
import SpontaneousStochasticity.Reinsert.Close.FirstOscillationMoment
import SpontaneousStochasticity.Reinsert.Close.FirstLoadSpatial
import SpontaneousStochasticity.Reinsert.Close.EvenWeakLoad
import SpontaneousStochasticity.Reinsert.Close.TranslatedWindow
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.RadialProbabilityKernel
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.Energy.KernelSupport
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The order-four even oscillation on the interior cube -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff CoarseObservables
open Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

private theorem reinsertion_even_radial_window {d : ℕ} {γ cstar : ℝ} {Ω : Type}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (T : Ω → ShellSequence d) (hT : MeasurePreserving T μ P.toMeasure)
    (ζ : Vec d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζn : ∀ x, 0 ≤ ζ x) (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1)
    (m : ℤ) (z : Vec d) (Fp Fm F₀ : ShellGradientL2 P) :
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let g (F : ShellGradientL2 P) (ω : Ω) x := (shellRealization F (T ω) x).toVec -
      (shellRealization F₀ (T ω) x).toVec
    let W (F : ShellGradientL2 P) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (-y) •
      (shellRealization F ω y - shellRealization F₀ ω y)
    let We := (1 / 2 : ℝ) • (W Fp + W Fm)
    MemLp We 4 P.toMeasure →
    ∀ w : Ω → H1Function Q,
      (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn Q] fun x =>
        (1 / 2 : ℝ) • (g Fp ω x + g Fm ω x)) →
    let kk ω := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator (w ω).toFun
    let N (ω : Ω) :=
      eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ (kk ω) x) (basisVec i))) 2
        (necasCubeMeasure z ((3 : ℝ) ^ (m + 2)))
    MemLp N 4 μ ∧ eLpNorm N 4 μ ≤ eLpNorm We 4 P.toMeasure := by
  intro Q g W We hW w hw kk N
  let Fav : ShellGradientL2 P := (1 / 2 : ℝ) • (Fp + Fm)
  have hgav := hT.quasiMeasurePreserving.ae
    (reinsertion_half_gradient_realization hP Fp Fm)
  have hwg : ∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn Q] fun x =>
    (shellRealization Fav (T ω) x).toVec - (shellRealization F₀ (T ω) x).toVec := by
    filter_upwards [hw, hgav] with ω hω hω'
    refine hω.trans ?_
    filter_upwards [hω'.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    change shellRealization Fav (T ω) x = _ at hx
    rw [hx]
    change (1 / 2 : ℝ) • ((shellRealization Fp (T ω) x).toVec -
      (shellRealization F₀ (T ω) x).toVec +
      ((shellRealization Fm (T ω) x).toVec -
        (shellRealization F₀ (T ω) x).toVec)) =
      (1 / 2 : ℝ) • ((shellRealization Fp (T ω) x).toVec +
        (shellRealization Fm (T ω) x).toVec) -
        (shellRealization F₀ (T ω) x).toVec
    ext i
    change (1 / 2 : ℝ) * (_ - _ + (_ - _)) = (1 / 2 : ℝ) * (_ + _) - _
    ring
  let ρ (y : Vec d) := radialMollifier ζ m (-y)
  let η := volume.withDensity (fun y => ENNReal.ofReal (ρ y))
  have hz x (hx : (1 / 2 : ℝ) ≤ euclideanNorm x) : ζ x = 0 := by
    by_contra hf
    exact (not_lt_of_ge hx) (hζs (subset_tsupport _ hf))
  obtain ⟨hη, _⟩ := reinsertion_radial_probability_kernel ζ m hζ.continuous hζc hζn @hζr hz hζmass
  let : IsProbabilityMeasure η := hη
  obtain ⟨hρ, _, _⟩ := Energy.block_mollifier_origin_support m hζ hζc hζs
  have hρn (y : Vec d) : 0 ≤ ρ y := mul_nonneg (by positivity) (hζn _)
  have hmol := reinsertion_even_mollified_difference hP ρ hρ.continuous hρn
    Fp Fm F₀
  have hmol' : W Fav =ᵐ[P.toMeasure] We := hmol
  obtain ⟨hNp, hNn⟩ := reinsertion_translated_mollified_window_moment hP T hT ζ hζ hζc hζs m z
    Fav F₀ (p := 4) (by norm_num) (by norm_num) (hW.ae_eq hmol'.symm) w hwg
  exact ⟨hNp, hNn.trans_eq (eLpNorm_congr_ae hmol')⟩

/-- On the regular sample law, the oscillation of the even correction on
the cube at scale m+2 has order-four norm of size γh₀. The potential is
carried by the larger radial window in sections/05-contraction.tex:346. -/
theorem exists_reinsertion_even_oscillation (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    let g (s : Bool) (ω : OmegaReg d γ) y := (shellRealization (F (some s)) (T ω).1 y).toVec -
      (shellRealization (F none) (T ω).1 y).toVec
    ∃ w : OmegaReg d γ → H1Function Q,
      (∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn Q] fun x => (1 / 2 : ℝ) • (g false ω x + g true ω x)) ∧
      let O (ω : OmegaReg d γ) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
      MemLp O 4 μ ∧ eLpNorm O 4 μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨ψ, hψ⟩ := Energy.exists_block_clipping_bump
  obtain ⟨Cw, g₁, hCw, hg₁, h32, HW⟩ := exists_reinsertion_even_mollified_inverse
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass ψ hψ Creg hreg K1 cH henergy
  obtain ⟨Cb, g₂, hCb, hg₂, _, HB⟩ :=
    exists_reinsertion_even_radial_budget d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨_, g₃, _, hg₃, _, HC⟩ :=
    exists_reinsertion_first_holder_cover d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨κ, hκ, HO⟩ := exists_reinsertion_cutoff_oscillation_estimate d hd ζ hζ hζc hζn hζr hζs hζmass
  let C := 1 + κ.toReal * (Cw + Cb)
  refine ⟨C, min g₁ (min g₂ g₃), by dsimp only [C]; positivity,
    lt_min hg₁ (lt_min hg₂ hg₃), (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h e z he F Ft hF hFt adjoint μ T Q U g
  let rot := Subtype.val ∘ T
  have hrot := reinsertion_regular_orientation_preserving P hP adjoint
  have hγ₁ : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hγ₂ : γ ≤ g₂ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₃ : γ ≤ g₃ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨δ, hδ, ⟨hB, hBn⟩, hFsp⟩ := HB γ hg hγ₂ hr P hP ν m c1 h₀ hb e z he (m + 3)
    (Or.inr rfl) F hF adjoint
  obtain ⟨w₁, hw₁m, hw₁, _, _⟩ := HC γ hg hγ₃ hr P hP ν m c1 h₀ hb e z he
    (m + 3) (by omega) le_rfl F hF adjoint false
  obtain ⟨w₂, hw₂m, hw₂, _, _⟩ := HC γ hg hγ₃ hr P hP ν m c1 h₀ hb e z he
    (m + 3) (by omega) le_rfl F hF adjoint true
  let w (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + δ true ω)
  let v (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ false ω + (-1 : ℝ) • δ true ω)
  let w' (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (w₁ ω + w₂ ω)
  have hw : ∀ᵐ ω ∂μ, (w ω).grad =ᵐ[volumeMeasureOn Q] fun x =>
      (1 / 2 : ℝ) • (g false ω x + g true ω x) := by
    filter_upwards [hδ] with ω hw
    rw [show (w ω).grad = ((1 / 2 : ℝ) • (δ false ω + δ true ω)).grad from rfl,
      H1Function.smul_grad, H1Function.add_grad]
    exact ((hw false).add (hw true)).fun_comp ((1 / 2 : ℝ) • ·)
  refine ⟨w, hw, ?_⟩
  intro O
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let K (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 m (m + h₀)
  let B (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
  let a (ω : OmegaReg d γ) := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
    (cutoffSampleOfOmegaReg hg (translateOmegaReg z (if adjoint then negateOmegaReg ω else ω))) (originCube d (m + 3))
  let G (ω : OmegaReg d γ) := reinsertionCenteredLoad Q (K ω) (v ω).toFun +
    reinsertionCenteredLoad Q (B ω) (w ω).toFun
  let b (ω : OmegaReg d γ) := radialPhysicalBudget z (m + 3) (a ω) ν.1 σ (w ω) (G ω)
  let kk (ω : OmegaReg d γ) :=
    radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator (w ω).toFun
  let N (ω : OmegaReg d γ) :=
    eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ (kk ω) x) (basisVec i))) 2
      (necasCubeMeasure z ((3 : ℝ) ^ (m + 2)))
  have hh₀ : 0 ≤ h₀ := le_trans (by norm_num) hb.2.2.2.2.1
  have h₀h : h₀ ≤ h := by have H := hb.2.2.2.2.2; omega
  have hWeak := reinsertion_even_cutoff_equation_of_corrections hg hP ν m h h₀ (m + 3)
    hh₀ h₀h e z F hF adjoint δ hδ
  obtain ⟨hW, hWn⟩ := HW γ hγ₁ hr P hP ν m c1 h₀ hb e he F Ft hF hFt
  obtain ⟨hNp, hNn⟩ := reinsertion_even_radial_window hP rot hrot ζ hζ hζc hζn hζr hζs hζmass
    m z (F (some false)) (F (some true)) (F none) hW w hw
  have hNn' : eLpNorm N 4 μ ≤ ENNReal.ofReal (Cw * (γ * (h₀ : ℝ))) := hNn.trans hWn
  have hZ : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hg, hγ₁.trans h32⟩
  have hT (ω : OmegaReg d γ) : (if adjoint then negateOmegaReg ω else ω) = T ω := by
    cases adjoint <;> rfl
  have hpoint : ∀ᵐ ω ∂μ, (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
      eLpNorm (fun x => (w ω).toFun x - volumeAverage U (w ω).toFun) 2
        (necasCubeMeasure z ((3 : ℝ) ^ (m + 2))) ≤ κ * (N ω + b ω) := by
    filter_upwards [hWeak, hFsp] with ω hweak hFs
    obtain ⟨hL, hL'⟩ := reinsertion_first_load_spatial_l2 z (by positivity : 0 < (3 : ℝ) ^ (m + 3))
      (T ω).1 m h h₀ false (v ω) (w ω)
    have H := HO P hP hZ ω ν adjoint m z
    simp only [hT] at H
    simpa only [b, a, hT] using H (G ω) hL hL' hFs (w ω) hweak
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  let : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have hw'm : AEMeasurable (fun ω => (w' ω).toScalarL2) μ := by
    have H := (hw₁m.add hw₂m).const_smul (1 / 2 : ℝ)
    have he : (fun ω => (w' ω).toScalarL2) =
        (1 / 2 : ℝ) • ((fun ω => (w₁ ω).toScalarL2) + fun ω => (w₂ ω).toScalarL2) := by
      funext ω
      simp only [w', H1Function.toScalarL2_smul, H1Function.toScalarL2_add, Pi.smul_apply, Pi.add_apply]
    rw [he]
    exact H
  have heq : ∀ᵐ ω ∂μ, (w' ω).grad =ᵐ[volumeMeasureOn Q] (w ω).grad := by
    filter_upwards [hw₁, hw₂, hw] with ω h₁ h₂ hω
    change ((1 / 2 : ℝ) • (w₁ ω + w₂ ω)).grad =ᵐ[volumeMeasureOn Q] (w ω).grad
    rw [H1Function.smul_grad, H1Function.add_grad]
    exact ((h₁.2.add h₂.2).fun_comp ((1 / 2 : ℝ) • ·)).trans hω.symm
  change MemLp b 4 μ at hB
  change eLpNorm b 4 μ ≤ _ at hBn
  change MemLp N 4 μ at hNp
  have H := reinsertion_radial_oscillation_moment_of_gradient (μ := μ) 4 (by norm_num) m z
    w w' hw'm heq N b κ hκ hNp hB hpoint
  obtain ⟨hOp, hOn⟩ := H
  refine ⟨hOp, hOn.trans ?_⟩
  have hx : 0 ≤ γ * (h₀ : ℝ) := mul_nonneg hg.le (by exact_mod_cast hh₀)
  have hn := mul_le_mul_right (add_le_add hNn' hBn) κ
  refine hn.trans ?_
  rw [← ENNReal.ofReal_toReal hκ.ne, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  rw [← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hx

end SpontaneousStochasticity.Reinsert
