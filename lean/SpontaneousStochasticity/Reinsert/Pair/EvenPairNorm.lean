module

public import SpontaneousStochasticity.Reinsert.Close.EvenWeakLoad
import SpontaneousStochasticity.Reinsert.Pair.EvenOscillation
import SpontaneousStochasticity.Reinsert.Pair.EvenHolderReadout
import SpontaneousStochasticity.Reinsert.Pair.InteriorEvenLoads
import SpontaneousStochasticity.Reinsert.Pair.PairNormReadout
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The second-order Hölder pair bound on the cutoff window -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

/-- At every center and in either orientation, the even correction and
its centered load satisfy the order-8/3 pair bound of
sections/05-contraction.tex:347–350. The same constant works for both
orientations. -/
theorem exists_reinsertion_second_order_bound (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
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
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let T (adj : Bool) : OmegaReg d γ → OmegaReg d γ := if adj then negateOmegaReg else id
    let a (adj : Bool) (ω : OmegaReg d γ) := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T adj ω))
    let k (adj : Bool) (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T adj ω).1 m (m + h₀)
    let b (adj : Bool) (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T adj ω).1 (m + h₀) (m + h)
    ∃ (δ : Bool → Bool → OmegaReg d γ → H1Function V) (G : Bool → OmegaReg d γ → Vec d → Vec d),
      let w (adj : Bool) (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ adj false ω + δ adj true ω)
      let v (adj : Bool) (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ adj false ω + (-1 : ℝ) • δ adj true ω)
      let N (adj : Bool) (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (w adj ω).toFun (G adj ω)
      let p := ENNReal.ofReal (8 / 3)
      (∀ᵐ ω ∂μ, ∀ adj : Bool, (∀ s : Bool, (δ adj s ω).grad =ᵐ[volumeMeasureOn V] fun x =>
        (shellRealization (F (some s)) (T adj ω).1 x).toVec -
        (shellRealization (F none) (T adj ω).1 x).toVec) ∧ ContinuousOn (w adj ω).toFun (closure V) ∧
        Set.EqOn (G adj ω) (reinsertionCenteredLoad V (k adj ω) (v adj ω).toFun +
          reinsertionCenteredLoad V (b adj ω) (w adj ω).toFun) V ∧
        ContinuousOn (G adj ω) (closure V) ∧ IsDivFormWeakSolutionOn (a adj ω) V (w adj ω) (G adj ω)) ∧
      (∀ adj : Bool, MemLp (N adj) p μ) ∧
      eLpNorm (N false) p μ + eLpNorm (N true) p μ ≤ ENNReal.ofReal (C * (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨ζ, hζ, hζc, hζn, hζr, hζs, hζmass⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨Co, g₁, hCo, hg₁, h32, HO⟩ := exists_reinsertion_even_oscillation
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CL, g₂, hCL, hg₂, _, HL⟩ :=
    exists_reinsertion_interior_even_load d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨CH, g₃, hCH, hg₃, _, HH⟩ := exists_reinsertion_even_holder_readout d cstar hcstar Creg hreg
  let C₀ := CH * (Co + CL) + CL
  let C := 2 * C₀
  refine ⟨C, min g₁ (min g₂ g₃), by dsimp only [C, C₀]; positivity,
    lt_min hg₁ (lt_min hg₂ hg₃), (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F Ft hF hFt μ V T a k b
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  let p := ENNReal.ofReal (8 / 3)
  let x := γ * (h₀ : ℝ)
  have hx : 0 ≤ x := mul_nonneg hg.le
    (by exact_mod_cast (show 0 ≤ h₀ by have := hb.2.2.2.2.1; omega))
  have hg₁' : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hg₂' : γ ≤ g₂ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hg₃' : γ ≤ g₃ := hγ.trans ((min_le_right _ _).trans (min_le_right _ _))
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let Q := openCube z ((3 : ℝ) ^ (m + 3))
  have hU := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hUQ : U ⊆ Q := Dirmean.dirichlet_openCube_mono z (by omega)
  have hVU : V ⊆ U := Dirmean.dirichlet_openCube_mono z (by omega)
  have hvol (r : ℝ) (hr : 0 < r) : (volume (openCube z r)).toReal ≠ 0 := by
    rw [Classical.volume_openCube_side z hr, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hfour : (4 : ℝ≥0∞) ≤ ENNReal.ofReal (24 / 5) := by norm_num
  have hpair : p ≤ ENNReal.ofReal (24 / 5) := by
    apply ENNReal.ofReal_le_ofReal
    norm_num
  have hp₁ : 1 ≤ p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  let δV (adj : Bool) := HL γ hg hg₂' hr P hP ν m c1 h₀ hb e z he F hF (m + 1) le_rfl (by omega) adj
  choose δ G hδm hδ hL hG using δV
  refine ⟨δ, G, ae_all_iff.2 hδ, ?_⟩
  let w (adj : Bool) (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δ adj false ω + δ adj true ω)
  let N (adj : Bool) (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (w adj ω).toFun (G adj ω)
  change (∀ adj : Bool, MemLp (N adj) p μ) ∧
    eLpNorm (N false) p μ + eLpNorm (N true) p μ ≤ ENNReal.ofReal (C * x)
  have H (adj : Bool) : MemLp (N adj) p μ ∧ eLpNorm (N adj) p μ ≤ ENNReal.ofReal (C₀ * x) := by
    obtain ⟨o, ho, hOp, hOn⟩ := HO γ hg hg₁' hr P hP ν m c1 h₀ hb e z he F Ft hF hFt adj
    obtain ⟨δU, g, hum, hδU, hLUp, g', hg'm, hg'e⟩ :=
      HL γ hg hg₂' hr P hP ν m c1 h₀ hb e z he F hF (m + 2) (by omega) le_rfl adj
    obtain ⟨G', hG'm, hG'e⟩ := hG adj
    let u (ω : OmegaReg d γ) := (1 / 2 : ℝ) • (δU false ω + δU true ω)
    let O (ω : OmegaReg d γ) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (u ω).toFun
    have hu : ∀ᵐ ω ∂μ, (u ω).grad =ᵐ[volumeMeasureOn U] ((o ω).restrict hU.isOpen hUQ).grad := by
      filter_upwards [hδU, ho] with ω hu ho
      change ((1 / 2 : ℝ) • (δU false ω + δU true ω)).grad =ᵐ[volumeMeasureOn U] (o ω).grad
      rw [H1Function.smul_grad, H1Function.add_grad]
      exact (((hu.1 false).add (hu.1 true)).fun_comp ((1 / 2 : ℝ) • ·)).trans
        (ho.filter_mono (ae_mono (Measure.restrict_mono_set volume hUQ))).symm
    have hOe : O =ᵐ[μ] fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (o ω).toFun :=
      hu.mono fun ω hw => congrArg ((3 : ℝ) ^ (-m) * ·)
        (reinsertion_centered_oscillation_eq hU (u ω) ((o ω).restrict hU.isOpen hUQ) hw
          (hvol _ (by positivity)))
    obtain ⟨hLU, hLUn⟩ := reinsertion_load_holder_moment_of_scaled (p := ENNReal.ofReal (24 / 5))
      m (m + 2) z σ β hσ g g' hg'm
      (by filter_upwards [hg'e, hδU] with ω heq hω; exact ⟨heq, hω.2.2.2.1.mono subset_closure⟩) hLUp.1
    obtain ⟨hhp, hhn⟩ := HH γ hg hg₃' P hP ν m z adj u g hum
      (hδU.mono fun _ hw => ⟨hw.2.1.mono (hVU.trans subset_closure), hw.2.2.2.1, hw.2.2.2.2⟩)
      (hOp.ae_eq hOe.symm) (hLU.mono_exponent hfour)
    let Hparent (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (u ω).toFun
    let Hchild (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (w adj ω).toFun
    have hHe : Hparent =ᵐ[μ] Hchild := by
      filter_upwards [hδU, hδ adj] with ω hu hv
      let u' := (u ω).restrict hV.isOpen hVU
      have hδeq (s : Bool) : (δU s ω).grad =ᵐ[volumeMeasureOn V] (δ adj s ω).grad :=
        ((hu.1 s).filter_mono (ae_mono (Measure.restrict_mono_set volume hVU))).trans (hv.1 s).symm
      have hgv : u'.grad =ᵐ[volumeMeasureOn V] (w adj ω).grad := by
        change ((1 / 2 : ℝ) • (δU false ω + δU true ω)).grad =ᵐ[volumeMeasureOn V]
          ((1 / 2 : ℝ) • (δ adj false ω + δ adj true ω)).grad
        simp only [H1Function.smul_grad, H1Function.add_grad]
        exact ((hδeq false).add (hδeq true)).fun_comp ((1 / 2 : ℝ) • ·)
      exact congrArg (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * ·)
        (reinsertion_same_gradient_holder hV (hvol _ (by positivity)) u' (w adj ω) hgv
          (hu.2.1.mono (hVU.trans subset_closure)) (hv.2.1.mono subset_closure) (1 - β))
    obtain ⟨hLV, hLVn⟩ := reinsertion_load_holder_moment_of_scaled (p := ENNReal.ofReal (24 / 5))
      m (m + 1) z σ β hσ (G adj) G' hG'm
      (by filter_upwards [hG'e, hδ adj] with ω heq hω; exact ⟨heq, hω.2.2.2.1.mono subset_closure⟩) (hL adj).1
    have hHn : eLpNorm Hchild p μ ≤ ENNReal.ofReal CH *
        (ENNReal.ofReal (Co * x) + ENNReal.ofReal (CL * x)) :=
      (eLpNorm_congr_ae hHe.symm).trans_le (hhn.trans (mul_le_mul_right
        (add_le_add ((eLpNorm_congr_ae hOe).trans_le hOn)
          ((eLpNorm_le_eLpNorm_of_exponent_le hfour).trans (hLUn.trans hLUp.2))) _))
    let L (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ G adj ω)
    have hN : N adj = Hchild + L := by
      funext ω
      rfl
    have hLn : eLpNorm L p μ ≤ ENNReal.ofReal (CL * x) :=
      (eLpNorm_le_eLpNorm_of_exponent_le hpair).trans (hLVn.trans (hL adj).2)
    rw [hN]
    refine ⟨(hhp.ae_eq hHe).add (hLV.mono_exponent hpair),
      (eLpNorm_add_le hp₁).trans ((add_le_add hHn hLn).trans_eq ?_)⟩
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCH,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [C₀]
    ring
  refine ⟨fun adj => (H adj).1, (add_le_add (H false).2 (H true).2).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (by dsimp only [C₀]; positivity) (by dsimp only [C₀]; positivity)]
  congr 1
  dsimp only [C]
  ring

end SpontaneousStochasticity.Reinsert
