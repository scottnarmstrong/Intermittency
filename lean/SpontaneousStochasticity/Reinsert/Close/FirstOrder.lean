module

public import SpontaneousStochasticity.Reinsert.Close.ParentInputs
public import SpontaneousStochasticity.Reinsert.Close.FirstOscillation
import SpontaneousStochasticity.Reinsert.Close.FirstEnergyReadout
import SpontaneousStochasticity.Reinsert.Close.FirstHolderReadout
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Cellprob.RegularLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # The assembled first-order energy and Hölder pair bound -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_holder_centering {d : ℕ} (U : Set (Vec d)) (α b : ℝ)
    (u : Vec d → ℝ) :
    Pairing.pairingHolderSeminormOn U α (fun x => u x - b) =
      Pairing.pairingHolderSeminormOn U α u := by
  simp only [Pairing.pairingHolderSeminormOn, sub_sub_sub_cancel_right]

private theorem reinsertion_ordered_cubes_mono {d : ℕ} (z : Vec d) {a b : ℤ} (hab : a ≤ b) :
    openCube z ((3 : ℝ) ^ a) ⊆ openCube z ((3 : ℝ) ^ b) := by
  rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hab) (by norm_num))

/-- The order-eight normalized energy and order-six Hölder pair bound
in sections/05-contraction.tex:339–343, at every observation center. The load of the pair norm is centered on its own cube. -/
theorem exists_reinsertion_first_order_bound (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let σ := (effectiveDiffusivity P hP m ν : ℝ)
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ m)
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let K (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 m (m + h₀)
    let B (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ (u : Option Bool → OmegaReg d γ → H1Function V) (G : Bool → OmegaReg d γ → Vec d → Vec d),
      let δ (s : Bool) ω := u (some s) ω - u none ω
      (∀ᵐ ω ∂μ, (∀ s, Energy.isBlockPotentialOn e (F s) (T ω).1 (u s ω)) ∧
        ∀ s, Set.EqOn (G s ω) (reinsertionFirstLoad V s (K ω) (B ω)
          (u (some s) ω).toFun (δ s ω).toFun) V) ∧
      ∀ s : Bool,
      let D := fun ω => Energy.blockNormalizedEnergy ν.1 σ Q
        (fun x => (shellRealization (F (some s)) (T ω).1 x).toVec -
          (shellRealization (F none) (T ω).1 x).toVec)
      let N := fun ω => Pairing.holderPairNorm m β σ V (δ s ω).toFun (G s ω)
      MemLp D 8 μ ∧ MemLp N 6 μ ∧
        eLpNorm D 8 μ + eLpNorm N 6 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨ζ, hζ, hζc, hζn, hζr, hζs, hζmass⟩ := Energy.exists_block_radial_kernel d
  obtain ⟨Co, g₁, hCo, hg₁, h32, HO⟩ := exists_reinsertion_first_oscillations
    d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass Creg hreg K1 cH henergy
  obtain ⟨CL, g₂, hCL, hg₂, _, HL⟩ :=
    exists_reinsertion_parent_first_load d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨CE, g₃, hCE, hg₃, _, HE⟩ := exists_reinsertion_first_energy_readout d cstar hcstar
  obtain ⟨CH, g₄, hCH, hg₄, _, HH⟩ := exists_reinsertion_first_holder_readout d cstar hcstar Creg hreg
  let γ₀ := min g₁ (min g₂ (min g₃ g₄))
  let C := 1 + (CE + CH) * (Co + CL) + CL
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, γ₀, hC, lt_min hg₁ (lt_min hg₂ (lt_min hg₃ hg₄)), (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F hF adjoint μ T Q V K B
  have hγ₁ : γ ≤ g₁ := hγ.trans (min_le_left _ _)
  have hγ₂ : γ ≤ g₂ := (hγ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₃ : γ ≤ g₃ := ((hγ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ₄ : γ ≤ g₄ := ((hγ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨uo, huo, hO⟩ := HO γ hg hγ₁ hr P hP ν m c1 h₀ hb e z he F hF adjoint
  obtain ⟨up, gp, hup, hupm, hLp⟩ :=
    HL γ hg hγ₂ hr P hP ν m c1 h₀ hb e z he (m + 2) (by omega) le_rfl F hF adjoint
  obtain ⟨u, G, hu, _, hLv⟩ :=
    HL γ hg hγ₂ hr P hP ν m c1 h₀ hb e z he (m + 1) le_rfl (by omega) F hF adjoint
  refine ⟨u, G, hu.mono (fun _ hw => ⟨fun s => (hw.1 s).1, fun s => (hw.2 s).1⟩), ?_⟩
  intro s D N
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let W := openCube z ((3 : ℝ) ^ (m + 3))
  let w (ω : OmegaReg d γ) := up (some s) ω - up none ω
  let v (ω : OmegaReg d γ) := u (some s) ω - u none ω
  let O (ω : OmegaReg d γ) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
  have hUI := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hVI := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hUW : U ⊆ W := reinsertion_ordered_cubes_mono z (by omega)
  have hVU : V ⊆ U := reinsertion_ordered_cubes_mono z (by omega)
  have hposU : (volume U).toReal ≠ 0 := by
    change (volume (openCube z ((3 : ℝ) ^ (m + 2)))).toReal ≠ 0
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hposV : (volume V).toReal ≠ 0 := by
    change (volume (openCube z ((3 : ℝ) ^ (m + 1)))).toReal ≠ 0
    rw [Classical.volume_openCube_side _ (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  let a := Real.sqrt (γ * (h₀ : ℝ))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hroot : Real.sqrt γ ≤ a :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hb.2.2.2.2.1))
  have hCLb : ENNReal.ofReal (CL * Real.sqrt γ) ≤ ENNReal.ofReal (CL * a) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hroot hCL.le)
  have hOeq : (fun ω => (3 : ℝ) ^ (-m) *
      Classical.normalizedCubeOscillation U (uo (some s) ω - uo none ω).toFun) =ᵐ[μ] O := by
    filter_upwards [huo, hup] with ω ho hp
    let q := ((uo (some s) ω - uo none ω).restrict hUI.isOpen hUW)
    have hG (t : Option Bool) : (uo t ω).grad =ᵐ[volumeMeasureOn U] (up t ω).grad := by
      exact ((ho t).filter_mono (ae_mono (Measure.restrict_mono_set volume hUW))).trans (hp.1 t).1.symm
    have hg : q.grad =ᵐ[volumeMeasureOn U] (w ω).grad := by
      change (uo (some s) ω - uo none ω).grad =ᵐ[volumeMeasureOn U] (up (some s) ω - up none ω).grad
      rw [H1Function.sub_grad, H1Function.sub_grad]
      exact (hG (some s)).sub (hG none)
    exact congrArg ((3 : ℝ) ^ (-m) * ·) (reinsertion_centered_oscillation_eq hUI q (w ω) hg hposU)
  have hOm := (hO s).1.ae_eq hOeq
  have hOn := (eLpNorm_congr_ae hOeq.symm).trans_le (hO s).2
  let gδ (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
    (shellRealization (F none) (T ω).1 x).toVec
  have hgδ : Measurable (Function.uncurry gδ) :=
    (reinsertion_correction_gradient_joint (F (some s)) (F none)).comp
      (f := fun p : OmegaReg d γ × Vec d => ((T p.1).1, p.2))
      (((reinsertion_regular_orientation_preserving P hP adjoint).measurable.comp measurable_fst).prodMk measurable_snd)
  have hwg := hup.mono fun ω hp => reinsertion_local_correction_gradient e
    (F (some s)) (F none) (T ω).1 (up (some s) ω) (up none ω) (hp.1 _).1 (hp.1 _).1
  obtain ⟨hDm, hDn⟩ := HE γ hg hγ₃ P hP ν m z adjoint w (gp s) gδ hgδ
    (by filter_upwards [hup, hwg] with ω hp hg'; exact ⟨(hp.2 s).2.2.1, hg'⟩)
    (hup.mono fun ω hp => (hp.2 s).2.2.2) hOm (hLp s).2.1.1
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hwm : AEMeasurable (fun ω => (w ω).toScalarL2) μ := by
    rw [show (fun ω => (w ω).toScalarL2) = (fun ω => (up (some s) ω).toScalarL2) -
      (fun ω => (up none ω).toScalarL2) from funext fun ω => Homogenization.toScalarL2_sub _ _]
    exact (hupm (some s)).sub (hupm none)
  obtain ⟨hHm, hHn⟩ := HH γ hg hγ₄ P hP ν m z adjoint w (gp s) hwm
    (by filter_upwards [hup] with ω hp
        refine ⟨?_, (hp.2 s).2.1, (hp.2 s).2.2.1⟩
        rw [H1Function.sub_toFun]
        exact ((hp.1 (some s)).2.sub (hp.1 none).2).mono hVU)
    hOm (hLp s).2.2.1
  let H (ω : OmegaReg d γ) := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
    Pairing.pairingHolderSeminormOn V (1 - β) (v ω).toFun
  let R (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
    Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ G s ω)
  have hHc : (fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
      Pairing.pairingHolderSeminormOn V (1 - β) (w ω).toFun) =ᵐ[μ] H := by
    filter_upwards [hup, hu] with ω hp hv
    let w' := (w ω).restrict hVI.isOpen hVU
    have hG (t : Option Bool) : (up t ω).grad =ᵐ[volumeMeasureOn V] (u t ω).grad :=
      (((hp.1 t).1).filter_mono (ae_mono (Measure.restrict_mono_set volume hVU))).trans (hv.1 t).1.symm
    have hg : w'.grad =ᵐ[volumeMeasureOn V] (v ω).grad := by
      change (up (some s) ω - up none ω).grad =ᵐ[volumeMeasureOn V] (u (some s) ω - u none ω).grad
      rw [H1Function.sub_grad, H1Function.sub_grad]
      exact (hG (some s)).sub (hG none)
    have hwC : ContinuousOn w'.toFun V := by
      change ContinuousOn (w ω).toFun V
      rw [H1Function.sub_toFun]
      exact ((hp.1 (some s)).2.sub (hp.1 none).2).mono hVU
    have hvC : ContinuousOn (v ω).toFun V := by
      rw [H1Function.sub_toFun]
      exact (hv.1 (some s)).2.sub (hv.1 none).2
    have heq := reinsertion_centered_values_eqOn hVI w' (v ω) hg hposV hwC hvC
    have heH := reinsertion_holder_congr heq (1 - β)
    rw [reinsertion_holder_centering, reinsertion_holder_centering] at heH
    exact congrArg (ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * ·) heH
  have hH' : MemLp H 6 μ := hHm.ae_eq hHc
  have hHn' := (eLpNorm_congr_ae hHc.symm).trans_le hHn
  let : IsProbabilityMeasure μ := Cellprob.cellprob_isProbabilityMeasure_regular P hP
  have hR₆ : MemLp R 6 μ := (hLv s).2.2.1.mono_exponent (by norm_num)
  have hRn : eLpNorm R 6 μ ≤ ENNReal.ofReal (CL * a) :=
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 6) (q := 10) (by norm_num)).trans ((hLv s).2.2.2.trans hCLb)
  have hLn := (hLp s).2.1.2.trans hCLb
  have hRHn := (hLp s).2.2.2.trans hCLb
  have hB (K : ℝ) (hK : 0 ≤ K) : ENNReal.ofReal K *
        (ENNReal.ofReal (Co * a) + ENNReal.ofReal (CL * a)) ≤ ENNReal.ofReal (K * (Co + CL) * a) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK]
    apply le_of_eq
    congr 1
    ring
  have hDb := hDn.trans ((mul_le_mul_right (add_le_add hOn hLn) _).trans (hB CE hCE))
  have hHb := hHn'.trans ((mul_le_mul_right (add_le_add hOn hRHn) _).trans (hB CH hCH))
  have hNb : eLpNorm N 6 μ ≤ ENNReal.ofReal (CH * (Co + CL) * a) + ENNReal.ofReal (CL * a) :=
    (eLpNorm_add_le (f := H) (g := R) (by norm_num)).trans (add_le_add hHb hRn)
  refine ⟨hDm, hH'.add hR₆, (add_le_add hDb hNb).trans ?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith only [ha]

end SpontaneousStochasticity.Reinsert
