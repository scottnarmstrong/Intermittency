module

public import SpontaneousStochasticity.Reinsert.Close.ParentLoad
public import SpontaneousStochasticity.Radial.PhysicalComparison
import SpontaneousStochasticity.Reinsert.Close.FirstLoadVersion
import SpontaneousStochasticity.Reinsert.Close.LoadObservables
import SpontaneousStochasticity.Reinsert.Close.FirstLoadSpatial
import SpontaneousStochasticity.Reinsert.Close.PhysicalLoadMoments
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.ShellDivergence
import SpontaneousStochasticity.Resolvent.Killed.Variational
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common first-order load data on the parent and child cubes -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On either readout cube, the actual centered load has a representative
continuous up to the boundary, in the same weak equation and with its
original probability moments. -/
theorem exists_reinsertion_parent_first_load (d : ℕ) (cstar : ℝ)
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
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 2 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let η := necasCubeMeasure z r
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let A : OmegaReg d γ → CoeffField d :=
      fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let K : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let B : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    ∃ (u : Option Bool → OmegaReg d γ → H1Function U)
      (G : Bool → OmegaReg d γ → Vec d → Vec d),
      let δ := fun (s : Bool) ω => u (some s) ω - u none ω
      let F₁ := fun (s : Bool) ω =>
        reinsertionFirstLoad U s (K ω) (B ω) (u (some s) ω).toFun (δ s ω).toFun
      let a : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
      (∀ᵐ ω ∂μ, (∀ s, Energy.isBlockPotentialOn e (F s) (T ω).1 (u s ω) ∧ ContinuousOn (u s ω).toFun U) ∧
        ∀ s : Bool, Set.EqOn (G s ω) (F₁ s ω) U ∧ ContinuousOn (G s ω) (closure U) ∧
          IsDivFormWeakSolutionOn (A ω) U (δ s ω) (G s ω) ∧
          MemLp (fun x => HilbertVec.ofVec (G s ω x)) 2 η ∧
          MemLp (cubeEuclideanWspKernel a FiniteLpExponent.two (G s ω)) 2 (η.prod (volume.restrict U))) ∧
      (∀ s, @AEMeasurable _ _ (borel _) _ (fun ω => (u s ω).toScalarL2) μ) ∧
      ∀ s : Bool,
        let N := reinsertionScaledLoadSeminorm m j z σ β ∘ G s
        let L (ω : OmegaReg d γ) := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
          eLpNorm (cubeEuclideanWspKernel a FiniteLpExponent.two (G s ω)) 2 (η.prod (volume.restrict U))
        let R (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
          Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ G s ω)
        (MemLp N 10 μ ∧ eLpNorm N 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ)) ∧
        (MemLp L 10 μ ∧ eLpNorm L 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ)) ∧
        (MemLp R 10 μ ∧ eLpNorm R 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ)) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨_, γ₀, _, hγ₀, h32, _, _, C, hC, HC⟩ :=
    exists_reinsertion_local_block_loads d cstar hd hcstar Creg hreg K1 cH henergy
  let q : Set.Ico (1 : ℝ) 24 := ⟨10, by norm_num⟩
  refine ⟨C q, γ₀, hC q, hγ₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he j hmj hj F hF adjoint r U η μ T A K B
  obtain ⟨u, hU, hUm, hN⟩ := HC γ hg hγ hr P hP ν m c1 h₀ hb e z he j hmj (by omega) F hF adjoint
  obtain ⟨v, hV, _, _⟩ := HC γ hg hγ hr P hP ν m c1 h₀ hb e z he (m + 3) (by omega) le_rfl F hF adjoint
  let Q := openCube z ((3 : ℝ) ^ (m + 3))
  let w (s : Bool) ω := u (some s) ω - u none ω
  let vδ (s : Bool) ω := v (some s) ω - v none ω
  let N := reinsertionScaledLoadSeminorm m j z σ β
  let f (s : Bool) ω := reinsertionFirstLoad U s (K ω) (B ω) (u (some s) ω).toFun (w s ω).toFun
  let G (s : Bool) ω := reinsertionFirstLoad U s (K ω) (B ω) (v (some s) ω).toFun (vδ s ω).toFun
  let a : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
  let k (s : Bool) ω := cubeEuclideanWspKernel a FiniteLpExponent.two (G s ω)
  let L (s : Bool) (ω : OmegaReg d γ) := (ENNReal.ofReal σ)⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ))) *
    eLpNorm (k s ω) 2 (η.prod (volume.restrict U))
  let R (s : Bool) (ω : OmegaReg d γ) := ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
    Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ G s ω)
  have hr' : 0 < r := by dsimp only [r]; positivity
  have hdom := Resolvent.killed_openCube_domain z r
  let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
  have hvol : (volume U).toReal ≠ 0 := by
    change (volume (openCube z r)).toReal ≠ 0
    rw [Classical.volume_openCube_side z hr', ENNReal.toReal_ofReal (by positivity)]
    exact pow_ne_zero _ hr'.ne'
  have hsub : closure U ⊆ Q := by
    change closure (openCube z ((3 : ℝ) ^ j)) ⊆ openCube z ((3 : ℝ) ^ (m + 3))
    rw [Classical.closure_openCube_eq_supClosedBall z (by positivity),
      Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hcompat : ∀ᵐ ω ∂μ, ∀ s : Bool, Set.EqOn (G s ω) (f s ω) U ∧ ContinuousOn (G s ω) (closure U) := by
    filter_upwards [hU, hV] with ω hu hv
    have H (s : Option Bool) : (u s ω).grad =ᵐ[volumeMeasureOn U] (v s ω).grad := by
      have hh := ((hv.1 s).1).filter_mono (ae_mono (Measure.restrict_mono_set volume (subset_closure.trans hsub)))
      exact ((hu.1 s).1).trans hh.symm
    intro s
    have hW : (w s ω).grad =ᵐ[volumeMeasureOn U] (vδ s ω).grad := by
      rw [H1Function.sub_grad, H1Function.sub_grad]
      exact (H (some s)).sub (H none)
    have hwu : ContinuousOn (w s ω).toFun U := by
      rw [H1Function.sub_toFun]
      exact (hu.1 (some s)).2.sub (hu.1 none).2
    have hwv : ContinuousOn (vδ s ω).toFun Q := by
      rw [H1Function.sub_toFun]
      exact (hv.1 (some s)).2.sub (hv.1 none).2
    obtain ⟨hF₁, hG₁⟩ := reinsertion_first_load_closed_version hdom hsub hvol
      (u (some s) ω) (w s ω) (v (some s) ω) (vδ s ω) (H (some s)) hW
      (hu.1 (some s)).2 hwu (hv.1 (some s)).2 hwv (K ω) (B ω)
      (reinsertion_finite_band_divergence_continuous (T ω).1 m (m + h₀))
      (reinsertion_finite_band_divergence_continuous (T ω).1 (m + h₀) (m + h)) s
    exact ⟨hF₁.symm, hG₁⟩
  have hN₀ (s : Bool) : MemLp (N ∘ f s) 10 μ ∧
      eLpNorm (N ∘ f s) 10 μ ≤ ENNReal.ofReal (C q * Real.sqrt γ) := by
    simpa only [q, ENNReal.ofReal_ofNat] using hN s q
  have H (s : Bool) :
      ((MemLp (N ∘ G s) 10 μ ∧ eLpNorm (N ∘ G s) 10 μ ≤ ENNReal.ofReal (C q * Real.sqrt γ)) ∧
       (MemLp (L s) 10 μ ∧ eLpNorm (L s) 10 μ ≤ ENNReal.ofReal (C q * Real.sqrt γ)) ∧
       (MemLp (R s) 10 μ ∧ eLpNorm (R s) 10 μ ≤ ENNReal.ofReal (C q * Real.sqrt γ))) ∧
      ∀ᵐ ω ∂μ, IsDivFormWeakSolutionOn (A ω) U (w s ω) (G s ω) ∧
        MemLp (fun x => HilbertVec.ofVec (G s ω x)) 2 η ∧
        MemLp (k s ω) 2 (η.prod (volume.restrict U)) := by
    let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
    let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
    have hwm : AEMeasurable (fun ω => (w s ω).toScalarL2) μ := by
      rw [show (fun ω => (w s ω).toScalarL2) = (fun ω => (u (some s) ω).toScalarL2) -
        (fun ω => (u none ω).toScalarL2) from funext fun ω => Homogenization.toScalarL2_sub _ _]
      exact ((hUm (some s)).1).sub (hUm none).1
    have huc := hU.mono fun ω hw => (hw.1 (some s)).2
    have hwc : ∀ᵐ ω ∂μ, ContinuousOn (w s ω).toFun U := by
      filter_upwards [hU] with ω hw
      rw [H1Function.sub_toFun]
      exact (hw.1 (some s)).2.sub (hw.1 none).2
    have hmap := reinsertion_regular_orientation_preserving P hP adjoint
    obtain ⟨g, hgM, hgEq⟩ := exists_reinsertion_first_load_version hdom.isOpen (Subtype.val ∘ T)
      hmap.measurable m h h₀ (u (some s)) (w s) (hUm (some s)).1 hwm huc hwc s
    have hEq : N ∘ f s =ᵐ[μ] N ∘ G s := by
      filter_upwards [hcompat, hU] with ω hω hW
      exact (reinsertion_closed_load_transfer m j z σ β (A ω) (w s ω) _ _
        (hω s).1.symm (hW.2 s)).2
    have hNG : MemLp (N ∘ G s) 10 μ := (hN₀ s).1.ae_eq hEq
    have hNGn : eLpNorm (N ∘ G s) 10 μ ≤ ENNReal.ofReal (C q * Real.sqrt γ) :=
      (eLpNorm_congr_ae hEq.symm).trans_le (hN₀ s).2
    have hef : ∀ᵐ ω ∂μ, Set.EqOn (g ω) (G s ω) U := by
      filter_upwards [hgEq, hcompat] with ω he' hω
      exact he'.1.trans (hω s).1.symm
    obtain ⟨⟨hL, hLn⟩, hKp⟩ := reinsertion_physical_fractional_load_moment (p := 10) (by norm_num)
      m j z σ β (effectiveDiffusivity P hP m ν).2 (G s) g hgM hef hNG
    have hR : AEMeasurable (R s) μ := by
      apply aemeasurable_const.mul
      apply reinsertion_load_holder_aemeasurable hdom.isOpen (1 - β)
        (G := fun ω => HilbertVec.ofVec ∘ g ω) ((HilbertVec.ofVecL d).continuous.measurable.comp hgM)
      filter_upwards [hef, hcompat] with ω hEq' hgc
      exact ⟨fun _ hx => congrArg HilbertVec.ofVec (hEq' hx),
        (HilbertVec.ofVecL d).continuous.comp_continuousOn ((hgc s).2.mono subset_closure)⟩
    have hRn : eLpNorm (R s) 10 μ ≤ eLpNorm (N ∘ G s) 10 μ := by
      refine eLpNorm_mono_enorm hR.aestronglyMeasurable fun ω => ?_
      dsimp only [R, N, Function.comp_apply, reinsertionScaledLoadSeminorm]
      rw [enorm_eq_self, enorm_eq_self, ENNReal.ofReal_mul
        (inv_nonneg.mpr (effectiveDiffusivity P hP m ν).2.le), mul_assoc]
      exact mul_le_mul_right (le_add_of_nonneg_right zero_le) _
    refine ⟨⟨⟨hNG, hNGn⟩, ⟨hL, hLn.trans hNGn⟩,
      memLp_iff.mpr (hRn.trans_lt hNG.eLpNorm_lt_top), hRn.trans hNGn⟩, ?_⟩
    filter_upwards [hKp, hcompat, hU] with ω hKw hω hW
    have heq : (fun x => HilbertVec.ofVec (f s ω x)) =ᵐ[η] fun x => HilbertVec.ofVec (G s ω x) := by
      have hm : ∀ᵐ x ∂η, x ∈ U := by
        rw [show η = necasCubeMeasure z r from rfl, necas_cube_measure_eq_restrict z hr']
        exact (Measure.ae_smul_measure_le _) (ae_restrict_mem hdom.isOpen.measurableSet)
      exact hm.mono fun _ hx => congrArg HilbertVec.ofVec ((hω s).1 hx).symm
    have hLp := (reinsertion_first_load_spatial_l2 z hr' (T ω).1 m h h₀ s (u (some s) ω) (w s ω)).2
    exact ⟨(reinsertion_closed_load_transfer m j z σ β (A ω) (w s ω) _ _
      (hω s).1.symm (hW.2 s)).1, hLp.ae_eq heq, hKw⟩
  refine ⟨u, G, ?_, fun s => (hUm s).1, fun s => (H s).1⟩
  filter_upwards [hU, hcompat, ae_all_iff.2 (fun s => (H s).2)] with ω hw hω hG
  exact ⟨hw.1, fun s => ⟨(hω s).1, (hω s).2, hG s⟩⟩

end SpontaneousStochasticity.Reinsert
