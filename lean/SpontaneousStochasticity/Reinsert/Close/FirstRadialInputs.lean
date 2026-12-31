module

public import SpontaneousStochasticity.Reinsert.Close.LocalInputs
public import SpontaneousStochasticity.Radial.PhysicalComparison
import SpontaneousStochasticity.Reinsert.Close.RegularFirstBudget
import SpontaneousStochasticity.Reinsert.Close.FirstLoadVersion
import SpontaneousStochasticity.Reinsert.Close.FirstLoadSpatial
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Homogenization.Sobolev.MatchedPair.Core

/-! # The complete local data for the first radial comparisons -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff CoarseObservables
open Algsuperdiff.Section4.Support
open scoped ENNReal

/-- On each of the two comparison cubes, both signed corrections admit
the same local realizations for the cutoff equation, the spatial load
regularity, and the order-ten radial budget in sections/05-contraction.tex:331. -/
theorem exists_reinsertion_first_radial_inputs (d : ℕ) (cstar : ℝ)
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
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), j = m + 1 ∨ j = m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ sign, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ sign ω 0) e (F sign)) →
    ∀ adjoint : Bool,
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let A : OmegaReg d γ → CoeffField d :=
      fun ω => coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    let K : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h₀)
    let B : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h₀) (m + h)
    let a := fun ω => coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
      (cutoffSampleOfOmegaReg hg (translateOmegaReg z (T ω))) (originCube d j)
    ∃ u : Option Bool → OmegaReg d γ → H1Function U,
      let w := fun (reverse : Bool) ω => u (some reverse) ω - u none ω
      let g := fun reverse ω => reinsertionFirstLoad U reverse (K ω) (B ω)
        (u (some reverse) ω).toFun (w reverse ω).toFun
      let b := fun reverse ω => radialPhysicalBudget z j (a ω) ν.1 σ (w reverse ω) (g reverse ω)
      (∀ᵐ ω ∂μ, (∀ sign, Energy.isBlockPotentialOn e (F sign) (T ω).1 (u sign ω)) ∧
        ∀ reverse, MemVectorL2 U (g reverse ω) ∧
          MemLp (fun x => HilbertVec.ofVec (g reverse ω x)) 2 (necasCubeMeasure z r) ∧
          MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩
            FiniteLpExponent.two (g reverse ω)) 2 ((necasCubeMeasure z r).prod (volume.restrict U)) ∧
          IsDivFormWeakSolutionOn (A ω) U (w reverse ω) (g reverse ω)) ∧
      (∀ sign, @AEMeasurable _ _ (borel _) _ (fun ω => (u sign ω).toScalarL2) μ) ∧
      ∀ reverse, MemLp (b reverse) 10 μ ∧ eLpNorm (b reverse) 10 μ ≤ ENNReal.ofReal (C * Real.sqrt γ) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨Cm, g₁, hCm, hg₁, h32, HB⟩ :=
    exists_reinsertion_regular_first_radial_budget d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨Cp, g₂, _, hg₂, _, _, _, C, hC, HP⟩ :=
    exists_reinsertion_local_block_loads d cstar hd hcstar Creg hreg K1 cH henergy
  let p : Set.Ico (1 : ℝ) 24 := ⟨40 / 3, by norm_num⟩
  have hp := hC p
  refine ⟨Cm * (1 + C p), min g₁ g₂, by positivity, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ e z he j hj F hF adjoint r U μ T A K B a
  have hmj : m + 1 ≤ j := by omega
  have hjm : j ≤ m + 3 := by omega
  obtain ⟨u, hU, hV, hN⟩ := HP γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb
    e z he j hmj hjm F hF adjoint
  let w (reverse : Bool) (ω : OmegaReg d γ) := u (some reverse) ω - u none ω
  let g (reverse : Bool) (ω : OmegaReg d γ) := reinsertionFirstLoad U reverse (K ω) (B ω)
    (u (some reverse) ω).toFun (w reverse ω).toFun
  let b (reverse : Bool) (ω : OmegaReg d γ) := radialPhysicalBudget z j (a ω) ν.1 σ (w reverse ω) (g reverse ω)
  have hmap := reinsertion_regular_orientation_preserving P hP adjoint
  have hdom := Resolvent.killed_openCube_domain z r
  let : IsFiniteMeasure (volumeMeasureOn U) := hdom.isFiniteMeasure_restrict_volume
  have H (reverse : Bool) : (MemLp (b reverse) 10 μ ∧
      eLpNorm (b reverse) 10 μ ≤ ENNReal.ofReal (Cm * (1 + C p) * Real.sqrt γ)) ∧
      ∀ᵐ ω ∂μ, MemLp (cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩
        FiniteLpExponent.two (g reverse ω)) 2 ((necasCubeMeasure z r).prod (volume.restrict U)) := by
    have hu := (hV (some reverse)).1
    have hv := (hV none).1
    let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
    let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
    have hw : AEMeasurable (fun ω => (w reverse ω).toScalarL2) μ := by
      rw [show (fun ω => (w reverse ω).toScalarL2) =
        (fun ω => (u (some reverse) ω).toScalarL2) - (fun ω => (u none ω).toScalarL2) from
          funext fun ω => Homogenization.toScalarL2_sub _ _]
      exact hu.sub hv
    have huc := hU.mono fun ω hw => (hw.1 (some reverse)).2
    have hwc : ∀ᵐ ω ∂μ, ContinuousOn (w reverse ω).toFun U := by
      filter_upwards [hU] with ω hω
      change ContinuousOn (u (some reverse) ω - u none ω).toFun U
      rw [H1Function.sub_toFun]
      exact (hω.1 (some reverse)).2.sub (hω.1 none).2
    obtain ⟨G, hG, heG⟩ := exists_reinsertion_first_load_version hdom.isOpen (Subtype.val ∘ T)
      hmap.measurable m h h₀ (u (some reverse)) (w reverse) hu hw huc hwc reverse
    have hUV : ∀ᵐ ω ∂μ, Energy.isBlockPotentialOn e (F (some reverse)) (T ω).1
        (u (some reverse) ω) ∧ Energy.isBlockPotentialOn e (F none) (T ω).1 (u none ω) :=
      hU.mono fun ω hw => ⟨(hw.1 (some reverse)).1, (hw.1 none).1⟩
    obtain ⟨hNm, hNb⟩ := hN reverse p
    exact HB γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he j hj
      reverse adjoint (F (some reverse)) (F none) (hF _) (hF none) _ _ hUV G hG
      (heG.mono fun _ h => h.1) (C p) hp.le hNm hNb
  have hfrac := ae_all_iff.2 (fun reverse => (H reverse).2)
  refine ⟨u, ?_, fun sign => (hV sign).1, fun reverse => (H reverse).1⟩
  filter_upwards [hU, hfrac] with ω hw hf
  refine ⟨fun sign => (hw.1 sign).1, fun reverse => ?_⟩
  obtain ⟨h₂, h₂'⟩ := reinsertion_first_load_spatial_l2 z (by positivity)
    (T ω).1 m h h₀ reverse (u (some reverse) ω) (w reverse ω)
  exact ⟨h₂, h₂', hf reverse, hw.2 reverse⟩

end SpontaneousStochasticity.Reinsert
