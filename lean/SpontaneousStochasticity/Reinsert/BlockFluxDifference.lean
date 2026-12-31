module

public import SpontaneousStochasticity.Composite.NeutralGradients
public import SpontaneousStochasticity.Blocks.Fields
public import SpontaneousStochasticity.Grad.CutoffConductivity
import SpontaneousStochasticity.Reinsert.CrossFlux
import SpontaneousStochasticity.Reinsert.NeutralCancellation
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Grad.AnnealedAdjoint
import SpontaneousStochasticity.Fixed.Membership
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli
import Mathlib.Tactic.Abel
import Homogenization.Ambient.BlockMatrix

/-! # The diffusivity difference before introducing the spatial test -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Interfaces.Fixed
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open scoped ENNReal InnerProductSpace

/-- Identify the diffusivity difference with the lower skew increment applied
to the forward correction and tested against the neutral adjoint gradient.
This is the stationary part of sections/05-contraction.tex:354–358. -/
theorem reinsertion_block_flux_difference (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
      (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ), 0 < c1 → c1 ≤ 1 →
      let h := blockWidth c1 γ
      ∀ (_hh : 4 ≤ h) (h₀ : ℤ) (hh₀ : 1 ≤ h₀) (hsmall : 4 * h₀ ≤ h),
      let κ := fun (ω : ShellSequence d) x => retainedShellSum (m + h) ∅ ∅ ω x
      let k := fun (ω : ShellSequence d) x =>
        retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω x
      let hκ := Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
        (by omega) (by omega) false
      ∀ (e : Vec d), vecNormSq e = 1 →
      ∀ (F F₀ Ft : ShellGradientL2 P),
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F₀ →
        IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + -k ω 0) e Ft →
        let G (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
        let V (ω : ShellSequence d) := HilbertVec.ofVec e + Ft ω
        MemLp (shellSkewFlux ν κ G) 2 P.toMeasure →
        MemLp (shellSkewFlux ν (fun ω x => -k ω x) V) 2 P.toMeasure →
        let f (ω : ShellSequence d) := vecDot (matVecMul (finiteShellIncrement ω m (m + h₀) 0)
          (F ω - F₀ ω).toVec) (V ω).toVec
        Integrable f P.toMeasure ∧
        (effectiveDiffusivity P hP (m + h) ν : ℝ) -
          shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) = ∫ ω, f ω ∂P.toMeasure := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨A, c, α, B, γ₀, Cp, nδ, hA, hdef, hg₀, hg₀', hfixed⟩ :=
    Fixed.fixedCutoffIStmt_holds d cstar hcstar
  refine ⟨γ₀, hg₀, hg₀', ?_⟩
  intro γ hg hg' P hP ν m c1 hc1 hc1' h hh h₀ hh₀ hh₀₄ κ k hκ e he F F₀ Ft hF hF₀ hFt G V hJ hJt f
  have ha : m ≤ m + h₀ := by omega
  have hb : m + h₀ ≤ m + h := by omega
  let hfull := retainedShellSum_cutoff_isStationarySkewField hP (m + h)
  let ht := stationarySkewField_neg hκ
  let I : Set ℤ := {j | j ≤ m ∨ m + h₀ < j ∧ j ≤ m + h}
  let S : {s : MeasurableSpace (ShellSequence d) // s ≤ MeasurableSpace.pi} :=
    ⟨shellIndexSigma I, shellIndexSigma_le_borel I⟩
  have hclass : isFixedCutoffField γ m (m + h) (fun ω x => -k ω x) S := by
    refine ⟨true, Or.inr ⟨c1, hc1, hc1', hh, rfl, h₀, hh₀, hh₀₄, Or.inl ⟨rfl, ?_⟩⟩⟩
    funext ω x
    exact (neg_one_smul ℝ (k ω x)).symm
  have hfixed' := hfixed γ hg hg' P hP ν m (m + h) (fun ω x => -k ω x) S hclass
  obtain ⟨_, _, hmean, _⟩ := hfixed'.2 ht e he Ft hFt
  have hmean' : shellStationaryMeanFlux P ν (fun ω x => -k ω x) e Ft =
      shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ) • HilbertVec.ofVec e := by
    rw [← shellSkewCoeffLaw_neg_eq (ν : ℝ) hκ]
    have hpoint (ω : ShellSequence d) :
        HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + -k ω 0) (V ω).toVec) =
          shellSkewFlux ν (fun ω x => -k ω x) V ω := by
      rw [← shellSkewFlux_toVec ν (fun ω x => -k ω x) V ω, HilbertVec.ofVec_toVec]
    change (∫ ω, HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + -k ω 0) (V ω).toVec)
        ∂P.toMeasure) = _ at hmean
    simp_rw [hpoint] at hmean
    exact hmean
  have hfullmean := retainedCutoff_stationary_meanFlux hP (m + h) ν e F hF
  have hcross := reinsertion_stationary_cross_flux hP hfull hκ ν.1 e F Ft hF hFt hJ hJt
  let a (ω : ShellSequence d) := vecDot (matVecMul (κ ω 0 - k ω 0) (G ω).toVec) (V ω).toVec
  have hcross' : Integrable a P.toMeasure ∧
      ⟪shellStationaryMeanFlux P ν κ e F, HilbertVec.ofVec e⟫_ℝ -
        ⟪shellStationaryMeanFlux P ν (fun ω x => -k ω x) e Ft, HilbertVec.ofVec e⟫_ℝ =
      ∫ ω, a ω ∂P.toMeasure := hcross
  have he' : ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ = 1 := by
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    exact he
  rw [hfullmean, hmean', real_inner_smul_left, real_inner_smul_left, he', mul_one, mul_one]
    at hcross'
  obtain ⟨N, Nt, hN, hNt, hcancel⟩ := reinsertion_neutral_cancellation hP m h h₀ (by omega) (by omega) ν e
  have htEq : (fun ω => (ν.1 • (1 : Mat d) + k ω 0).transpose) =
      fun ω => ν.1 • (1 : Mat d) + -k ω 0 := by
    funext ω
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      show (k ω 0).transpose = -k ω 0 from hκ.2.2.1 ω 0]
  have hN₀ := shell_stationary_gradient_unique hP hκ ν.1 ν.2 e hN hF₀
  have hNt₀ := shell_stationary_gradient_unique hP ht ν.1 ν.2 e (htEq ▸ hNt) hFt
  subst N
  subst Nt
  let a₀ (ω : ShellSequence d) := vecDot
    (matVecMul (finiteShellIncrement ω m (m + h₀) 0) (HilbertVec.ofVec e + F₀ ω).toVec) (V ω).toVec
  have hc : Integrable a₀ P.toMeasure ∧ (∫ ω, a₀ ω ∂P.toMeasure) = 0 := hcancel
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).2 (Model.omegaReg_measure_eq_one P hP)
  have heq : (fun ω => a ω - a₀ ω) =ᵐ[P.toMeasure] f := by
    filter_upwards [hreg] with ω hω
    let j : OmegaReg d γ := ⟨ω, hω⟩
    have H := retainedShellSum_band_eq hg j m (m + h₀) (m + h) hb false 0
    simp only [Bool.false_eq_true, ite_false, one_smul] at H
    rw [← retainedShellSum_eq_abk_cutoff hg j] at H
    have hdiff : κ ω 0 - k ω 0 = finiteShellIncrement ω m (m + h₀) 0 := by
      change retainedShellSum (m + h) ∅ ∅ ω 0 -
        retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω 0 = _
      rw [H, sub_sub_cancel]
    have hsub : (G ω).toVec - (HilbertVec.ofVec e + F₀ ω).toVec = (F ω - F₀ ω).toVec := by
      change (HilbertVec.continuousLinearEquivVec d) (G ω) -
        (HilbertVec.continuousLinearEquivVec d) (HilbertVec.ofVec e + F₀ ω) =
        (HilbertVec.continuousLinearEquivVec d) (F ω - F₀ ω)
      rw [← map_sub]
      congr 1
      dsimp only [G]
      abel
    dsimp only [a, a₀, f, Pi.sub_apply]
    rw [hdiff, ← hsub]
    simp only [sub_eq_add_neg, matVecMul_add, matVecMul_neg, vecDot_add_left, vecDot_neg_left]
  refine ⟨(hcross'.1.sub hc.1).congr heq, ?_⟩
  rw [← integral_congr_ae heq, integral_sub hcross'.1 hc.1, hc.2, sub_zero]
  exact hcross'.2

end SpontaneousStochasticity.Reinsert
