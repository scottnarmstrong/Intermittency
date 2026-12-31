module

public import SpontaneousStochasticity.Reinsert.Close.FirstOrder
import SpontaneousStochasticity.Reinsert.Pair.PairNormReadout
import SpontaneousStochasticity.Reinsert.Close.FirstReadoutMoments
import SpontaneousStochasticity.Reinsert.Close.Centering
import SpontaneousStochasticity.Reinsert.Close.HolderClosure
import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Bilinear.LoadContinuity
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section5.Support.SolutionScaling

/-! # Closed-window representatives for the signed correction pair norms -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Gauge
open Algsuperdiff.Section3.Cutoff Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_signed_centered_load_ae {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpenBoundedConvexDomain V) (hvol : (volume V).toReal ≠ 0)
    (u v u' v' : H1Function V) (hu : u.grad =ᵐ[volumeMeasureOn V] u'.grad)
    (hv : v.grad =ᵐ[volumeMeasureOn V] v'.grad) (K B : CoeffField d) (s : Bool) :
    reinsertionFirstLoad V s K B u.toFun v.toFun =ᵐ[volumeMeasureOn V]
      reinsertionFirstLoad V s K B u'.toFun v'.toFun := by
  filter_upwards [reinsertion_centered_values_ae_eq hV u u' hu hvol,
    reinsertion_centered_values_ae_eq hV v v' hv hvol] with x hx hy
  cases s <;> simp only [reinsertionFirstLoad, reinsertionCenteredLoad, Bool.false_eq_true,
    ite_false, ite_true, Pi.add_apply, Pi.neg_apply, hx, hy]

private theorem reinsertion_pair_norm_parts_finite {d : ℕ} {V : Set (Vec d)}
    (m : ℤ) (β σ : ℝ) (hσ : 0 < σ) {w : Vec d → ℝ} {F : Vec d → Vec d}
    (hN : Pairing.holderPairNorm m β σ V w F < ∞) :
    Pairing.pairingHolderSeminormOn V (1 - β) w < ∞ ∧
      Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ F) < ∞ := by
  have H (a : ℝ) (ha : 0 < a) {b : ℝ≥0∞}
      (hb : ENNReal.ofReal a * b < ∞) : b < ∞ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr ha)] at hb
    exact (lt_irrefl ∞) hb
  exact ⟨H _ (by positivity) (lt_of_le_of_lt (le_add_of_nonneg_right zero_le) hN),
    H _ (by positivity) (lt_of_le_of_lt (le_add_of_nonneg_left zero_le) hN)⟩

private theorem reinsertion_signed_pair_norm_transport {d : ℕ} {V : Set (Vec d)}
    (hV : IsOpenBoundedConvexDomain V) (hvol : (volume V).toReal ≠ 0)
    (m : ℤ) (β σ : ℝ) (hσ : 0 < σ) (hβ : β < 1)
    (w w' : H1Function V) (hgrad : w.grad =ᵐ[volumeMeasureOn V] w'.grad)
    (F G : Vec d → Vec d) (hFG : F =ᵐ[volumeMeasureOn V] G)
    (hw' : ContinuousOn w'.toFun (closure V)) (hG : ContinuousOn G (closure V))
    (hN : Pairing.holderPairNorm m β σ V w.toFun F < ∞) :
    Pairing.holderPairNorm m β σ V w.toFun F = Pairing.holderPairNorm m β σ V w'.toFun G := by
  obtain ⟨hwn, hFn⟩ := reinsertion_pair_norm_parts_finite m β σ hσ hN
  have hwC := SpontaneousStochasticity.Blocksetup.blocksetup_continuousOn_of_holder (sub_pos.mpr hβ) hwn
  have hFC := SpontaneousStochasticity.Bilinear.bilinear_continuousOn_of_finite_holder (sub_pos.mpr hβ) hFn
  have hFc : ContinuousOn F V := by
    have H := (HilbertVec.continuousLinearEquivVec d).continuous.comp_continuousOn hFC
    change ContinuousOn (fun x => (HilbertVec.ofVec (F x)).toVec) V at H
    simpa only [HilbertVec.toVec_ofVec] using H
  have he (i : Fin d) : Set.EqOn (fun x => F x i) (fun x => G x i) V :=
    Algsuperdiff.Section5.Support.eqOn_of_ae_eq_of_continuousOn hV.isOpen
      (hFG.fun_comp fun w => w i) ((continuous_apply i).comp_continuousOn hFc)
      ((continuous_apply i).comp_continuousOn (hG.mono subset_closure))
  have hEq : Set.EqOn (HilbertVec.ofVec ∘ F) (HilbertVec.ofVec ∘ G) V := by
    intro x hx
    apply congrArg HilbertVec.ofVec
    funext i
    exact he i hx
  rw [Pairing.holderPairNorm, Pairing.holderPairNorm, reinsertion_holder_congr hEq,
    reinsertion_same_gradient_holder hV hvol w w' hgrad hwC (hw'.mono subset_closure)]

/-- The order-six signed correction pair norm may be evaluated with
closed-window continuous representatives of both the potential and its
centered load, while keeping the same cutoff weak equation. -/
theorem exists_reinsertion_signed_pair_norm (d : ℕ) (cstar : ℝ)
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
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint s : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let V := openCube z ((3 : ℝ) ^ (m + 1))
    let a (ω : OmegaReg d γ) := coefficientCutoff ν.1 m (cutoffSampleOfOmegaReg hg (T ω))
    ∃ (w : OmegaReg d γ → H1Function V) (G : OmegaReg d γ → Vec d → Vec d),
      let N (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (w ω).toFun (G ω)
      (∀ᵐ ω ∂μ, ((w ω).grad =ᵐ[volumeMeasureOn V] fun x =>
          (shellRealization (F (some s)) (T ω).1 x).toVec -
          (shellRealization (F none) (T ω).1 x).toVec) ∧
        ContinuousOn (w ω).toFun (closure V) ∧ ContinuousOn (G ω) (closure V) ∧
        IsDivFormWeakSolutionOn (a ω) V (w ω) (G ω)) ∧
      MemLp N 6 μ ∧ eLpNorm N 6 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, g₁, hC, hg₁, h32, H⟩ :=
    exists_reinsertion_first_order_bound d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨_, g₂, _, hg₂, _, HP⟩ :=
    exists_reinsertion_parent_first_load d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h σ β e z he F hF adjoint s μ T V a
  obtain ⟨u, G, hu, hN⟩ := H γ hg (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e z he F hF adjoint
  obtain ⟨v, L, hv, _, _⟩ := HP γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e z he
    (m + 1) le_rfl (by omega) F hF adjoint
  obtain ⟨p, _, hp, _, _⟩ := HP γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb e z he
    (m + 2) (by omega) le_rfl F hF adjoint
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  have hV := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hsub : closure V ⊆ U := by
    change closure (openCube z ((3 : ℝ) ^ (m + 1))) ⊆ openCube z ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity),
      closure_ball _ (by positivity : (3 : ℝ) ^ (m + 1) / 2 ≠ 0)]
    exact Metric.closedBall_subset_ball (div_lt_div_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  have hVU : V ⊆ U := subset_closure.trans hsub
  let w (ω : OmegaReg d γ) := ((p (some s) ω - p none ω).restrict hV.isOpen hVU)
  let δ (ω : OmegaReg d γ) := u (some s) ω - u none ω
  let δ' (ω : OmegaReg d γ) := v (some s) ω - v none ω
  let k (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T ω).1 m (m + h₀)
  let b (ω : OmegaReg d γ) : CoeffField d := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
  let N (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (δ ω).toFun (G s ω)
  let N' (ω : OmegaReg d γ) := Pairing.holderPairNorm m β σ V (w ω).toFun (L s ω)
  have hw : ∀ᵐ ω ∂μ, ((w ω).grad =ᵐ[volumeMeasureOn V] fun x =>
        (shellRealization (F (some s)) (T ω).1 x).toVec -
        (shellRealization (F none) (T ω).1 x).toVec) ∧
      ContinuousOn (w ω).toFun (closure V) ∧ ContinuousOn (L s ω) (closure V) ∧
      IsDivFormWeakSolutionOn (a ω) V (w ω) (L s ω) := by
    filter_upwards [hp, hv] with ω hpω hvω
    have H := reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1
      (p (some s) ω) (p none ω) (hpω.1 (some s)).1 (hpω.1 none).1
    have H' := reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1
      (v (some s) ω) (v none ω) (hvω.1 (some s)).1 (hvω.1 none).1
    have hwg : (w ω).grad =ᵐ[volumeMeasureOn V] _ :=
      H.filter_mono (ae_mono (Measure.restrict_mono_set volume hVU))
    have hg' := H'.trans hwg.symm
    have hWeak : IsDivFormWeakSolutionOn (a ω) V (w ω) (L s ω) := by
      intro φ
      have hh := (hvω.2 s).2.2.1 φ
      change ∫ x in V, vecDot (matVecMul (a ω x) ((δ' ω).grad x)) (φ.toH1Function.grad x) =
        -(∫ x in V, vecDot (L s ω x) (φ.toH1Function.grad x)) at hh
      change ∫ x in V, vecDot (matVecMul (a ω x) ((w ω).grad x)) (φ.toH1Function.grad x) =
        -(∫ x in V, vecDot (L s ω x) (φ.toH1Function.grad x))
      rw [← hh]
      exact integral_congr_ae (hg'.symm.mono fun x hx =>
        congrArg (fun y => vecDot (matVecMul (a ω x) y) (φ.toH1Function.grad x)) hx)
    refine ⟨hwg, ?_, (hvω.2 s).2.1, hWeak⟩
    change ContinuousOn ((p (some s) ω - p none ω).toFun) (closure V)
    rw [H1Function.sub_toFun]
    exact (((hpω.1 (some s)).2).sub ((hpω.1 none).2)).mono hsub
  have hvol : (volume V).toReal ≠ 0 := by
    change (volume (openCube z ((3 : ℝ) ^ (m + 1)))).toReal ≠ 0
    rw [Classical.volume_openCube_side z (by positivity), ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hβ : β < 1 := by linarith only [hr.2.2.1, hg]
  have hσ := (effectiveDiffusivity P hP m ν).2
  have hNp : MemLp N 6 μ := (hN s).2.1
  have hNe : N =ᵐ[μ] N' := by
    filter_upwards [hu, hv, hw, reinsertion_readout_ae_finite (by norm_num) (by norm_num) hNp]
      with ω huω hvω hwω hfin
    have hδ := reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1
      (u (some s) ω) (u none ω) (huω.1 (some s)) (huω.1 none)
    have hδ' := reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1
      (v (some s) ω) (v none ω) (hvω.1 (some s)).1 (hvω.1 none).1
    have hg : (u (some s) ω).grad =ᵐ[volumeMeasureOn V] (v (some s) ω).grad :=
      (huω.1 (some s)).trans (hvω.1 (some s)).1.symm
    have hF := reinsertion_signed_centered_load_ae hV hvol (u (some s) ω) (δ ω)
      (v (some s) ω) (δ' ω) hg (hδ.trans hδ'.symm) (k ω) (b ω) s
    have hFG : G s ω =ᵐ[volumeMeasureOn V] L s ω := by
      filter_upwards [ae_restrict_mem hV.isOpen.measurableSet, hF] with x hx hxe
      exact ((huω.2 s) hx).trans (hxe.trans (((hvω.2 s).1 hx).symm))
    exact reinsertion_signed_pair_norm_transport hV hvol m β σ hσ hβ (δ ω) (w ω)
      (hδ.trans hwω.1.symm) (G s ω) (L s ω) hFG hwω.2.1 hwω.2.2.1 hfin
  exact ⟨w, L s, hw, hNp.ae_eq hNe, (eLpNorm_congr_ae hNe.symm).trans_le
    ((le_add_of_nonneg_left zero_le).trans (hN s).2.2)⟩

end SpontaneousStochasticity.Reinsert
