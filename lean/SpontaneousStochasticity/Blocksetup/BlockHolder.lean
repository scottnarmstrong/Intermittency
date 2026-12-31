module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Fixed
public import SpontaneousStochasticity.Interfaces.Perturb
import SpontaneousStochasticity.Blocksetup.BlockBands
import SpontaneousStochasticity.Blocksetup.BlockEllipticityMoments
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Blocksetup.ContractionEnergy
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Blocksetup.CutoffEllipticity
import SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import SpontaneousStochasticity.Blocksetup.PerturbationGauge
import SpontaneousStochasticity.Blocksetup.PotentialEstimate
import SpontaneousStochasticity.Blocksetup.PotentialMeasurability
import SpontaneousStochasticity.Blocks.CenterTails
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.Section24.Sensitivity.Provider.LambdaUnconditional.CubeScaling

/-! # The order-24 local Hölder norm of a block potential -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream
open Algsuperdiff.Section4.Support Homogenization Homogenization.Book.Ch02 MeasureTheory
open Interfaces Interfaces.Blocksetup Interfaces.Perturb
open scoped ENNReal Matrix.Norms.Elementwise

private theorem blocksetup_orient_eq {d : ℕ} (adjoint : Bool) (ν : ℝ)
    (k : Mat d) (hk : k.transpose = -k) :
    Compare.comparisonOrient adjoint (ν • (1 : Mat d) + k) =
      ν • (1 : Mat d) + (if adjoint then -k else k) := by
  cases adjoint <;> simp [Compare.comparisonOrient, Matrix.transpose_add, Matrix.transpose_smul, hk]

private theorem blocksetup_orient_stationary {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {m h h₀ : ℤ} (ha : 0 ≤ h₀) (hb : h₀ ≤ h) {κ : ShellSequence d → Vec d → Mat d}
    (hκ : κ ∈ Energy.blockSkewChoices d m h h₀) (adjoint : Bool) :
    Blocks.IsStationarySkewField P (fun ω x => if adjoint then -κ ω x else κ ω x)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
  have H : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) false
    · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h) (by omega) (by omega) true
  cases adjoint
  · exact H
  · exact Grad.stationarySkewField_neg H

private theorem blocksetup_orient_inverse {d : ℕ} [NeZero d] (ν : {v : ℝ // 0 < v})
    (s : ℝ) (z : Vec d) (j : ℤ) (k k' : C(Vec d, Mat d))
    (hk : ∀ x, (k x).transpose = -k x) (hk' : ∀ x, (k' x).transpose = -k' x)
    (adjoint : Bool) (he : ∀ x, k' x = if adjoint then -k x else k x) :
    blockInverseEllipticity j s (blockCenteredCoeffFamily ν z k' hk' false) =
    blockInverseEllipticity j s (blockCenteredCoeffFamily ν z k hk adjoint) := by
  apply congrArg (fun x : ℝ => s * x⁻¹)
  apply lambdaSq_eq_ofAEEq
  intro Q
  apply Filter.Eventually.of_forall
  intro x
  rw [block_centeredCoeff_apply, he]
  cases adjoint
  · rw [block_centeredCoeff_apply]
    rfl
  · change ν.1 • (1 : Mat d) + -k (x + z) = ν.1 • (1 : Mat d) + (k (x + z)).transpose
    rw [hk]

private theorem blocksetup_ae_energy_eq {d : ℕ} {Q : Set (Vec d)} (ν s : ℝ)
    {f g : Vec d → Vec d} (he : f =ᵐ[volume.restrict Q] g) :
    Energy.blockNormalizedEnergy ν s Q f = Energy.blockNormalizedEnergy ν s Q g := by
  unfold Common.blockNormalizedEnergy normalizedL2On volumeAverage
  have hint : (∫ x in Q, ‖HilbertVec.ofVec (f x)‖ ^ 2) =
      ∫ x in Q, ‖HilbertVec.ofVec (g x)‖ ^ 2 :=
    integral_congr_ae (he.mono fun x hx => congrArg (fun v => ‖HilbertVec.ofVec v‖ ^ 2) hx)
  rw [hint]

private theorem blocksetup_recover_harmonic_potential {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {k : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : Blocks.IsStationarySkewField P k ρ)
    (ν : {v : ℝ // 0 < v}) (m : ℤ) (e z : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hF : Grad.IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F) :
    let Q := openCube z ((3 : ℝ) ^ (m + 2))
    ∃ u : ShellSequence d → H1Function Q,
      @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2) ∧
      ∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω) ∧
        IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + k ω x) Q (u ω) 0 := by
  intro Q
  have hdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  have hmeas : Measurable (Function.uncurry (fun ω x =>
      HilbertVec.ofVec (Energy.blockGradientRealization e F ω x))) := by
    have hgF := Grad.measurable_shellRealization (Lp.stronglyMeasurable F).measurable
    have H := measurable_const (a := HilbertVec.ofVec e) |>.add hgF
    convert H using 1
    funext p
    obtain ⟨ω, x⟩ := p
    change HilbertVec.ofVec (e + (Grad.shellRealization F ω x).toVec) =
      HilbertVec.ofVec e + Grad.shellRealization F ω x
    exact ((HilbertVec.ofVecL d).map_add _ _).trans
      (congrArg (HilbertVec.ofVec e + ·) (HilbertVec.ofVec_toVec _))
  obtain ⟨u, huL, hu⟩ := exists_blocksetup_measurable_potential hdom hmeas
  refine ⟨u, huL, ?_⟩
  filter_upwards [blocksetup_ae_harmonic_potential hP hk ν e F hF] with ω hω
  obtain ⟨⟨w, hw⟩, hweak⟩ := hω z (m + 2)
  exact ⟨hu ω w hw, hweak _ (hu ω w hw)⟩

private theorem blocksetup_parent_oscillation_moment {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {m : ℤ} {ν s CO CL K : ℝ}
    {Q : Set (Vec d)} [IsFiniteMeasure (volumeMeasureOn Q)]
    (u : ShellSequence d → H1Function Q)
    (e : Vec d) (F : Lp (HilbertVec d) 2 P.toMeasure)
    (hCO : 0 < CO) (hCL : 0 ≤ CL) (L : ShellSequence d → ℝ)
    (hL0 : ∀ ω, 0 ≤ L ω) (hL : eLpNorm L 32 P.toMeasure ≤ ENNReal.ofReal CL)
    (huL : @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2))
    (huu : ∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω))
    (hcoarse : ∀ᵐ ω ∂P.toMeasure,
      (3 : ℝ) ^ (-(m + 2)) * Classical.normalizedCubeOscillation Q (u ω).toFun ≤
        CO * Real.sqrt (L ω) * Energy.blockNormalizedEnergy ν s Q (u ω).grad)
    (hD : eLpNorm (fun ω => Energy.blockNormalizedEnergy ν s Q (Energy.blockGradientRealization e F ω))
      64 P.toMeasure ≤ ENNReal.ofReal K) :
    let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun
    eLpNorm O 32 P.toMeasure ≤ ENNReal.ofReal (9 * CO * (Real.sqrt CL * K)) := by
  intro O
  let D := fun ω => Energy.blockNormalizedEnergy ν s Q (Energy.blockGradientRealization e F ω)
  have hLD := blocksetup_coarse_oscillation_moment hCL hL0 hL hD
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  let : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have hOm : Measurable O := by
    unfold O
    simp_rw [blocksetup_oscillation_eq_norm]
    exact measurable_const.mul (measurable_const.mul
      (subAverageValueCLM.continuous.norm.measurable.comp huL))
  have hbnd : ∀ᵐ ω ∂P.toMeasure, ‖O ω‖ ≤ (9 * CO) * (Real.sqrt (L ω) * D ω) := by
    filter_upwards [huu, hcoarse] with ω hω hh
    have hpow : (3 : ℝ) ^ (-m) = 9 * (3 : ℝ) ^ (-(m + 2)) := by
      rw [show -m = 2 + -(m + 2) by omega, zpow_add₀ (by norm_num)]
      norm_num
    unfold O Classical.normalizedCubeOscillation
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (normalizedL2On_nonneg Q _))]
    rw [hpow, mul_assoc]
    have hd' := blocksetup_ae_energy_eq ν s hω
    rw [hd'] at hh
    simpa only [Classical.normalizedCubeOscillation, D, mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 9)
  refine (eLpNorm_mono_ae_real hOm.aestronglyMeasurable hbnd).trans ?_
  change eLpNorm ((9 * CO) • (fun ω => Real.sqrt (L ω) * D ω)) 32 P.toMeasure ≤ _
  have hC : 0 ≤ 9 * CO := by positivity
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hC, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hLD _

/-- Depends on e.perturbed.holder, `p.skew.perturbation` (depth tail) and `p.fixed.cutoff`(i). The
order-24 estimate uses the order-32 oscillation and order-96 perturbation multiplier from
sections/05-contraction.tex:87–97. -/
theorem blockHolderStmt_cond (h_perturb : perturbedHolderStmt)
    (h_depth : skewPerturbationDepthTailStmt) (h_fixed : Fixed.fixedCutoffIStmt) : blockHolderStmt := by
  intro d cstar hd hcstar
  let : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two hd)⟩
  dsimp only
  intro Creg hreg K1 cH henergy
  obtain ⟨gP, CP, hgP, _, _, hCP, HP⟩ := h_perturb d cstar hcstar Creg hreg
  obtain ⟨gY, CY, hgY, _, _, hCY, HY⟩ := h_depth d cstar hcstar Creg hreg
  obtain ⟨gE, hgE, _, _, _, HE⟩ := contractionEnergyStmt_cond d cstar hd hcstar K1 cH henergy Creg hreg
  obtain ⟨gL, hgL, _, _, _, HL⟩ :=
    blockHolderEllipticityStmt_cond h_fixed d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨CL, hCL, HL⟩ := HL 32 (by norm_num)
  obtain ⟨gH, hgH, _, HH⟩ := blocksetup_band_lipschitz_moment d cstar hcstar
  let pH := 2 * max 1 (192 * CP)
  let pY := max 192 pH
  have hpH : 1 ≤ pH := by dsimp [pH]; linarith only [le_max_left (1 : ℝ) (192 * CP)]
  have hpY : 1 ≤ pY := (by norm_num : (1 : ℝ) ≤ 192).trans (le_max_left _ _)
  obtain ⟨CH, hCH, HH⟩ := HH pH hpH
  obtain ⟨CO, hCO, HO⟩ := exists_blocksetup_coarse_oscillation d
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := henergy.2.2.1.trans_le (le_max_left _ _)
  let M := CP * ((1 + CY * CH) ^ CP * CY)
  let N := 9 * CO * (Real.sqrt CL * K)
  have hM : 0 < M := by dsimp [M]; positivity
  have hN : 0 < N := by dsimp [N]; positivity
  let g := min gP (min gY (min gE (min gL (min gH ((4 * pY) ^ (-(2 : ℤ)))))))
  have hg : 0 < g := by dsimp [g]; positivity
  obtain ⟨_, _, _, _, _, hRegOne, _⟩ := hreg
  obtain ⟨g₀, hg₀, h₀g, h32, hreg₀, h8⟩ := exists_contractionRegime_threshold hRegOne hg
  refine ⟨(1 + M) * N, g₀, by positivity, hg₀, h32, hreg₀, h8, ?_⟩
  intro γ hγ₀ hγ P hP ν m c1 h₀ hb κ hκ adjoint e z he F hF
  let h := Blocks.blockWidth c1 γ
  let β := Creg * Real.sqrt γ
  let U := openCube z ((3 : ℝ) ^ (m + 1))
  let Q := openCube z ((3 : ℝ) ^ (m + 2))
  have hγg : γ ≤ g := hγ₀.trans h₀g
  have hthresholds : γ ≤ gP ∧ γ ≤ gY ∧ γ ≤ gE ∧ γ ≤ gL ∧ γ ≤ gH ∧
      γ ≤ (4 * pY) ^ (-(2 : ℤ)) := by
    simpa only [g, le_min_iff] using hγg
  obtain ⟨hgP', hgY', hgE', hgL', hgH', hgYpow⟩ := hthresholds
  have hh : 4 ≤ h := hb.2.2.2.1
  have hh₀ : 1 ≤ h₀ := hb.2.2.2.2.1
  have hh₀h : 4 * h₀ ≤ h := hb.2.2.2.2.2
  have hcK : cH⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hc1 : c1 ≤ 1 := hb.2.2.1.trans
    ((by simpa only [inv_inv] using (inv_le_inv₀ hK (inv_pos.mpr henergy.1)).2 hcK :
      K⁻¹ ≤ cH).trans henergy.2.1)
  have hhWidth : (h : ℝ) ≤ γ⁻¹ := (Blocks.blockWidth_scale_bounds hγ.1
    (hγ₀.trans (h32.trans (by norm_num))) hc1 h₀ hh₀).1
  let s := effectiveDiffusivity P hP m ν
  let k := fun ω x => if adjoint then -κ ω x else κ ω x
  let hk := blocksetup_orient_stationary hP (by omega : 0 ≤ h₀) (by omega : h₀ ≤ h) hκ adjoint
  have hκskew (ω : ShellSequence d) (x : Vec d) : (κ ω x).transpose = -κ ω x := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    rcases hκ with rfl | rfl | rfl <;> apply Blocks.retainedShellSum_skew
  have hF' : Grad.IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F := by
    simpa only [blocksetup_orient_eq adjoint ν.1 _ (hκskew _ _), k] using hF
  have hdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 2))
  let : IsFiniteMeasure (volumeMeasureOn Q) := hdom.isFiniteMeasure_restrict_volume
  obtain ⟨u, huL, huu⟩ := blocksetup_recover_harmonic_potential hP hk ν m e z F hF'
  let L := fun ω => blockInverseEllipticity (m + 2) s (blockCenteredCoeffFamily ν z
    ⟨k ω, hk.2.1 ω⟩ (hk.2.2.1 ω) false)
  have hL0 (ω : ShellSequence d) : 0 ≤ L ω := mul_nonneg s.2.le
    (inv_nonneg.mpr (lambdaSq_nonneg _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])))
  have hL : eLpNorm L 32 P.toMeasure ≤ ENNReal.ofReal CL := by
    have HL' := HL γ hgL' hγ P hP ν m c1 h₀ hb z (m + 2) (by omega)
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    obtain ⟨o, f, ho, hkf⟩ : ∃ o f : Finset ℤ,
        ((o = Finset.Ioc m (m + h₀) ∧ f = ∅) ∨ (o = ∅ ∧ f = ∅) ∨
          (o = ∅ ∧ f = Finset.Ioc m (m + h₀))) ∧
        ∀ ω x, κ ω x = Blocks.retainedShellSum (m + h) o f ω x := by
      rcases hκ with rfl | rfl | rfl
      · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, fun _ _ => rfl⟩
      · exact ⟨_, _, Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ _ => rfl⟩
      · exact ⟨_, _, Or.inr (Or.inr ⟨rfl, rfl⟩), fun _ _ => rfl⟩
    have He := HL' (m + h) o f (Or.inr (Or.inl ⟨rfl, by omega, ho⟩)) adjoint
    have hLe : L = fun ω => blockInverseEllipticity (m + 2) s
        (blockCenteredCoeffFamily ν z (Blocks.retainedShellSum (m + h) o f ω)
          (Blocks.retainedShellSum_skew (m + h) o f ω) adjoint) := by
      funext ω
      apply blocksetup_orient_inverse ν s z (m + 2) _ _ _ _ adjoint
      intro x
      change (if adjoint then -κ ω x else κ ω x) = _
      rw [hkf ω x]
    rw [hLe]
    simpa only [ENNReal.ofReal_ofNat] using He.2
  let D := fun ω => Energy.blockNormalizedEnergy ν s Q (Energy.blockGradientRealization e F ω)
  have hD : eLpNorm D 64 P.toMeasure ≤ ENNReal.ofReal K := by
    have H := (HE γ hgE' hγ P hP ν m c1 h₀ hb κ hκ adjoint e he z (↑(m + 2 : ℤ))
      (by push_cast; linarith) (by exact_mod_cast (show m + 2 ≤ m + h by omega)) F hF).2
    simpa only [Real.rpow_intCast] using H
  let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation Q (u ω).toFun
  have hcoarse : ∀ᵐ ω ∂P.toMeasure, (3 : ℝ) ^ (-(m + 2)) *
      Classical.normalizedCubeOscillation Q (u ω).toFun ≤
        CO * Real.sqrt (L ω) * Energy.blockNormalizedEnergy ν s Q (u ω).grad := by
    filter_upwards [huu] with ω hw
    exact HO (m + 2) z ν s ⟨k ω, hk.2.1 ω⟩ (hk.2.2.1 ω) (u ω) hw.2
  have hO : eLpNorm O 32 P.toMeasure ≤ ENNReal.ofReal N :=
    blocksetup_parent_oscillation_moment u e F hCO hCL.le L hL0 hL huL
      (huu.mono fun _ hw => hw.1) hcoarse hD
  obtain ⟨a, T, ha, hah₀, hT, hband⟩ := exists_blocksetup_band hP hγ.1 m h h₀
    (by omega) (by omega) hκ
  let f := fun ω => shellIncrement (T ω) (m + a) (m + h)
  let f' := fun ω => if adjoint then ShellField.negate (f ω) else f ω
  let H₀ := fun ω => Blocks.blockDerivativeLipschitzSize (m + 2) z (Blocks.normalizedUpperBlock P hP ν m h a ω)
  let H := H₀ ∘ T
  have hH0 (ω : ShellSequence d) : 0 ≤ H ω := Blocks.blockDerivativeLipschitzSize_nonneg _ _ _
  have hH : eLpNorm H (ENNReal.ofReal pH) P.toMeasure ≤ ENNReal.ofReal CH := by
    rw [eLpNorm_comp_measurePreserving
      (Blocks.normalizedUpperBlock_derivativeLipschitzSize_measurable P hP ν m h a (m + 2) z).aestronglyMeasurable hT]
    exact HH γ hγ.1 hgH' P hP ν m a h (m + 2) ha (by omega) hhWidth (by omega) z
  have hHg (ω : ShellSequence d) : 0 ≤ skewPerturbationDerivativeSize m Q s (f' ω) ∧
      skewPerturbationDerivativeSize m Q s (f' ω) ≤ H ω := by
    have hgauge := blocksetup_skewPerturbationGauge_le (f' ω) z (show m ≤ m + 2 by omega) s.2
    refine ⟨hgauge.1, hgauge.2.trans_eq ?_⟩
    dsimp only [H, H₀, Function.comp_apply]
    rw [Blocks.normalizedUpperBlock_eq_shellField]
    cases adjoint
    · rfl
    · exact blocksetup_band_lipschitz_negate _ _ _ (f ω)
  let Z₀ := fun ω => (3 : ℝ) ^ (β * ((skewPerturbationDepth hP ν Creg m ω).toNat : ℝ))
  let Z := Z₀ ∘ ShellField.translateSequence z
  have hZ0 (ω : ShellSequence d) : 0 ≤ Z ω := by dsimp [Z, Z₀]; positivity
  obtain ⟨_, _, _, hZ₀⟩ := HY γ hγ.1 hgY' P hP m ν
  have hZ : eLpNorm Z (ENNReal.ofReal pY) P.toMeasure ≤ ENNReal.ofReal CY := by
    have hbZ : eLpNorm Z₀ (ENNReal.ofReal pY) P.toMeasure ≤ ENNReal.ofReal CY :=
      hZ₀ pY hpY hgYpow
    have hmZ := (memLp_iff.mpr (hbZ.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
    rw [eLpNorm_comp_measurePreserving hmZ (Shell.measurePreserving_translate hP z)]
    exact hbZ
  let J := fun ω => CP * (1 + Z ω * H ω) ^ CP * Z ω
  have hJ0 (ω : ShellSequence d) : 0 ≤ J ω := by
    exact mul_nonneg (mul_nonneg hCP.le (Real.rpow_nonneg
      (add_nonneg zero_le_one (mul_nonneg (hZ0 ω) (hH0 ω))) CP)) (hZ0 ω)
  have hJ : eLpNorm J 96 P.toMeasure ≤ ENNReal.ofReal M :=
    blocksetup_holder_prefactor_moment hCP hCY.le hCH.le hZ0 hH0 hZ hH
  have hβ : 0 < 1 - β := by
    dsimp only [β]
    linarith only [hγ.2.2.1, hγ.1]
  have het : ∀ᵐ ω ∂P.toMeasure, ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict U] (u ω).toFun ∧
      ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) * Pairing.pairingHolderSeminormOn U (1 - β) v ≤
        ENNReal.ofReal (J ω) * ENNReal.ofReal (O ω) := by
    filter_upwards [HP γ hγ.1 hgP' P hP m ν z, huu, hband] with ω hp hw hf
    let g : Vec d → Vec d := 0
    have hg : ContinuousOn g (closure Q) := continuous_const.continuousOn
    have hg0 (V : Set (Vec d)) : Pairing.pairingHolderSeminormOn V (1 - β) (HilbertVec.ofVec ∘ g) = 0 := by
      simp [Pairing.pairingHolderSeminormOn, g]
    have hfe (x : Vec d) : f' ω x = if adjoint then -f ω x else f ω x := by
      cases adjoint
      · rfl
      · exact ShellField.negate_apply (f ω) x
    have hskew (x : Vec d) : (f' ω x).transpose = -f' ω x := by
      rw [hfe]
      cases adjoint
      · exact (f ω).skew x
      · change (-f ω x).transpose = -(-f ω x)
        rw [Matrix.transpose_neg]
        exact congrArg Neg.neg ((f ω).skew x)
    have hcont : ContDiffOn ℝ 1 (f' ω : Vec d → Mat d) (closure Q) :=
      ((f' ω).contDiff_two.of_le (by norm_num)).contDiffOn
    have hLips := blocksetup_shell_derivative_lipschitz (f' ω) z ((3 : ℝ) ^ (m + 2)) (by positivity)
    have hcoef (x : Vec d) : ν.1 • (1 : Mat d) + k ω x =
        ν.1 • (1 : Mat d) + (if !adjoint then (1 : ℝ) else -1) •
          Blocks.retainedShellSum m ∅ ∅ ω x + f' ω x := by
      rw [← blocksetup_orient_eq adjoint ν.1 (κ ω x) (hκskew ω x), hf x]
      rw [hfe]
      exact blocksetup_comparisonOrient_add adjoint ν.1 (Blocks.retainedShellSum m ∅ ∅ ω x)
        (f ω x) (Blocks.retainedShellSum_skew m ∅ ∅ ω x) ((f ω).skew x)
    have hweak := hw.2
    change IsDivFormWeakSolutionOn (fun x => ν.1 • (1 : Mat d) + k ω x) Q (u ω) g at hweak
    rw [funext hcoef] at hweak
    obtain ⟨v, hve, hvb⟩ := hp.2.2 (!adjoint) (f' ω) g (u ω) hcont hLips
      (fun x _ => hskew x) hg (by rw [hg0]; exact ENNReal.zero_lt_top) hweak
    refine ⟨v, hve, hvb.trans ?_⟩
    rw [hg0, mul_zero, add_zero]
    refine mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    change CP * (1 + Z ω * skewPerturbationDerivativeSize m Q s (f' ω)) ^ CP * Z ω ≤ J ω
    have hbase : 1 + Z ω * skewPerturbationDerivativeSize m Q s (f' ω) ≤ 1 + Z ω * H ω :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hHg ω).2 (hZ0 ω))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (add_nonneg zero_le_one (mul_nonneg (hZ0 ω) (hHg ω).1)) hbase hCP.le) hCP.le) (hZ0 ω)
  have hUdom := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 1))
  have hUQ : U ⊆ Q := by
    change openCube z ((3 : ℝ) ^ (m + 1)) ⊆ openCube z ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall z (by positivity), Classical.openCube_eq_supBall z (by positivity)]
    exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))
  obtain ⟨w, hw, hN⟩ := exists_blocksetup_holder_representative hUQ hUdom.isOpen hβ
    (show 0 < (3 : ℝ) ^ (-β * (m : ℝ)) by positivity) (show 0 ≤ (3 : ℝ) ^ (-m) by positivity)
    hM.le u J hJ0 hJ huL hO het
  refine ⟨w, ?_, hN⟩
  filter_upwards [hw, huu] with ω hω huω
  change (w ω).grad =ᵐ[volume.restrict Q] Energy.blockGradientRealization e F ω
  rw [hω]
  exact huω.1

end SpontaneousStochasticity.Blocksetup
