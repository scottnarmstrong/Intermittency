module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import Algsuperdiff.Section4.Support.Dirichlet
import SpontaneousStochasticity.Reinsert.Close.HolderCoverMoment
import SpontaneousStochasticity.Blocksetup.BlockHolder
import SpontaneousStochasticity.Blocksetup.BlockHarmonic
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Perturb.InterfaceProof
import SpontaneousStochasticity.Fixed.Membership

/-! # Enlarged-cube Hölder moments for the signed block potentials -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Algsuperdiff.Section4.Support
open scoped ENNReal

private theorem reinsertion_holder_orientation {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    {m h h₀ : ℤ} (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h) (ν : ℝ)
    {κ : ShellSequence d → Vec d → Mat d} (hκ : κ ∈ Energy.blockSkewChoices d m h h₀)
    (adjoint : Bool) :
    let k := fun ω x => if adjoint then -κ ω x else κ ω x
    Blocks.IsStationarySkewField P k (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) ∧
      ∀ ω x, Compare.comparisonOrient adjoint (ν • (1 : Mat d) + κ ω x) = ν • (1 : Mat d) + k ω x := by
  intro k
  have H : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
    simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
        (by omega) (by omega) false
    · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP (m + h)
    · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
        (by omega) (by omega) true
  cases adjoint
  · exact ⟨H, fun _ _ => rfl⟩
  · refine ⟨stationarySkewField_neg H, fun ω x => ?_⟩
    change (ν • (1 : Mat d) + κ ω x).transpose = ν • (1 : Mat d) + -κ ω x
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, H.2.2.1]

private theorem reinsertion_block_gradient_measurable {d : ℕ}
    {P : ProbabilityMeasure (ShellSequence d)} (e : Vec d) (F : ShellGradientL2 P) :
    Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (Energy.blockGradientRealization e F ω x))) := by
  have h := (measurable_const (a := HilbertVec.ofVec e)).add
    (measurable_shellRealization (Lp.stronglyMeasurable F).measurable)
  convert h using 1
  funext p
  change HilbertVec.ofVec (e + (shellRealization F p.1 p.2).toVec) =
    HilbertVec.ofVec e + shellRealization F p.1 p.2
  exact ((HilbertVec.ofVecL d).map_add _ _).trans
    (congrArg (HilbertVec.ofVec e + ·) (HilbertVec.ofVec_toVec _))

private theorem reinsertion_holder_cover_local_moment {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ≥0∞} (hN : AEMeasurable N μ) {C : ℝ}
    (hC : (∫⁻ ω, (N ω) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) ≤ ENNReal.ofReal C) :
    MemLp N 24 μ ∧ eLpNorm N 24 μ ≤ ENNReal.ofReal C := by
  have hn : eLpNorm N 24 μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hN.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, enorm_eq_self, show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast] using hC
  exact ⟨memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top), hn⟩

/-- Each signed block potential in either orientation has its normalized
order-24 Hölder moment on all cubes of scales m+1 through m+3, as used
in sections/05-contraction.tex:321. -/
theorem exists_reinsertion_block_holder_cover (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
    ∀ γ : ℝ, γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d γ cstar P →
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let β := Creg * Real.sqrt γ
    ∀ κ ∈ Energy.blockSkewChoices d m h h₀,
    ∀ (adjoint : Bool) (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 3 →
    ∀ F : ShellGradientL2 P,
      IsShellStationaryGradient P
        (fun ω => Compare.comparisonOrient adjoint ((ν : ℝ) • (1 : Mat d) + κ ω 0)) e F →
    let U := openCube z ((3 : ℝ) ^ j)
    ∃ u : ShellSequence d → H1Function U,
      @AEMeasurable _ _ (borel _) _ (fun ω => (u ω).toScalarL2) P.toMeasure ∧
      (∀ᵐ ω ∂P.toMeasure, Energy.isBlockPotentialOn e F ω (u ω) ∧ ContinuousOn (u ω).toFun U ∧
        IsDivFormWeakSolutionOn (fun x => Compare.comparisonOrient adjoint
          ((ν : ℝ) • (1 : Mat d) + κ ω x)) U (u ω) 0) ∧
      let N := fun ω => ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (u ω).toFun
      MemLp N 24 P.toMeasure ∧ eLpNorm N 24 P.toMeasure ≤ ENNReal.ofReal C := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, γ₀, hC, hγ₀, h32, hα₀, h8, H⟩ :=
    SpontaneousStochasticity.Blocksetup.blockHolderStmt_cond Perturb.perturbedHolderStmt_holds
      Perturb.skewPerturbationDepthTailStmt_holds Fixed.fixedCutoffIStmt_holds
      d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨S, HS⟩ := exists_reinsertion_holder_cover_moment d 24 (by norm_num) (by norm_num)
  let K := 36 * ((S.card : ℝ) + 1) * C
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, γ₀, hK, hγ₀, h32, hα₀, h8, ?_⟩
  intro γ hγ hγreg P hP ν m c1 h₀ hb h β κ hκ adjoint e z he j hmj hjm F hF U
  have hh₀ := hb.2.2.2.2.1
  have hh₀h := hb.2.2.2.2.2
  have ⟨hstat, hsign⟩ := reinsertion_holder_orientation hP (by omega : 0 ≤ h₀)
    (by change 4 * h₀ ≤ h at hh₀h; omega : h₀ ≤ h) ν.1 hκ adjoint
  let k := fun ω x => if adjoint then -κ ω x else κ ω x
  have hF' : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + k ω 0) e F := by
    simpa only [hsign] using hF
  have Hharm := SpontaneousStochasticity.Blocksetup.blocksetup_ae_harmonic_potential hP hstat ν e F hF'
  let r : ℝ := (3 : ℝ) ^ (m + 1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 < (3 : ℝ) ^ j := by positivity
  have hRr : (3 : ℝ) ^ j ≤ 9 * r := by
    calc
      _ ≤ (3 : ℝ) ^ (m + 3) := zpow_le_zpow_right₀ (by norm_num) hjm
      _ = _ := by
        rw [show m + 3 = 2 + (m + 1) by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
        norm_num [r]
  have hβ : β ≤ 1 / 4 := by
    dsimp only [β]
    linarith only [hγreg.1, hγreg.2.2.1]
  have hpot := Hharm.mono fun ω hw ℓ => (hw z ℓ).1
  obtain ⟨u, huL, hu, hN, hN'⟩ := HS z r ((3 : ℝ) ^ j) hr hR hRr
    (1 - β) ((3 : ℝ) ^ (-β * (m : ℝ))) (by linarith only [hβ]) (by positivity)
    (ENNReal.ofReal C) (Energy.blockGradientRealization e F) (reinsertion_block_gradient_measurable e F)
    hpot (fun a => by
      obtain ⟨v, hvg, hmom, hnorm⟩ :=
        H γ hγ hγreg P hP ν m c1 h₀ hb κ hκ adjoint e (z + r • a.1) he F hF
      let Q := openCube (z + r • a.1) ((3 : ℝ) ^ (m + 2))
      let V := openCube (z + r • a.1) r
      have hVQ : V ⊆ Q := by
        rw [show V = Metric.ball _ (r / 2) from Classical.openCube_eq_supBall _ hr,
          show Q = Metric.ball _ (((3 : ℝ) ^ (m + 2)) / 2) from
            Classical.openCube_eq_supBall _ (by positivity)]
        exact Metric.ball_subset_ball (div_le_div_of_nonneg_right
          (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (by omega)) (by norm_num))
      have hV : IsOpen V := (Resolvent.killed_openCube_domain _ r).isOpen
      have hl := reinsertion_holder_cover_local_moment hmom hnorm
      refine ⟨fun ω => (v ω).restrict hV hVQ, _, hl.1, hl.2, ?_⟩
      filter_upwards [hvg] with ω hw
      exact ⟨hw.filter_mono (ae_mono (Measure.restrict_mono_set volume hVQ)), le_self_add⟩)
  refine ⟨u, huL, ?_, hN, hN'.trans ?_⟩
  · filter_upwards [hu, Hharm] with ω hw hω
    exact ⟨hw.1, hw.2, by simpa only [hsign] using (hω z j).2 (u ω) hw.1⟩
  · dsimp only [K]
    have hc' : (0 : ℝ) ≤ (S.card : ℝ) + 1 := add_nonneg (Nat.cast_nonneg _) zero_le_one
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hc'),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    gcongr
    exact le_self_add

end SpontaneousStochasticity.Reinsert
