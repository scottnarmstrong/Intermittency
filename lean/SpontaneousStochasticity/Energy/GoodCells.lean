module

public import SpontaneousStochasticity.Energy.LocalCarrier
public import SpontaneousStochasticity.Interfaces.Energygood
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Shell.Restrictions

/-! # The common good event and its signed local potentials -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support Grad Interfaces.Energy Interfaces.Energygood Interfaces.Compare
open scoped ENNReal

/-- On one full-measure event, the same potential realizes the local
equation and both good-event estimates on the four concentric cubes.
The inputs are `e.block.event`, `e.block.local`, `l.block.good`(i), and `e.block.osc`. -/
theorem block_good_cells_cond (h_event : blockEventStmt) (h_local : blockLocalStmt)
    (h_goodI : blockGoodIStmt) (h_osc : blockOscStmt)
    (d : ℕ) [NeZero d] :
    ∃ η₀ L C : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < L ∧ 0 < C ∧
      ∀ {γ cstar : ℝ}, 0 < γ → γ ≤ 1 / 32 →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν 1 m c1 h0 →
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
      let h := Blocks.blockWidth c1 γ
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let B := Blocks.normalizedUpperBlock P hP ν m h h0
      let a := fun ω x adjoint => comparisonOrient adjoint (ν.1 • (1 : Mat d) + Blocks.retainedShellSum m ∅ ∅ ω x)
      let a0 := fun ω x adjoint => comparisonOrient adjoint (ν.1 • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x)
      let Qstar := openCube (0 : Vec d) ((3 : ℝ) ^ (m + 3))
      let good := blockGoodEvent P hP ν m h h0
        (comparisonRadius (CoarseObservables.cutoffABKModel P hP ν).shellPrefix.dimension) η
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ F : Bool → ShellGradientL2 P,
      (∀ adjoint, IsShellStationaryGradient P (fun ω => a0 ω 0 adjoint) e (F adjoint)) →
      MeasurableSet good ∧
      (∀ᵐ ω ∂P.toMeasure, ∀ adjoint, ∃ u : Vec d → ℝ,
        ∀ (k : ℤ), m ≤ k → k ≤ m + h →
        let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
        ∃ w : H1Function Q, w.toFun = u ∧ w.grad = blockGradientRealization e (F adjoint) ω ∧
          IsDivFormWeakSolutionOn (fun x => a0 ω x adjoint) Q w 0) ∧
      (∀ᵐ ω ∂P.toMeasure, ω ∈ good → ω ∈ OmegaReg d γ ∧
        ∀ adjoint : Bool, ∃ u : Vec d → ℝ, ∀ k : ℤ, m ≤ k → k ≤ m + 3 →
          let Q := openCube (0 : Vec d) ((3 : ℝ) ^ k)
          let D := blockNormalizedEnergy ν σ Qstar (blockGradientRealization e (F adjoint) ω)
          let κ := blockLocalSkew m ω
          let A := Interfaces.Blocksetup.blockCenteredCoeffFamily ν 0 κ.1 κ.2 adjoint
          (∀ x ∈ Q, κ.1 x = Blocks.retainedShellSum m ∅ ∅ ω x) ∧
          blockLocalDefect ν σ m k adjoint ω ≤ 2 * η ∧
          σ⁻¹ * LambdaSq (originCube d k) (1 / 32) (.finite 2) A +
            σ * (lambdaSq (originCube d k) (1 / 32) (.finite 2) A)⁻¹ ≤ L ∧
          ∃ w : H1Function Q, w.toFun = u ∧ w.grad = blockGradientRealization e (F adjoint) ω ∧
          let g := blockLocalLoad σ k adjoint (B ω) w.toFun
          IsDivFormWeakSolutionOn (fun x => a ω x adjoint) Q w g ∧
          ENNReal.ofReal ((3 : ℝ) ^ (-k) * normalizedL2On Q
              (fun x => w x - volumeAverage Q w.toFun)) ≤ ENNReal.ofReal (C * D) ∧
          ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ ((3 / 8 : ℝ) * (k : ℝ))) *
            Interfaces.Blocksetup.blockFractionalSeminorm 0 k g ≤ ENNReal.ofReal (C * η * D)) := by
  obtain ⟨ηi, L, hηi, hηi₁, hL, Hi⟩ := h_goodI d
  obtain ⟨ηo, C, hηo, _, hC, Ho⟩ := h_osc d
  refine ⟨min ηi ηo, L, C, lt_min hηi hηo, (min_le_left _ _).trans hηi₁, hL, hC, ?_⟩
  intro γ cstar hγ hγ32 P hP ν m c1 h0 hact η hη htol h σ B a a0 Qstar good e he F hF
  have hh : 4 ≤ h := hact.2.2.2.1
  have hh₀ : 1 ≤ h0 := hact.2.2.2.2.1
  have hh₄ : 4 * h0 ≤ h := hact.2.2.2.2.2
  have hκ := Composite.composite_band_isStationarySkewField hP m (m + h0) (m + h)
    (by omega) (by omega) false
  have hp := block_signed_potentials hP hκ ν e F hF
  have hη₁ : η ≤ 1 := (htol.trans (min_le_left _ _)).trans hηi₁
  obtain ⟨hMeas, hE⟩ := h_event d γ cstar hγ hγ32 P hP ν m c1 h0 hact η hη hη₁
  have hmg : MeasurableSet good :=
    Shell.restrictionSigma_le_ambient (Set.Iic (m + h)) Qstar _ hMeas
  refine ⟨hmg, ?_, ?_⟩
  · filter_upwards [hp] with ω hw adjoint
    obtain ⟨u, hu⟩ := hw adjoint
    exact ⟨u, fun k _ _ => hu 0 k⟩
  have h_loc := h_local d γ cstar hγ hγ32 P hP ν m c1 h0 hact e he F hF
  have h_i := Hi γ cstar hγ hγ32 P hP ν m c1 h0 hact η hη (htol.trans (min_le_left _ _))
  have h_osc' := Ho γ cstar hγ hγ32 P hP ν m c1 h0 hact η hη (htol.trans (min_le_right _ _)) e he F hF
  filter_upwards [hp, h_loc, h_i, h_osc'] with ω hpot hloc hi ho hgood
  refine ⟨hloc.1, ?_⟩
  intro adjoint
  obtain ⟨u, hu⟩ := hpot adjoint
  refine ⟨u, ?_⟩
  intro k hk hk' Q D κ A
  have hsub : Q ⊆ Qstar := by
    change openCube (0 : Vec d) _ ⊆ openCube 0 _
    rw [Classical.openCube_eq_supBall 0 (by positivity), Classical.openCube_eq_supBall 0 (by positivity)]
    exact Metric.ball_subset_ball
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hk') (by norm_num))
  obtain ⟨hdef, hEll⟩ := hi hgood k hk hk'
  have hd : blockLocalDefect ν σ m k adjoint ω ≤ 2 * η := by
    cases adjoint
    · exact (le_max_left _ _).trans hdef
    · exact (le_max_right _ _).trans hdef
  obtain ⟨w, hw, hwg, _⟩ := hu 0 k
  have hwp : isBlockPotentialOn e (F adjoint) ω w :=
    ae_of_all _ (congrFun hwg)
  have hwl := hloc.2 adjoint k hk hk' w hwp
  obtain ⟨ho', hload⟩ := ho hgood adjoint k hk hk' w hwp
  refine ⟨fun x hx => hE ω hloc.1 x (hsub hx), hd, hEll adjoint, w, hw, hwg, ?_⟩
  exact ⟨hwl, (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0∞) ≤ _)).trans ho', hload⟩

end SpontaneousStochasticity.Energy
