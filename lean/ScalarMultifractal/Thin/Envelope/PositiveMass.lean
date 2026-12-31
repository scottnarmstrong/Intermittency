module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Equipartition.EnergyMean
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Frozen.dissipation_eq_sigmaBar_mul_vecDot_energyTensor
import LagrangianIntermittency.Frozen.dissipation_equipartition
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Trees.Viscosity

/-! # Positive mass (Proposition 9.13, first step)

Source: `sections/09-thin.tex:165`. Lemma 4.2 of *Lagrangian intermittency* bounds the mean of
`|ξ·𝕐^ν_{A_*} ξ - 1|`, uniformly in the viscosity. Fatou's lemma along a sequence of viscosities passes the
bound to `ν = 0`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

open Thin.Block Thin.Trees in
/-- `μ_ξ(A_*) = 0` has probability at most `1/8`. -/
private theorem exists_measure_zero_mass_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        M.P.toMeasure {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0} ≤ ENNReal.ofReal (1 / 8) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := LagrangianIntermittency.dissipation_equipartition d hd cstar hcstar 2 le_rfl
    (1 / 8) (by norm_num)
  obtain ⟨γ2, h2, H2⟩ := exists_viscosity_sequence d hd cstar hcstar
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot μ hμ ξ ↦ ?_⟩
  obtain ⟨ν, -, hν⟩ := H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ
  have hsub : cube (0 : Vec d) (-2) ⊆ cube 0 0 := cube_sub_two_subset 0 0
  let S (i : ℕ) (ω : ℤ → ShellField d) : ℝ := ⨆ y : cellIndex d ((0 : ℤ) - (2 : ℕ)) 0,
    |LagrangianIntermittency.dissipation (withNu M (ν i)) 0
      (cube (latticePt ((0 : ℤ) - (2 : ℕ)) y) ((0 : ℤ) - (2 : ℕ))) ξ.1 ω / sigmaBar (withNu M (ν i)) 0 - 1|
  have hS (i : ℕ) := H1 γ hγ (hle.trans (min_le_left _ _)) (withNu M (ν i)) hM hrot 0 ξ.1 ξ.2
  have hle1 (i : ℕ) (ω : ℤ → ShellField d) :
      |cellEnergy (withNu M (ν i)) (fun _ : Unit ↦ ξ.1) (cube 0 (-2)) ω - 1| ≤ S i ω := by
    have hfin : Finite (cellIndex d ((0 : ℤ) - (2 : ℕ)) 0) := finite_cellIndex d _ _
    have hs : sigmaBar (withNu M (ν i)) 0 ≠ 0 := (Annealed.sigmaBar (withNu M (ν i)) 0).2.ne'
    refine le_of_eq_of_le ?_ (le_ciSup (Set.finite_range _).bddAbove
      ⟨0, AnomalousScaling.Proof.recurrence_zero_mem_cellIndex d _ _⟩)
    dsimp only
    rw [TwoLevel.latticePt_zero, show (0 : ℤ) - (2 : ℕ) = -2 by norm_num,
      LagrangianIntermittency.dissipation_eq_sigmaBar_mul_vecDot_energyTensor _ 0 0 (-2) hsub,
      mul_div_cancel_left₀ _ hs, cellEnergy, quadForm,
      Fintype.sum_unique]
  have hm : MeasurableSet {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0} :=
    Pressure.Energy.measurable_energyCellMass hμ.2.1 (some ξ) (measurableSet_cube _ _)
      (measurableSet_singleton 0)
  rw [← lintegral_indicator_one hm]
  calc _ ≤ ∫⁻ ω, liminf (fun i ↦ ENNReal.ofReal (S i ω)) atTop ∂M.P.toMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hν] with ω hω
        by_cases h0 : ω ∈ {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0}
        · rw [Set.indicator_of_mem h0, Pi.one_apply]
          have h3 := hω Unit (fun _ ↦ ξ.1) (-2) 0 (by rwa [TwoLevel.latticePt_zero])
          rw [TwoLevel.latticePt_zero] at h3
          have h4 : quadForm (fun _ : Unit ↦ ξ.1) ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
              μ ω (cube 0 (-2))) ≤ 0 := by
            have h5 : vecDot ξ.1 (matVecMul (μ ω (cube 0 (-2))) ξ.1) ≤ 0 := ENNReal.ofReal_eq_zero.1 h0
            have h6 : quadForm (fun _ : Unit ↦ ξ.1) ((volume (cube (0 : Vec d) (-2))).toReal⁻¹ •
                μ ω (cube 0 (-2))) = (volume (cube (0 : Vec d) (-2))).toReal⁻¹ *
                  vecDot ξ.1 (matVecMul (μ ω (cube 0 (-2))) ξ.1) := by
              simp only [quadForm, Fintype.sum_unique, vecDot, matVecMul, Matrix.smul_apply, smul_eq_mul,
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            rw [h6]
            exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ENNReal.toReal_nonneg) h5
          have h7 := (ENNReal.continuous_ofReal.tendsto _).comp ((h3.sub_const 1).abs)
          refine le_trans ?_ (h7.liminf_eq.symm.le.trans (liminf_le_liminf (.of_forall fun i ↦
            ENNReal.ofReal_le_ofReal (hle1 i ω))))
          rw [ENNReal.one_le_ofReal, abs_of_nonpos (by linarith)]
          linarith
        · rw [Set.indicator_of_notMem h0]
          exact zero_le
    _ ≤ liminf (fun i ↦ ∫⁻ ω, ENNReal.ofReal (S i ω) ∂M.P.toMeasure) atTop :=
        lintegral_liminf_le' fun i ↦ (hS i).1.ennreal_ofReal
    _ ≤ ENNReal.ofReal (1 / 8) :=
        liminf_le_of_frequently_le' (.of_forall fun i ↦ (hS i).2)

/-- The paragraph "Positive mass" of the proof of Proposition 9.13 (`09-thin.tex:165`): `γ₆` is an existential
constant of the data; for every `γ ≤ γ₆`, every law, every energy measure and `μ = τ` or `μ = μ_ξ` for a unit
`ξ`, `ℙ[μ(A_*) > 0] ≥ 3/4` (*Lagrangian intermittency*, Lemma 4.2, and *The intermittent field*, Theorem
3.1(d)). -/
theorem positive_mass_prob (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γ6 : ℝ, 0 < γ6 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ6 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        let event := {ω | 0 < energyCellMass s (μ ω) (cube 0 (-2))}
        MeasurableSet event ∧ ENNReal.ofReal (3 / 4) ≤ M.P.toMeasure event := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, h1, H1⟩ := exists_measure_zero_mass_le d hd cstar hcstar
  obtain ⟨γ2, h2, H2⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  have _ := hκ
  refine ⟨min γ1 γ2, lt_min h1 h2, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  have hm (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
      MeasurableSet {ω | 0 < energyCellMass s (μ ω) (cube 0 (-2))} :=
    Pressure.Energy.measurable_energyCellMass hμ.2.1 s (measurableSet_cube _ _) measurableSet_Ioi
  have key (ξ : {ξ : Vec d // Book.Ch02.vecNorm ξ = 1}) :
      ENNReal.ofReal (3 / 4) ≤ M.P.toMeasure {ω | 0 < energyCellMass (some ξ) (μ ω) (cube 0 (-2))} := by
    have h3 := H1 γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμ ξ
    have h4 : {ω | 0 < energyCellMass (some ξ) (μ ω) (cube 0 (-2))} =
        {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0}ᶜ := by
      ext ω
      simp [pos_iff_ne_zero]
    have h5 : MeasurableSet {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0} := by
      rw [← compl_compl {ω | energyCellMass (some ξ) (μ ω) (cube 0 (-2)) = 0}, ← h4]
      exact (hm (some ξ)).compl
    rw [h4, prob_compl_eq_one_sub h5]
    refine le_trans ?_ (tsub_le_tsub_left h3 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨hm s, ?_⟩
  cases s with
  | some ξ => exact key ξ
  | none =>
    refine (key ⟨Pi.single 0 1, bkrem_vecNorm_single 0⟩).trans (measure_mono_ae ?_)
    filter_upwards [H2 γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ] with ω ⟨hA, _⟩ hω
    exact lt_of_lt_of_le (show 0 < energyCellMass _ (μ ω) (cube 0 (-2)) from hω)
      (Thin.Envelope.energyCellMass_le_none _ hA (measurableSet_cube _ _))

end ScalarMultifractal
