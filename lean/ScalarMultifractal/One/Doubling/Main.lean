module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import ScalarMultifractal.Dimension.Measures.Domination
public import ScalarMultifractal.Frozen.Defs.centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_centralTraceMeasure
public import ScalarMultifractal.Frozen.Defs.isFiniteMeasure_traceMeasure
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Frozen.traceMeasure_apply
import ScalarMultifractal.One.Doubling.Transfer
import ScalarMultifractal.Typical.Global

/-! # The dimensions of the energy measure of the cube (Section 14.1, Step 6)

Source: `sections/14b-one.tex:160`, the claim of Step 6 in the form of the paper, with the packing dimension in
part (a) and the Hausdorff dimension in part (b). -/

public section

open MeasureTheory Filter Topology Set Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

open Blocks

/-- The local dimensions of `μ_tr` are those of `τ` at almost every point of `A_*`. -/
private theorem ae_central {d : ℕ} [NeZero d] {A : VectorMeasure (Vec d) (Mat d)}
    (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    {S : Set (EReal × EReal)}
    (h : ∀ᵐ x ∂centralTraceMeasure A hA, localDims (centralTraceMeasure A hA) x ∈ S) :
    ∀ᵐ x ∂(traceMeasure A hA).restrict (cube 0 (-2)), localDims (traceMeasure A hA) x ∈ S := by
  have hle : centralTraceMeasure A hA ≤ traceMeasure A hA := Measure.restrict_le_self
  refine ae_mono (Measure.restrict_mono subset_closure le_rfl) ?_
  change ∀ᵐ x ∂centralTraceMeasure A hA, _
  filter_upwards [h, Dimension.Measures.ae_localDim_eq_of_le hle] with x h1 h2
  rwa [localDims, h2.1, h2.2] at h1

/-- **Step 6, from the central ninth to the cube.** There is `γ_tr > 0`, depending only on `d` and `c_*`,
such that for `γ ≤ γ_tr`, every law and all `α, β ∈ ℝ`: (a) if `μ_tr(A_*) > 0` and `dim_P^* μ_tr ≤ α` with
probability at least `1/4`, then almost surely `dim_P^* τ ≤ α`; (b) if `μ_tr(A_*) > 0` and
`dim_H μ_tr > β` with probability at least `1/4`, then almost surely `dim_H τ ≥ β`. -/
theorem exists_central_to_cube (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γtr : ℝ, 0 < γtr ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γtr → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      IsEnergyMeasure M 0 μ → ∀ hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef, ∀ α β : ℝ,
      (1 / 4 ≤ M.P.toMeasure {ω | 0 < centralTraceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∧
          ∃ h : centralTraceMeasure (μ ω) (hμ ω) ≠ 0,
            upperDimP (centralTraceMeasure (μ ω) (hμ ω)) h ≤ α} →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ h : traceMeasure (μ ω) (hμ ω) ≠ 0,
          upperDimP (traceMeasure (μ ω) (hμ ω)) h ≤ α) ∧
      (1 / 4 ≤ M.P.toMeasure {ω | 0 < centralTraceMeasure (μ ω) (hμ ω) (cube 0 (-2)) ∧
          ∃ h : centralTraceMeasure (μ ω) (hμ ω) ≠ 0,
            β < lowerDimH (centralTraceMeasure (μ ω) (hμ ω)) h} →
        ∀ᵐ ω ∂M.P.toMeasure, ∃ h : traceMeasure (μ ω) (hμ ω) ≠ 0,
          β ≤ lowerDimH (traceMeasure (μ ω) (hμ ω)) h) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, hγ₁, H₁⟩ := exists_ae_localDims_mem d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, H₂⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot μ hμE hμ α β ↦ ?_⟩
  have H := H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot μ hμE hμ
  have hK : Bornology.IsBounded (closure (cube (0 : Vec d) 0)) := (cube_isDomain 0 0).2.1.closure
  have h0 (ω : ℤ → ShellField d) : traceMeasure (μ ω) (hμ ω) (closure (cube 0 0))ᶜ = 0 := by
    have hm : MeasurableSet (closure (cube (0 : Vec d) 0))ᶜ := isClosed_closure.measurableSet.compl
    rw [traceMeasure_apply (hμ ω) hm, hμE.1 ω _ hm, compl_inter_self, VectorMeasure.empty]
    simp
  have h0' (ω : ℤ → ShellField d) : centralTraceMeasure (μ ω) (hμ ω) (closure (cube 0 0))ᶜ = 0 :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self (h0 ω)
  have hne : ∀ᵐ ω ∂M.P.toMeasure, traceMeasure (μ ω) (hμ ω) ≠ 0 := by
    filter_upwards [H₂ γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμE] with ω ⟨_, h⟩ h1
    have h2 : 0 < traceMeasure (μ ω) (hμ ω) (cube 0 0) := (h none).2.2
    rw [h1] at h2
    exact lt_irrefl _ h2
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have h1 := H {p | p.2 ≤ α} (measurableSet_le measurable_snd measurable_const)
      (hp.trans (measure_mono fun ω ⟨_, h, hdim⟩ ↦ ae_central (hμ ω) ?_))
    · filter_upwards [h1, hne] with ω h1 h
      refine ⟨h, ?_⟩
      rw [(localDim_globalDims d _ h _ hK (h0 ω)).2.2.2.2.2]
      exact essSup_le_of_ae_le _ h1
    · rw [(localDim_globalDims d _ h _ hK (h0' ω)).2.2.2.2.2] at hdim
      exact (ae_le_essSup (f := upperLocalDim (centralTraceMeasure (μ ω) (hμ ω)))).mono fun x hx ↦ hx.trans hdim
  · have h1 := H {p | β ≤ p.1} (measurableSet_le measurable_const measurable_fst)
      (hp.trans (measure_mono fun ω ⟨_, h, hdim⟩ ↦ ae_central (hμ ω) ?_))
    · filter_upwards [h1, hne] with ω h1 h
      refine ⟨h, ?_⟩
      rw [(localDim_globalDims d _ h _ hK (h0 ω)).2.2.1]
      exact le_essInf_of_ae_le _ h1
    · rw [(localDim_globalDims d _ h _ hK (h0' ω)).2.2.1] at hdim
      exact (ae_essInf_le (f := lowerLocalDim (centralTraceMeasure (μ ω) (hμ ω)))).mono fun x hx ↦ hdim.le.trans hx

end ScalarMultifractal.One.Doubling
