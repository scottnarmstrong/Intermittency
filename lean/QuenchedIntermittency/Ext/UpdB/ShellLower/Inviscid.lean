module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import QuenchedIntermittency.Ext.UpdB.ShellLower.Event
import AnomalousScaling.Fresh.Vector.Moments
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Separation.Growth.Main.Moment

/-! # The growth event at zero viscosity

Step D7 of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:288`): a lower bound for the
probability of the growth event which holds for all small viscosities passes to `ν = 0`, as the event is
closed in the cell average. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.ShellLower

/-- The portmanteau inequality for the closed half-line `[T, ∞)` under almost sure convergence. -/
private theorem le_measure_ge_of_ae_tendsto {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {F : Filter ι} [F.NeBot] [F.IsCountablyGenerated] {X : ι → Ω → ℝ} {Y : Ω → ℝ}
    {T : ℝ} {q : ℝ≥0∞} (hX : ∀ i, MeasurableSet {ω | T ≤ X i ω})
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i ↦ X i ω) F (𝓝 (Y ω)))
    (hq : ∀ᶠ i in F, q ≤ μ {ω | T ≤ X i ω}) : q ≤ μ {ω | T ≤ Y ω} := by
  obtain ⟨u, hu⟩ := F.exists_seq_tendsto
  let S (n : ℕ) : Set Ω := ⋃ j ≥ n, {ω | T ≤ X (u j) ω}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hX (u j)
  have hanti : Antitone S := fun m n hmn ↦
    Set.iUnion₂_mono' fun j hj ↦ ⟨j, hmn.trans hj, subset_rfl⟩
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun n ↦ (hS n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : q ≤ μ (⋂ n, S n) := by
    refine ge_of_tendsto h1 ((hu.eventually hq).mono fun n hn ↦ hn.trans (measure_mono ?_))
    exact Set.subset_iUnion₂ (s := fun j (_ : j ≥ n) ↦ {ω | T ≤ X (u j) ω}) n le_rfl
  refine h2.trans (measure_mono_ae (hlim.mono fun ω hω hmem ↦ ?_))
  refine ge_of_tendsto_of_frequently (hω.comp hu) (frequently_atTop.2 fun n ↦ ?_)
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hmem n)
  exact ⟨j, hj, h⟩

private theorem continuous_vecNorm_first {d : ℕ} [NeZero d] :
    Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul B (basisVec 0)) :=
  Fresh.Vector.continuous_euclideanVecNorm.comp (continuous_id.matrix_mulVec continuous_const)

/-- **The limit `ν ↓ 0` of the probability of growth**: `P[A₀] ≥ limsup P[A_ν]`, for the cubes
`□_{-N} ⊆ □_0`. -/
theorem exists_prob_inviscid_growth_ge (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ N : ℕ, 2 ≤ N → ∀ (T : ℝ) (q : ℝ≥0∞),
      (∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        q ≤ M.P.toMeasure (growthEvent { M with nu := ν.1, nu_pos := ν.2 } (-N) N T)) →
      q ≤ M.P.toMeasure {ω | T ≤ Book.Ch02.vecNorm
        (matVecMul (inviscidCellMatrix 0 (latticePt (-N) 0) (-N) ω) (basisVec 0))} := by
  obtain ⟨γA, hγA, h⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hRot N hN T q hq ↦ ?_⟩
  have := ivlim_neBot
  have hsub : cube (latticePt (-(N : ℤ)) (0 : Fin d → ℤ)) (-N) ⊆ cube 0 0 := by
    rw [TwoLevel.latticePt_zero]
    exact compare_cube_mono 0 (by omega)
  have hlim := (h γ hγ hle M hM hRot 0 (-N) 0 hsub).1
  simp only [TwoLevel.latticePt_zero] at hlim ⊢
  let X (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) : ℝ := Book.Ch02.vecNorm
    (matVecMul (cubeMatrix ν.2 0 0 (cube 0 (-N)) ω) (basisVec 0))
  have hX (ν : {v : ℝ // 0 < v}) : MeasurableSet {ω | T ≤ X ν ω} :=
    Separation.qigrowC_measurableSet_centralCell { M with nu := ν.1, nu_pos := ν.2 }
      (by omega) T (basisVec 0)
  have hq' : ∀ᶠ ν in comap Subtype.val (𝓝[>] 0), q ≤ M.P.toMeasure {ω | T ≤ X ν ω} :=
    hq.mono fun ν h ↦ by simpa only [growthEvent, neg_add_cancel] using h
  refine le_measure_ge_of_ae_tendsto hX (hlim.mono fun ω hω ↦ ?_) hq'
  exact (continuous_vecNorm_first.tendsto _).comp hω

end QuenchedIntermittency.ShellLower
