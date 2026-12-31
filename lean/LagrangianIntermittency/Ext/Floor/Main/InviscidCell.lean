module

public import LagrangianIntermittency.Frozen.Defs.inviscidAnnealedExponent
public import IntermittentField.Frozen.Defs.cubeMatrix
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Large
import LagrangianIntermittency.Floor.Face.Cell
import LagrangianIntermittency.Similarity.Ratios.Measurable

/-! # Strict exceedance probabilities at zero viscosity

The cell-matrix limit from *The intermittent field*, Theorem 3.1(b), transfers the probability
bounds used in Proposition 3.16(c) of *Lagrangian intermittency*, `sections/06-floor.tex:223–227`. -/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

/-- At fixed depth the normalized cell gradient retains the maximum principle bound
and every viscosity-uniform upper bound on a strict exceedance probability. -/
theorem floorMain_inviscid_cell (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (ξ : Vec d), vecNorm ξ = 1 → ∀ (n : ℤ), n + 2 ≤ 0 → ∀ y ∈ cellIndex d n (-2),
      haveI := neZero_of_model M
      let g := fun ω ↦ (3 : ℝ) ^ n * vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt n y) n ω) ξ)
      AEMeasurable g M.P.toMeasure ∧ (∀ᵐ ω ∂M.P.toMeasure, g ω ≤ d) ∧
      ∀ (t : ℝ) (b : ℝ≥0∞),
        (∀ ν : {v : ℝ // 0 < v}, M.P.toMeasure {ω | t <
          (3 : ℝ) ^ n * vecNorm (matVecMul (cubeMatrix ν.2 0 0 (cube (latticePt n y) n) ω) ξ)} ≤ b) →
        M.P.toMeasure {ω | t < g ω} ≤ b := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨γA, hγA, ?_⟩
  intro γ hγ hγle M hM hrot ξ hξ n hn y hy g
  let Q := cube (latticePt n y) n
  let Mν (ν : {v : ℝ // 0 < v}) := { M with nu := ν.1, nu_pos := ν.2 }
  let f (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :=
    (3 : ℝ) ^ n * vecNorm (matVecMul (cubeMatrix ν.2 0 0 Q ω) ξ)
  let l := comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] 0)
  have : l.NeBot := ivlim_neBot
  have hsub : Q ⊆ cube (0 : Vec d) 0 :=
    (crvar2_cell_subset_zero hn (by simpa only [zero_sub] using hy)).2
  have hΦ : Continuous fun B : Mat d ↦ (3 : ℝ) ^ n * vecNorm (matVecMul B ξ) := by
    unfold vecNorm matVecMul
    fun_prop
  have hconv : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun ν ↦ f ν ω) l (𝓝 (g ω)) :=
    (H γ hγ hγle M hM hrot 0 n y hsub).1.mono fun ω h ↦ (hΦ.tendsto _).comp h
  have hfm (ν : {v : ℝ // 0 < v}) : AEMeasurable (f ν) M.P.toMeasure :=
    (liratio_aemeasurable_cubeMatrix_norm (Mν ν) 0 n (latticePt n y) ξ hsub).const_mul _
  have hgm := aemeasurable_of_tendsto_metrizable_ae l hfm hconv
  have hbd : ∀ ν ω, f ν ω ≤ d := fun ν ω ↦ by
    simpa only [f, Mν, zero_sub, neg_neg, hξ, mul_one] using
      liface_cellGradient_le (Mν ν) hn (by simpa only [zero_sub] using hy) ω ξ
  refine ⟨hgm, hconv.mono (fun ω h ↦ le_of_tendsto h (Eventually.of_forall fun ν ↦ hbd ν ω)), ?_⟩
  intro t b hb
  let E := {ω | t < g ω}
  let Eν (ν : {v : ℝ // 0 < v}) := {ω | t < f ν ω}
  have hE : NullMeasurableSet E M.P.toMeasure := nullMeasurableSet_lt aemeasurable_const hgm
  have hEν (ν : {v : ℝ // 0 < v}) : NullMeasurableSet (Eν ν) M.P.toMeasure :=
    nullMeasurableSet_lt aemeasurable_const (hfm ν)
  let Iν (ν : {v : ℝ // 0 < v}) := (Eν ν).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞)
  rw [← lintegral_indicator_one₀ hE]
  calc
    _ ≤ ∫⁻ ω, liminf (fun ν ↦ Iν ν ω) l ∂M.P.toMeasure := by
      refine lintegral_mono_ae (hconv.mono fun ω hω ↦ ?_)
      by_cases hg : ω ∈ E
      · rw [indicator_of_mem hg, Pi.one_apply]
        refine le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [hω.eventually (lt_mem_nhds (show t < g ω from hg))] with ν hν
        change (1 : ℝ≥0∞) ≤ (Eν ν).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω
        rw [indicator_of_mem (show ω ∈ Eν ν from hν), Pi.one_apply]
      · rw [indicator_of_notMem hg]
        exact zero_le
    _ ≤ liminf (fun ν ↦ ∫⁻ ω, Iν ν ω ∂M.P.toMeasure) l :=
      lintegral_liminf_le' fun ν ↦ aemeasurable_const.indicator₀ (hEν ν)
    _ ≤ b := by
      refine liminf_le_of_frequently_le' (Eventually.of_forall (fun ν ↦ ?_)).frequently
      change (∫⁻ ω, (Eν ν).indicator (1 : (ℤ → ShellField d) → ℝ≥0∞) ω ∂M.P.toMeasure) ≤ b
      rw [lintegral_indicator_one₀ (hEν ν)]
      exact hb ν

end LagrangianIntermittency
