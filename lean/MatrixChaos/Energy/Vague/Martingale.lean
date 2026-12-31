module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.NNReal.Lemmas
import MatrixChaos.Common.ContMart.Pos.Convergence
import Mathlib.Topology.Instances.Matrix

/-! Polarization gives almost-sure convergence of continuous positive
semidefinite matrix-valued martingales. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology TopologicalSpace
open scoped NNReal

namespace MatrixChaos.Energy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem ae_exists_tendsto_nonneg_martingale {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (h0 : ∀ t, ∀ᵐ ω ∂P, 0 ≤ M t ω)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) :
    ∀ᵐ ω ∂P, ∃ a : ℝ, Tendsto (fun t => M t ω) atTop (𝓝 a) := by
  let M₀ (t : ℝ≥0) (ω : Ω) := max (M t ω) 0
  have hm : Martingale M₀ 𝓕 P := hM.congr
    (fun t => ((hM.stronglyMeasurable t).measurable.max measurable_const).stronglyMeasurable)
    (fun t => (h0 t).mono fun _ h => (max_eq_left h).symm)
  obtain ⟨L, _, _, _, hL⟩ :=
    ContMart.exists_ae_tendsto_of_martingale_nonneg hm (fun _ _ => le_max_right _ _)
      (hc.mono fun _ h => h.max continuous_const)
  filter_upwards [hL, hc, ae_all_iff.2 fun n => h0 (denseSeq ℝ≥0 n)] with ω hLω hcω hω
  refine ⟨L ω, hLω.congr fun t => max_eq_left ?_⟩
  exact (denseRange_denseSeq ℝ≥0).induction_on (p := fun s => 0 ≤ M s ω)
    t (isClosed_le continuous_const hcω) hω

/-- An entrywise martingale with almost surely continuous paths and positive
semidefinite values at each fixed time has a finite matrix limit almost surely. -/
theorem ae_exists_tendsto_posSemidef_martingale {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, Martingale (fun t ω => M t ω i j) 𝓕 P)
    (hpos : ∀ t, ∀ᵐ ω ∂P, (M t ω).PosSemidef)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => M t ω) :
    ∀ᵐ ω ∂P, ∃ A : Matrix (Fin d) (Fin d) ℝ, Tendsto (fun t => M t ω) atTop (𝓝 A) := by
  let S (i j : Fin d) (t : ℝ≥0) (ω : Ω) :=
    M t ω i i + M t ω j j + 2 * M t ω i j
  have hS (i j : Fin d) : Martingale (S i j) 𝓕 P :=
    ((hM i i).add (hM j j)).add ((hM i j).smul 2)
  have hSpos (i j : Fin d) (t : ℝ≥0) : ∀ᵐ ω ∂P, 0 ≤ S i j t ω := by
    filter_upwards [hpos t] with ω h
    have hs : M t ω j i = M t ω i j := by
      simpa only [star_trivial] using h.isHermitian.apply i j
    have hq := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
    simp only [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
      mulVec_single, Pi.smul_apply, col_apply, op_smul_eq_smul, smul_eq_mul, one_mul, hs] at hq
    dsimp only [S]
    linarith
  have hd (i : Fin d) := ae_exists_tendsto_nonneg_martingale (hM i i)
    (fun t => (hpos t).mono fun _ h => h.diag_nonneg)
    (hc.mono fun _ h => h.matrix_elem i i)
  have hsum (i j : Fin d) := ae_exists_tendsto_nonneg_martingale (hS i j) (hSpos i j)
    (hc.mono fun _ h => ((h.matrix_elem i i).add (h.matrix_elem j j)).add
      (continuous_const.mul (h.matrix_elem i j)))
  filter_upwards [ae_all_iff.2 hd, ae_all_iff.2 fun i => ae_all_iff.2 (hsum i)] with ω hdω hsω
  classical
  choose D hD using hdω
  choose Q hQ using hsω
  refine ⟨Matrix.of fun i j => (Q i j - (D i + D j)) / 2,
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_⟩
  have h := ((hQ i j).sub ((hD i).add (hD j))).div_const 2
  exact h.congr fun t => by dsimp [S]; ring

end MatrixChaos.Energy
