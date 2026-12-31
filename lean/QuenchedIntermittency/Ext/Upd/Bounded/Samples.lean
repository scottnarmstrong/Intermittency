module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Exponents.Conventions.Frob.Jensen
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Limit.Dict
import IntermittentField.Variance.Main.Large

/-! # Integrability of the cell-moment samples and the limit of zero viscosity

The clause of Theorem 3.11 on the range `γ ≤ γA`: the samples inside `𝒮_p(m;n)` and `𝒮⁰_p(N)` are
integrable, and `𝒮_p(0;-N) → 𝒮⁰_p(N)` at fixed depth (`sections/10-bounded.tex:161`). The maximum
principle bounds each cell matrix by a multiple of `3^{m-n}`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- Integrable samples and the fixed-depth limit, for every order `p ≥ 2` and every unit `e'`. -/
theorem structure_samples_integrable_and_limit (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      (∀ (m n : ℤ) (hmn : n + 2 ≤ m),
        Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p)
          M.P.toMeasure) ∧
      ∀ (N : ℤ) (hN : 2 ≤ N),
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
          M.P.toMeasure ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-N) (by omega))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (inviscidStructureFn M e' p N hN)) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, hface⟩ := exconv_face_le d
  obtain ⟨γ₁, hγ₁, hlim⟩ := scale_limit d hd cstar hcstar
  obtain ⟨γ₂, hγ₂, hmeas⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hcell⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  intro γ hγ hle M hM hrot e' he p hp
  have hp₀ : 0 < p := by linarith
  have hG : Continuous fun B : Mat d ↦ Book.Ch02.vecNorm (matVecMul (matTranspose B) e') ^ p :=
    (gndesc_continuous_vecNorm_transpose e').rpow_const fun _ ↦ Or.inr hp₀.le
  have hbound {ν : ℝ} (hν : 0 < ν) {m n : ℤ} (hmn : n + 2 ≤ m) {y : Fin d → ℤ}
      (hy : y - 0 ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) :
      Book.Ch02.vecNorm (matVecMul (matTranspose (cellMatrix hν hmn hy ω)) e') ^ p ≤
        (C * (3 : ℝ) ^ (m - n)) ^ p :=
    Real.rpow_le_rpow (Book.Ch02.vecNorm_nonneg _)
      ((exconv_vecNorm_transpose_le_frobNorm _ he).trans (hface hν hmn hy ω).2) hp₀.le
  have hnorm {x : ℝ} (hx : 0 ≤ x) : ‖x ^ p‖ = x ^ p := Real.norm_of_nonneg (Real.rpow_nonneg hx _)
  refine ⟨fun m n hmn ↦ ?_, fun N hN ↦ ⟨?_, hlim γ hγ (hle.trans (min_le_left _ _)) M hM hrot e' he
    p hp₀ N hN⟩⟩
  · refine dpair_integrable_cellAvg (finite_cellIndex d n (m - 2)) _ fun y ↦ ?_
    refine Integrable.of_bound (hG.measurable.comp (measurable_pi_iff.2 fun i ↦
      measurable_pi_iff.2 fun j ↦ measurable_cellMatrix M.nu_pos hmn _ i j)).aestronglyMeasurable
      ((C * (3 : ℝ) ^ (m - n)) ^ p) (ae_of_all _ fun ω ↦ ?_)
    exact (hnorm (Book.Ch02.vecNorm_nonneg _)).trans_le (hbound M.nu_pos hmn _ ω)
  · refine dpair_integrable_cellAvg (finite_cellIndex d (-N) (-2)) _ fun y ↦ ?_
    have hy : (y : Fin d → ℤ) ∈ cellIndex d (-N) (0 - 2) := by rw [zero_sub]; exact y.2
    have hsub := (crvar2_cell_subset_zero (show -N + 2 ≤ 0 by omega) hy).2
    refine Integrable.of_bound (hmeas γ hγ ((hle.trans (min_le_right _ _)).trans (min_le_left _ _))
      M hM hrot (-N) y hsub _ hG).aestronglyMeasurable ((C * (3 : ℝ) ^ (0 - -N)) ^ p) ?_
    filter_upwards [(hcell γ hγ ((hle.trans (min_le_right _ _)).trans (min_le_right _ _))
      M hM hrot 0 (-N) y hsub).1] with ω hω
    rw [hnorm (Book.Ch02.vecNorm_nonneg _)]
    have := ivlim_neBot
    refine le_of_tendsto ((hG.tendsto _).comp hω) (Eventually.of_forall fun ν ↦ ?_)
    have hy' : (y : Fin d → ℤ) - 0 ∈ cellIndex d (-N) (0 - 2) := by rwa [sub_zero]
    have heq := cubeMatrix_eq_cellMatrix ν.2 (show -N + 2 ≤ 0 by omega) (z := 0) hy' ω
    rw [TwoLevel.latticePt_zero] at heq
    simp only [Function.comp_apply]
    rw [heq]
    exact hbound ν.2 _ hy' ω

end QuenchedIntermittency
