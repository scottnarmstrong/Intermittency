module

public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.Frozen.Defs.obsRemW
import AnomalousScaling.SecondOrder.Chain1.Split
import AnomalousScaling.SecondOrder.Crude.Translate
import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.LocalStability.Meas.Mean
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Metrizable.Basic

/-!
# Translating the chain defect

The residual vector in `sections/11-second-order.tex:192,205` is the observation `obsRemW` of the
appropriate parent-centred configuration, evaluated in the shifted environment.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

/-- The first remainder in (e.so.two), after removal of the coarse slope. -/
@[expose] noncomputable def so_chain_defect (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (e' : Vec d) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) : Vec d :=
  soRem M (hs.1.trans hs.2.1) hs.2.2 e' y ω -
    matVecMul (matTranspose (so_chain_slope M hs y ω)) (soEta M hs.1 e' y ω)

omit [NeZero d] in
/-- The slope of a cell is the coarse slope in parent-centred coordinates. -/
theorem so_chain_slope_eq (M : ABKModel d) {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (y : Fin d → ℤ) (ω : ℤ → ShellField d) :
    so_chain_slope M hs y ω = coarseSlope M hs (so_chain_pair n k₀ k l hs y)
      (envPull 1 (latticePt n (soCentre n l y)) ω) := by
  rw [so_chain_slope, windowSlope, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- The defect in any window is the two-level observation in parent-centred coordinates. -/
theorem so_chain_defect_eq (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (e' : Vec d) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    so_chain_defect M hs e' y ω = obsRemW M hs e' (so_chain_cell n k₀ k l hs y)
      (envPull 1 (latticePt n (soCentre n l y)) ω) := by
  let x := soCentre n l y
  let z := so_chain_cell n k₀ k l hs y
  let η := envPull 1 (latticePt n x) ω
  have hx : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ x j := soCentre_dvd n l y
  have hy : x + z.1 = y := by change x + (y - x) = y; abel
  have hR := soRem_translate M (hs.1.trans hs.2.1) hs.2.2 hx e' z.1 ω
  have hη := soEta_translate M hs.1
    (fun j ↦ (pow_dvd_pow 3 (by omega)).trans (hx j)) e' z.1 ω
  rw [hy] at hR hη
  rw [so_chain_defect, hR, hη, so_chain_slope_eq M hs y ω]
  funext j
  apply Eq.trans (vecDot_basisVec_right _ j).symm
  apply Eq.trans _ (vecDot_basisVec_right _ j)
  have h1 := so_split M hs z η e' (basisVec j)
  have h2 := ((AnomalousScaling.TwoLevel.two_level_remainders d M n k₀ k l hs
    (so_chain_pair n k₀ k l hs y) η (basisVec j)).1 z).2
  dsimp only at h1
  rw [h1, ← h2, obsRemW]
  rw [vecDot_comm e', ← vecDot_matVecMul_transpose, vecDot_comm]

/-- The parent-centred observation, including its coarse matrix, is a.e. measurable. -/
theorem so_obsRemW_aemeasurable (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (i : pairIndex d n k₀ k l) (y : pairCells d n k₀ i.1) (e' : Vec d) :
    AEMeasurable (obsRemW M hs e' y) M.P.toMeasure := by
  have hWD : cube (latticePt n i.1.1) k ⊆ cube (latticePt n (0 : Fin d → ℤ)) l :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa only [sub_zero] using i.2.1)).2.1
  have hVW := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hDom := subcube_subset_cube (x := 0) (by omega : k - 2 ≤ k) hs.2.2
    (by simpa only [sub_zero] using i.2.1)
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hT : AEMeasurable (blockFresh M hs i) M.P.toMeasure :=
    AnomalousScaling.Proof.recurrence_aemeasurable_sigmaIoc
      (Fresh.freshMatrix_measurable_and_map_neg M _ _ _ _ hDom).1
  have hS : AEMeasurable (coarseSlope M hs i) M.P.toMeasure := by
    have h := (AnomalousScaling.LocalStability.loc_meas (σbar := fun _ ↦ (1 : ℝ)) M hM hs i
      ⟨1, one_pos, fun _ ↦ le_rfl⟩ ⟨1, fun _ _ ↦ le_rfl⟩ hVW (by
        rwa [latticePt_zero] at hWD)).1
    let : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
      inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
    have H := h.aestronglyMeasurable
    exact NullMeasurable.aemeasurable (NullMeasurable.congr (μ := M.P.toMeasure)
      H.stronglyMeasurable_mk.measurable (ae_iff.2 (ae_iff.1 H.ae_eq_mk.symm)))
  exact AnomalousScaling.Proof.recurrence_aemeasurable_obsRemW M hs e' i y hT hS

/-- The defect is a.e. measurable in the original environment. -/
theorem so_chain_defect_aemeasurable (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (y : Fin d → ℤ) (e' : Vec d) :
    AEMeasurable (so_chain_defect M hs e' y) M.P.toMeasure := by
  let x := latticePt n (soCentre n l y)
  have hmp : MeasurePreserving (envPull (d := d) 1 x) M.P.toMeasure M.P.toMeasure :=
    ⟨measurable_envPull _ _, map_envPull M hrot (one_mem _) x⟩
  have h := so_obsRemW_aemeasurable M hM hs _ (so_chain_cell n k₀ k l hs y) e'
  exact (h.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr (.of_forall fun ω ↦ (so_chain_defect_eq M hs e' y ω).symm)

end AnomalousScaling.SecondOrder
