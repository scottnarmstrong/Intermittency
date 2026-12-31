module

public import AnomalousScaling.Ext.Step.WindowEnvelope
import AnomalousScaling.SecondOrder.Slopes.Translate
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.SecondOrder.Slopes.Measurable
import AnomalousScaling.Weighted.Basic.Pullback
import AnomalousScaling.Prelim.Pullback.Environment

/-! # The envelope in the coordinates of the residue block

The squared size moment and the pointwise remainder estimate use the maximal
observable in the base-window coordinates of the joint slope estimate.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SecondOrder AnomalousScaling.TwoLevel
open AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.Step

/-- Shift the size estimate to the residue block. The maximal observable is in
the same coordinates as the envelope of the coarse slope. -/
theorem step_residue_envelope {d : ℕ} [NeZero d] (M : ABKModel d) (hrot : IsRotationInvariant M)
    {n k L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hk : n + 2 ≤ k ∧ k ≤ L' ∧ L' ≤ L)
    (i : pairIndex d n L' L m) (Cδ : ℝ) {e' : Vec d} (he' : vecNorm e' = 1)
    {p : ℝ} (hp : 1 ≤ p) {Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hYm : AEMeasurable Y M.P.toMeasure) {B : ℝ≥0∞} :
    let j := so_chain_pair n k L' L hk i.1.2
    let V := childWindow hk j
    let W := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p V (coeffField M.nu L' ω)
    let W₀ := fun ω ↦ maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d L')
      (coeffField M.nu L' (envPull 1 (latticePt n i.1.2) ω))
    let Y₀ := fun ω ↦ Y (envPull 1 (latticePt n i.1.1) ω)
    (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) Cδ L' (cube (latticePt n j.1.1) L') (twoW M hk j ω ξ)
        (twoG M n L' L j.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) →
    (∫⁻ ω, Y ω ^ (2 * p) * W ω ∂completedLaw M) ≤ B * (∫⁻ ω, W ω ∂M.P.toMeasure) →
    Measurable[sigmaLE M L' Set.univ] W₀ ∧ Measurable[completedSigma M] Y₀ ∧
    (∀ᵐ ω ∂completedLaw M,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
        vecNorm (obsRemV M hs e' y ω) ^ p) ≤
      ENNReal.ofReal (Real.exp (matrixOperatorNorm (blockFresh M hs i ω))) ^ p *
        ((d : ℝ≥0∞) ^ (3 * p) * (Y₀ ω ^ p * W₀ ω))) ∧
    (∫⁻ ω, Y₀ ω ^ (2 * p) * W₀ ω ∂completedLaw M) ≤ B * ∫⁻ ω, W₀ ω ∂completedLaw M := by
  intro j V W W₀ Y₀ hsize hY
  let ψ := envPull (d := d) 1 (latticePt n i.1.1)
  have hc : soCentre n L' i.1.2 = i.1.2 := by
    refine soCentre_eq hs.1 (fun t ↦ ?_) ?_
    · have h := (pow_dvd_pow (3 : ℤ) (show (L' - 2 - n).toNat ≤ (L - 2 - n).toNat by
        have := hs.2.1
        omega)).trans (i.2.1.1 t)
      simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 t) h
    · rw [sub_self]
      exact so_zero_mem_cellIndex _ _
  have hd : soCentre n L i.1.2 = i.1.1 :=
    soCentre_eq (hs.1.trans hs.2.1) i.2.1.1 i.2.2.2
  have hj : j.1.1 = i.1.2 - i.1.1 := by
    change soCentre n L' i.1.2 - soCentre n L i.1.2 = _
    rw [hc, hd]
  have hcentre : V.centre + latticePt n i.1.1 = latticePt n i.1.2 := by
    change latticePt n j.1.1 + latticePt n i.1.1 = _
    rw [hj]
    funext t
    simp [latticePt, mul_sub]
  have hW (ω : ℤ → ShellField d) : W (ψ ω) = W₀ ω := by
    dsimp only [W, W₀]
    rw [maximalObservable_rigidPull _ _ _ _ (show n + 2 ≤ V.scale from hs.1),
      rigidPull_coeffField V.rot.2]
    change maximalObservable (sigmaBar M) Cδ n e' p (baseWindow d L')
      (coeffField M.nu L' (envPull 1 V.centre (envPull 1 (latticePt n i.1.1) ω))) = _
    rw [so_envPull_one_add, hcentre]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hWm : Measurable[sigmaLE M L' Set.univ] W :=
    so_measurable_maximal M (sigmaBar M) Cδ e' hp0 (V := V) hs.1
  have hP := so_measurePreserving_completed M hrot (latticePt n i.1.1)
  have hWc := hWm.mono (sigmaLE_le_completedSigma M L' Set.univ) le_rfl
  have hYc := so_measurable_completed M hYm
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  refine ⟨(so_measurable_maximal M (sigmaBar M) Cδ e' hp0 (V := baseWindow d L') hs.1).comp
      (so_measurable_sigmaLE M hrot L' (latticePt n i.1.2)), hYc.comp hP.measurable, ?_, ?_⟩
  · have h := so_ae_completedLaw M (step_pair_remainder_cell_bound M hrot hs hk i Cδ Y he' hp hsize)
    filter_upwards [h] with ω hω
    exact hω.trans_eq (by rw [← hW])
  · have hI : ∀ F : (ℤ → ShellField d) → ℝ≥0∞, Measurable[completedSigma M] F →
        ∫⁻ ω, F (ψ ω) ∂completedLaw M = ∫⁻ ω, F ω ∂completedLaw M :=
      fun F hF ↦ hP.lintegral_comp hF
    simp only [← hW, Y₀]
    rw [hI W hWc, hI (fun ω ↦ Y ω ^ (2 * p) * W ω) ((hYc.pow_const _).mul hWc),
      so_lintegral_completedLaw M (NullMeasurable.aemeasurable hWc)]
    exact hY

end AnomalousScaling.Step
