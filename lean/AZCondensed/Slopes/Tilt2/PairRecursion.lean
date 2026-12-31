module

public import AZCondensed.Slopes.Tilt.Contraction
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Slopes.Tilt2.Stationarity
import AZCondensed.Slopes.Tilt2.Envelope
import AZCondensed.Slopes.Tilt2.PairAverage
import AZCondensed.Slopes.Tilt2.FreshSupport
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Prelim.Grid.Cover

/-! # Averaging the recursive envelope for a pair of scales. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- The envelope is nonnegative wherever the normalizing denominator is
nonnegative. -/
theorem tiltEnvelopeB_nonneg (M : ABKModel d) (n m L c : ℤ)
    (e' : Vec d) (obs : Observation d n) {p γ : ℝ} (hs : 0 ≤ p * Real.sqrt γ)
    (z z' y : Vec d) (ω : ℤ → ShellField d) :
    0 ≤ tiltEnvelopeB M n e' obs p γ m L c z z' y ω := by
  unfold tiltEnvelopeB tiltEnvelopeA
  have hf := matrixOperatorNorm_nonneg (freshPairMatrix M 0 z m L ω - 1)
  have ht := matrixOperatorNorm_nonneg (freshPairMatrix M z z' L c ω - 1)
  have hσ := matrixOperatorNorm_nonneg (twoLevelSigma M m L c z z' ω)
  have hA : 0 ≤ (1 + matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)) *
      (1 + 2 * matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)) +
      2 * matrixOperatorNorm (twoLevelSigma M m L c z z' ω) / (p * Real.sqrt γ) := add_nonneg
    (mul_nonneg (by linarith only [hf] : 0 ≤ 1 + matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1))
      (by linarith only [ht] : 0 ≤ 1 + 2 * matrixOperatorNorm (freshPairMatrix M z z' L c ω - 1)))
    (div_nonneg (mul_nonneg (by norm_num) hσ) hs)
  exact add_nonneg (mul_nonneg hA (vecNorm_nonneg _))
    (div_nonneg (mul_nonneg (by norm_num) (vecNorm_nonneg _)) hs)

/-- The averaged recursive envelope yields the midpoint of the envelope bound
and the bound for centered descendant moments. -/
theorem tilt_pair_moment_le_of_cell_bounds (M : ABKModel d) (hR : IsRotationInvariant M)
    (n U L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ U)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) {p γ : ℝ}
    (hp : 2 ≤ p) (hγ : 0 < γ) (hsmall : p * Real.sqrt γ ≤ 1 / 2)
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (U - 2))
    (E D : ℝ≥0∞) :
    let z := triadicLatticePoint (L - 2) a
    let B ω z' y := tiltEnvelopeB M n e' obs p γ U L c z z' y ω
    (∀ b ∈ cellIndex d (c - 2) (L - 2),
      let x := triadicLatticePoint (c - 2) b
      let z' := z + x
      (∀ j ∈ cellIndex d n (c - 2), AEMeasurable (fun ω ↦ B ω z' (z' + triadicLatticePoint n j)) M.P.toMeasure) ∧
      (∫⁻ ω, ENNReal.ofReal (latticeAverage z' n (c - 2) fun y ↦ B ω z' y ^ p) ∂M.P.toMeasure) ≤ E ∧
      tiltPairMoment M n e' obs p γ L c x ≤ D) →
    tiltPairMoment M n e' obs p γ U L z ≤ (E + D) / 2 := by
  intro z B H
  let μ := M.P.toMeasure
  let s := p * Real.sqrt γ
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  let F (ω : ℤ → ShellField d) (y : Vec d) :=
    vecNorm (observationVector M n e' obs z L y ω) +
      vecNorm (pairObservationRemainder M n e' obs 0 z U L y ω) / s
  let N (ω : ℤ → ShellField d) (z' y : Vec d) :=
    vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / s
  have hF (ω : ℤ → ShellField d) (y : Vec d) : 0 ≤ F ω y :=
    add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs)
  have hN (ω : ℤ → ShellField d) (z' y : Vec d) : 0 ≤ N ω z' y :=
    add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs)
  have hB (ω : ℤ → ShellField d) (z' y : Vec d) : 0 ≤ B ω z' y :=
    tiltEnvelopeB_nonneg M n U L c e' obs hs z z' y ω
  have hz : z ∈ cube (0 : Vec d) (U - 2) := Set.mem_vadd_set.2 ⟨z, ha, zero_add _⟩
  have hzsub : cube z (L - 2) ⊆ cube (0 : Vec d) (U - 2) :=
    (Prelim.cube_subset_cube_iff (by omega : L - 2 ≤ U - 2) _ _).2
      (by rw [sub_zero]; exact Prelim.latticePoint_margin (by omega) ha)
  have hzsub' : cube z (L - 2) ⊆ cube (0 : Vec d) U := by
    simpa only [show L - 3 + 1 = L - 2 by omega] using
      observation_cube_subset (n := L - 3) (by omega) hz
  have hP := (measurable_freshPairMatrix_centered M z U L hzsub').aemeasurable (μ := μ)
  have hFmeas {y : Vec d} (hy : y ∈ cube z (L - 2)) : AEMeasurable (fun ω ↦ F ω y) μ := by
    have hv := (TwoLevel.measurable_startup_observation_of_inner M n L z y e' obs (by omega) hy he').aemeasurable (μ := μ)
    have hu := (TwoLevel.measurable_startup_observation_of_inner M n U 0 y e' obs
      (by omega) (hzsub hy) he').aemeasurable (μ := μ)
    have hρ : AEMeasurable (pairObservationRemainder M n e' obs 0 z U L y) μ :=
      hu.sub (tilt_aemeasurable_transpose_mulVec hP hv)
    have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
    exact (hnorm.comp_aemeasurable hv).add ((hnorm.comp_aemeasurable hρ).div_const _)
  change (∫⁻ ω, ENNReal.ofReal (latticeAverage z n (L - 2) (fun y ↦ F ω y ^ p)) ∂μ) ≤ _
  simp_rw [← TwoLevel.latticeAverage_nested (by omega : n ≤ c - 2) (by omega : c - 2 ≤ L - 2)]
  apply lintegral_latticeAverage_le (by omega)
  · intro ω z'
    exact tilt_latticeAverage_nonneg (by omega) z' fun y ↦ Real.rpow_nonneg (hF ω y) _
  · intro b hb
    let z' := z + triadicLatticePoint (c - 2) b
    have hz' : z' ∈ cube z (L - 2) := Set.mem_vadd_set.2 ⟨_, hb, rfl⟩
    have hz'sub : cube z' (c - 2) ⊆ cube z (L - 2) :=
      (Prelim.cube_subset_cube_iff (by omega : c - 2 ≤ L - 2) _ _).2
        (by rw [show z' - z = triadicLatticePoint (c - 2) b from add_sub_cancel_left _ _]
            exact Prelim.latticePoint_margin (by omega) hb)
    have hNmeas (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) :
        AEMeasurable (fun ω ↦ N ω z' (z' + triadicLatticePoint n j)) μ := by
      let y := z' + triadicLatticePoint n j
      have hy : y ∈ cube z' (c - 2) := Set.mem_vadd_set.2 ⟨_, hj, rfl⟩
      have hv := (TwoLevel.measurable_startup_observation_of_inner M n c z' y e' obs hn hy he').aemeasurable (μ := μ)
      have hu := (TwoLevel.measurable_startup_observation_of_inner M n L z y e' obs
        (by omega) (hz'sub hy) he').aemeasurable (μ := μ)
      have hsub : cube z' (c - 2) ⊆ cube z L := by
        simpa only [show c - 3 + 1 = c - 2 by omega] using
          observation_cube_subset (n := c - 3) (by omega) hz'
      have hT := freshPairMatrix_measurable_band M z z' L c hc hsub
      have hT' := (hT.mono (Cutoff.shellIndexSigma_le_borel _) le_rfl).aemeasurable (μ := μ)
      have hρ : AEMeasurable (pairObservationRemainder M n e' obs z z' L c y) μ :=
        hu.sub (tilt_aemeasurable_transpose_mulVec hT' hv)
      have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
      exact (hnorm.comp_aemeasurable hv).add ((hnorm.comp_aemeasurable hρ).div_const _)
    have hpoint (j : Fin d → ℤ) (hj : j ∈ cellIndex d n (c - 2)) (ω : ℤ → ShellField d) :
        2 * F ω (z' + triadicLatticePoint n j) ≤ B ω z' (z' + triadicLatticePoint n j) +
          N ω z' (z' + triadicLatticePoint n j) := by
      have h := pair_envelope_recursion M n e' obs hp hγ hsmall U L c hn hc hL a b j ha hb hj he' ω
      simpa only [F, B, N, s, z', z, add_assoc] using h
    obtain ⟨hBm, hBp, hNp⟩ := H b hb
    refine ⟨tilt_latticeAverage_aemeasurable (by omega) z' (fun j hj ↦ ?_), ?_⟩
    · exact (hFmeas (hz'sub (Set.mem_vadd_set.2 ⟨_, hj, rfl⟩))).pow_const _
    · refine (tilt_lintegral_lattice_rpow_le (by omega) z' (by linarith) F
        (fun ω ↦ B ω z') (fun ω ↦ N ω z') hF (fun ω ↦ hB ω z') (fun ω ↦ hN ω z')
        hpoint hBm hNmeas).trans ?_
      apply ENNReal.div_le_div_right
      exact add_le_add hBp ((pair_moment_shift M hR n L c hn hc e' he' obs p γ z b hb).2.le.trans hNp)

end AZCondensed.Slopes
