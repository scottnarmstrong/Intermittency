module

public import AZCondensed.Slopes.Tilt.Contraction
public import Algsuperdiff.Section4.Support.Events
public import AZCondensed.Frozen.Defs.IsRotationInvariant
import AZCondensed.Slopes.Tilt2.ObservationTransport
import AZCondensed.Slopes.Tilt2.FreshSupport
import AZCondensed.Slopes.Tilt2.FreshTransport
import AZCondensed.Prelim.Grid.Cover
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Slopes.Tilt2.LatticeMoment
import AZCondensed.Slopes.Tilt.QuadraticMoment
import AZCondensed.Slopes.SecondRemainder.FreshMeasurable
import AZCondensed.Slopes.SecondRemainder.ObservationAlgebra
import AZCondensed.TwoLevel.StartupB.Measurable
import Algsuperdiff.Section3.Cutoff.Symmetry

/-! # Stationarity of the pair moments in the finite maximum. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_grid_mem {n k : ℤ} (z : Vec d) {i : Fin d → ℤ}
    (hi : i ∈ cellIndex d n k) : z + triadicLatticePoint n i ∈ cube z k :=
  Set.mem_vadd_set.2 ⟨_, hi, rfl⟩

private theorem tilt_grid_cube_subset {n k : ℤ} (hnk : n ≤ k) (z : Vec d) {i : Fin d → ℤ}
    (hi : i ∈ cellIndex d n k) : cube (z + triadicLatticePoint n i) n ⊆ cube z k :=
  (Prelim.cube_subset_cube_iff hnk _ _).2 (by
    rw [add_sub_cancel_left]
    exact Prelim.latticePoint_margin hnk hi)

/-- The pair moment at an admissible translated cell is the centered pair moment
at the relative position. -/
theorem pair_moment_shift (M : ABKModel d) (hR : IsRotationInvariant M)
    (n L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (p γ : ℝ) (z : Vec d)
    (b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :
    let x := triadicLatticePoint (c - 2) b
    let z' := z + x
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) fun y ↦
      (vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)) ^ p
    AEMeasurable F M.P.toMeasure ∧
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) = tiltPairMoment M n e' obs p γ L c x := by
  intro x z' F
  let μ := M.P.toMeasure
  let G (ω : ℤ → ShellField d) := latticeAverage x n (c - 2) fun y ↦
    (vecNorm (observationVector M n e' obs x c y ω) +
      vecNorm (pairObservationRemainder M n e' obs 0 x L c y ω) / (p * Real.sqrt γ)) ^ p
  let τ := ShellField.translateSequence z
  have hx : x ∈ cube (0 : Vec d) (L - 2) := by simpa only [zero_add] using tilt_grid_mem 0 hb
  have hsmall : cube x (c - 2) ⊆ cube (0 : Vec d) (L - 2) := by
    simpa only [zero_add] using tilt_grid_cube_subset (by omega : c - 2 ≤ L - 2) 0 hb
  have hsub : cube x (c - 2) ⊆ cube (0 : Vec d) L :=
    by simpa only [show c - 3 + 1 = c - 2 by omega] using
      observation_cube_subset (n := c - 3) (by omega) hx
  have hM := (measurable_freshPairMatrix_centered M x L c hsub).aemeasurable (μ := μ)
  have he : F = G ∘ τ := by
    funext ω
    simp only [F, G, latticeAverage, Function.comp_apply]
    congr 1
    apply finsum_mem_congr rfl
    intro i hi
    let y := x + triadicLatticePoint n i
    have hy : y ∈ cube x (c - 2) := tilt_grid_mem x hi
    have heq : z' + triadicLatticePoint n i = y + z := by dsimp only [z', y]; abel
    have hη := observationVector_shift M hR n c hn z x y e' he' hy obs ω
    have hη' := observationVector_shift M hR n L (hn.trans hc) z 0 y e' he' (hsmall hy) obs ω
    have hP := freshPairMatrix_shift M z 0 x L c hsub ω
    simp only [zero_add] at hη' hP
    change (vecNorm (observationVector M n e' obs z' c (z' + triadicLatticePoint n i) ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c (z' + triadicLatticePoint n i) ω) /
        (p * Real.sqrt γ)) ^ p = _
    rw [heq, show z' = x + z by exact add_comm z x, pairObservationRemainder, pairObservationRemainder,
      hη, hη', hP]
    rfl
  have hG : AEMeasurable G μ := by
    apply tilt_latticeAverage_aemeasurable (by omega) x
    intro i hi
    let y := x + triadicLatticePoint n i
    have hy : y ∈ cube x (c - 2) := tilt_grid_mem x hi
    have hη := (TwoLevel.measurable_startup_observation_of_inner M n c x y e' obs hn hy he').aemeasurable (μ := μ)
    have hL := (TwoLevel.measurable_startup_observation_of_inner M n L 0 y e' obs (hn.trans hc) (hsmall hy) he').aemeasurable (μ := μ)
    have hρ : AEMeasurable (pairObservationRemainder M n e' obs 0 x L c y) μ := by
      change AEMeasurable (fun ω ↦ observationVector M n e' obs 0 L y ω -
        matVecMul (matTranspose (freshPairMatrix M 0 x L c ω))
          (observationVector M n e' obs x c y ω)) μ
      exact hL.sub (tilt_aemeasurable_transpose_mulVec hM hη)
    have hnorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
    exact ((hnorm.comp_aemeasurable hη).add
      ((hnorm.comp_aemeasurable hρ).div_const _)).pow_const _
  have hτ : MeasurePreserving τ μ μ :=
    ⟨ShellField.measurable_translateSequence z, Cutoff.sequenceLaw_stationary M z⟩
  refine ⟨he.symm ▸ hG.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving, ?_⟩
  change _ = ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ
  rw [he]
  have hG' : AEMeasurable (fun ω ↦ ENNReal.ofReal (G ω)) (Measure.map τ μ) :=
    hτ.map_eq.symm ▸ hG.ennreal_ofReal
  exact (lintegral_map' hG' hτ.measurable.aemeasurable).symm.trans (by rw [hτ.map_eq])

/-- Proposition 8.3 (stationary next). The next pair's translated moment equals its centered moment
and is bounded by the maximum over lower pairs. -/
theorem next_pair_moment_le_maximum (M : ABKModel d) (hR : IsRotationInvariant M)
    (n L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (e' : Vec d) (he' : vecNorm e' = 1)
    (obs : Observation d n) (p γ : ℝ) (g₀ : ℤ) (J k i : ℕ)
    (hL : (threeScaleLadder n g₀ (blockLength γ) J k)[i + 1]? = some L)
    (hC : (threeScaleLadder n g₀ (blockLength γ) J k)[i + 2]? = some c)
    (hLm : L < ladderScale g₀ (blockLength γ) k)
    (z : Vec d) (b : Fin d → ℤ) (hb : b ∈ cellIndex d (c - 2) (L - 2)) :
    let x := triadicLatticePoint (c - 2) b
    let z' := z + x
    let F (ω : ℤ → ShellField d) := latticeAverage z' n (c - 2) fun y ↦
      (vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)) ^ p
    (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) = tiltPairMoment M n e' obs p γ L c x ∧
    tiltPairMoment M n e' obs p γ L c x ≤ tiltPairMaximum M n e' obs p γ g₀ J k := by
  intro x z' F
  exact ⟨(pair_moment_shift M hR n L c hn hc e' he' obs p γ z b hb).2,
    le_sSup ⟨i + 1, L, c, hL, hC, hLm, b, hb, rfl⟩⟩

/-- Proposition 8.3 (top lower pair). The lower pair of the first triple is bounded by the maximum
after averaging over the lower centers and the observation cells. -/
theorem top_lower_pair_moment_le_maximum (M : ABKModel d) (hR : IsRotationInvariant M)
    (n g₀ : ℤ) (J k : ℕ) {γ p : ℝ} (hγ : 0 < γ) (hp : 2 ≤ p)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (z : Vec d) :
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L := m - h
    let c := m - ((J : ℤ) + 1) * h
    let scales := threeScaleLadder n g₀ h J k
    n + 2 ≤ c → c ≤ L → L < m → scales[1]? = some L → scales[2]? = some c →
    (∫⁻ ω, ENNReal.ofReal (latticeAverage z (c - 2) (L - 2) fun z' ↦
      latticeAverage z' n (c - 2) fun y ↦
        (vecNorm (observationVector M n e' obs z' c y ω) +
          vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)) ^ p)
      ∂M.P.toMeasure) ≤ tiltPairMaximum M n e' obs p γ g₀ J k := by
  intro h m L c scales hn hc hLm hL hC
  apply lintegral_latticeAverage_le (by omega)
  · intro ω z'
    apply tilt_latticeAverage_nonneg (by omega)
    intro y
    exact Real.rpow_nonneg (add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) (by positivity))) _
  · intro b hb
    exact ⟨(pair_moment_shift M hR n L c hn hc e' he' obs p γ z b hb).1,
      (next_pair_moment_le_maximum M hR n L c hn hc e' he' obs p γ g₀ J k 0 hL hC hLm z b hb).1.le.trans
        (next_pair_moment_le_maximum M hR n L c hn hc e' he' obs p γ g₀ J k 0 hL hC hLm z b hb).2⟩

end AZCondensed.Slopes
