module

public import SpontaneousStochasticity.BlockDuality.Estimate
public import Homogenization.Deterministic.WeakNormInterfaces.Definitions
import Homogenization.Deterministic.CoarsePoincareRHS.TerminalBounds

/-! # The note-normalized duality estimate used off the good event -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization Homogenization.Book.Ch03.ABK26 MeasureTheory Filter
open BlockDuality
open scoped ENNReal NNReal Topology

private theorem energy_block_depth_average_eq {d : ℕ} (Q : TriadicCube d)
    (w : Vec d → Vec d) (j : ℕ) :
    blockTileMeanSq Q w j = cubeBesovNegativeVectorDepthAverage Q w j := by
  unfold blockTileMeanSq cubeBesovNegativeVectorDepthAverage
  congr 1
  funext R
  rw [HilbertVec.norm_sq_eq_vecDot]
  rfl

/-- The factor `3^(-n/4)` in the small-cube pairing converts the running
scale convention of (C.4) to the note-normalized coarse Poincaré convention. -/
theorem block_negativeBesov_normalized_le_note {d : ℕ} (Q : TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    (3 : ℝ) ^ (-(Q.scale : ℝ) / 4) * blockNegativeBesov Q F.toField ≤
      cubeBesovNegativeVectorSeminormTwo Q (1 / 4) F.toField := by
  let w := F.toField
  let a (j : ℕ) := (3 : ℝ) ^ (-(j : ℝ) / 2) * blockTileMeanSq Q w j
  have ha (j : ℕ) : a j = (cubeBesovNegativeVectorDepthSeminorm Q (1 / 4) w j) ^ 2 := by
    unfold a cubeBesovNegativeVectorDepthSeminorm
    rw [mul_pow, Real.sq_sqrt (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _),
      energy_block_depth_average_eq]
    have hpow : (Real.rpow 3 (-(1 / 4) * (j : ℝ))) ^ (2 : ℕ) = (3 : ℝ) ^ (-(j : ℝ) / 2) := by
      change ((3 : ℝ) ^ (-(1 / 4) * (j : ℝ))) ^ (2 : ℕ) = _
      rw [pow_two, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hpow]
  have hf : MemLp w (2 : ℝ≥0∞) (normalizedCubeMeasure Q) := by
    let T := (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap
    simpa only [FiniteLpExponent.two_exponent, Function.comp_def, T, ContinuousLinearEquiv.coe_coe,
      HilbertVec.continuousLinearEquivVec_apply, HilbertVec.toVec_ofVec]
      using T.comp_memLp' F.euclideanMemLp
  have hB := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q
    (by norm_num : (0 : ℝ) < 1 / 4) w hf
  have ht := ((Real.continuous_sqrt.tendsto _).comp
    ((blockTileMeanSq_summable Q F).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  have ht' : Filter.Tendsto (fun n : ℕ => cubeBesovNegativeVectorPartialSeminormTwo Q (1 / 4) n w)
      Filter.atTop (𝓝 (Real.sqrt (∑' j, a j))) := by
    change Tendsto (fun n : ℕ => Real.sqrt (∑ j ∈ Finset.range (n + 1), a j))
      atTop (𝓝 (Real.sqrt (∑' j, a j))) at ht
    simpa only [ha, cubeBesovNegativeVectorPartialSeminormTwo] using ht
  have hg := le_of_tendsto ht' (Filter.Eventually.of_forall
    (cubeBesovNegativeVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q (1 / 4) w hB))
  refine le_trans ?_ hg
  have hnon : 0 ≤ blockNegativeBesov Q F.toField := Real.sqrt_nonneg _
  change _ ≤ Real.sqrt (∑' j : ℕ, (3 : ℝ) ^ (-(j : ℝ) / 2) * blockTileMeanSq Q F.toField j)
  have hscale : Real.sqrt ((3 : ℝ) ^ (-(Q.scale : ℝ) / 2)) =
      (3 : ℝ) ^ (-(Q.scale : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [← blockNegativeBesov_sq_eq_tsum Q F.toField,
    Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _), Real.sqrt_sq hnon, hscale]

/-- The small-cube pairing in the normalization of the whole-cube coarse
Poincaré inequality. The scale loss is the one in sections/06-rate.tex:228. -/
theorem block_duality_note_normalized (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℤ), k ≤ n → ∀ (φ : Vec d → ℝ) (K : ℝ≥0),
      tsupport φ ⊆ closure (openCube (0 : Vec d) ((3 : ℝ) ^ k)) →
      LipschitzWith K φ → (∀ x, |φ x| + (3 : ℝ) ^ k * (K : ℝ) ≤ 1) →
      ∀ (F : CubeEuclideanLpField (originCube d n) FiniteLpExponent.two),
        ‖⨍ x in openCube (0 : Vec d) ((3 : ℝ) ^ k), φ x • HilbertVec.ofVec (F.toField x) ∂volume‖ ≤
          C * (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * ((n : ℝ) - k)) *
            cubeBesovNegativeVectorSeminormTwo (originCube d n) (1 / 4) F.toField := by
  obtain ⟨C, hC, HC⟩ := block_duality d
  refine ⟨C, hC, ?_⟩
  intro k n hkn φ K hs hl hn F
  have h := HC k n hkn φ K hs hl hn F.toField
    ((block_memLp_normalized_origin_iff n F.toField).mp F.euclideanMemLp)
  rw [mul_assoc (C * _)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (block_negativeBesov_normalized_le_note _ F)
    (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)))

end SpontaneousStochasticity.Energy
