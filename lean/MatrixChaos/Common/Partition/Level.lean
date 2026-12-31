module

public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.openCube_isOpen
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MatrixChaos.Common.Dimension.Local
import MatrixChaos.Common.Partition.Counting
import MatrixChaos.Common.Partition.Scales

/-! # Uniform partition-sum estimates on pieces of an exact level set -/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem triadic_ballMass_piece_cover {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) (α ε : ℝ) (hε : 0 < ε)
    (U : Set X) (hU : IsOpen U) {B D : ℝ≥0} (hB : 0 < B) (hD : 0 < D) :
    ∃ G : ℕ → Set X, (⋃ k, G k) = exactLevelSet μ α U hU ∧
      ∀ k, ∀ n ≥ k, ∀ x ∈ G k,
        Metric.ball x (↑(B / 3 ^ n : ℝ≥0)) ⊆ U ∧
        (↑(B / 3 ^ n) : ℝ≥0∞) ^ (α + ε) ≤ μ (Metric.ball x (↑(B / 3 ^ n : ℝ≥0))) ∧
        μ (Metric.ball x (↑(D / 3 ^ n : ℝ≥0))) ≤ (↑(D / 3 ^ n) : ℝ≥0∞) ^ (α - ε) := by
  let G (k : ℕ) := {x ∈ exactLevelSet μ α U hU | ∀ n ≥ k,
    Metric.ball x (↑(B / 3 ^ n : ℝ≥0)) ⊆ U ∧
    (↑(B / 3 ^ n) : ℝ≥0∞) ^ (α + ε) ≤ μ (Metric.ball x (↑(B / 3 ^ n : ℝ≥0))) ∧
    μ (Metric.ball x (↑(D / 3 ^ n : ℝ≥0))) ≤ (↑(D / 3 ^ n) : ℝ≥0∞) ^ (α - ε)}
  refine ⟨G, subset_antisymm ?_ ?_, fun k n hn x hx => hx.2 n hn⟩
  · exact iUnion_subset fun _ _ hx => hx.1
  · intro x hx
    have hx' : x ∈ U ∧ lowerLocalDim μ x = α ∧ upperLocalDim μ x = α := hx
    have ht (A : ℝ≥0) (hA : 0 < A) :
        Tendsto (fun n : ℕ => (↑(A / 3 ^ n : ℝ≥0) : ℝ)) atTop (𝓝[>] 0) := by
      refine (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩ : Tendsto (fun n : ℕ =>
        (↑(A / 3 ^ n : ℝ≥0) : ℝ)) atTop (𝓝[Set.Ioi 0] 0))
      · exact (NNReal.continuous_coe.tendsto 0).comp
          ((tendsto_nhdsWithin_iff.1 (tendsto_triadicRadius hA)).1)
      · exact Eventually.of_forall fun _ => div_pos (by exact_mod_cast hA) (by positivity)
    have hlow := (ht B hB).eventually (eventually_rpow_le_ballMass (μ := μ) (x := x)
      (by rw [hx'.2.2]; exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right _ hε)))
    have hupp := (ht D hD).eventually (eventually_ballMass_le_rpow (μ := μ) (x := x)
      (by rw [hx'.2.1]; exact EReal.coe_lt_coe_iff.2 (sub_lt_self _ hε)))
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hU x hx'.1
    have hinterior := (ht B hB).eventually ((eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds)
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hinterior.and (hlow.and hupp))
    refine mem_iUnion.2 ⟨k, hx, fun n hn => ?_⟩
    obtain ⟨hi, hl, hu⟩ := hk n hn
    refine ⟨(Metric.ball_subset_ball hi.le).trans hsub, ?_, ?_⟩
    · simpa only [ENNReal.ofReal_coe_nnreal] using hl
    · simpa only [ENNReal.ofReal_coe_nnreal] using hu

/-- An exact level set is a countable union of pieces on which the partition
sum controls the covering numbers uniformly from some triadic scale on. -/
theorem exists_triadic_cover_exactLevelSet (hd : 0 < d) (a : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (μ : Measure (EuclideanSpace ℝ (Fin d))) (α q : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, 0 < A ∧ ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧
      ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin d)),
        (⋃ k, G k) = exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr) ∧
        ∀ k, ∀ᶠ n : ℕ in atTop,
          (Metric.coveringNumber (A / 3 ^ n) (G k) : ℝ≥0∞) *
            (C * (3 : ℝ≥0∞) ^ (-(n : ℝ) * (q * α + |q| * ε))) ≤
          ∑ Q ∈ cubeCells a r hr n, μ Q ^ q := by
  let B : ℝ≥0 := ⟨r, hr.le⟩
  let L : ℝ≥0 := ⟨3 * Real.sqrt d, by positivity⟩
  let D := L * B
  have hB : 0 < B := hr
  have hD : 0 < D := mul_pos
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hd))) hB
  have hB0 : (B : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hB.ne'
  have hD0 : (D : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hD.ne'
  let b₀ : ℝ≥0∞ := (B : ℝ≥0∞) ^ (α + ε) / (3 : ℝ≥0∞) ^ d
  let c₀ : ℝ≥0∞ := (D : ℝ≥0∞) ^ (α - ε)
  let C := (if 0 < q then b₀ else c₀) ^ q
  have hbasePos : 0 < (if 0 < q then b₀ else c₀) := by
    split
    · exact ENNReal.div_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 hB0) ENNReal.coe_ne_top).ne'
        (by simp)
    · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hD0) ENNReal.coe_ne_top
  have hbaseFin : (if 0 < q then b₀ else c₀) ≠ ⊤ := by
    split
    · exact ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_ne_zero hB0 ENNReal.coe_ne_top)
        (by positivity)
    · exact ENNReal.rpow_ne_top_of_ne_zero hD0 ENNReal.coe_ne_top
  obtain ⟨G, hG, hbounds⟩ := triadic_ballMass_piece_cover μ α ε hε _ (openCube_isOpen a r hr) hB hD
  refine ⟨2 * D, mul_pos (by norm_num) hD, C, ENNReal.rpow_pos hbasePos hbaseFin,
    ENNReal.rpow_ne_top_of_ne_zero hbasePos.ne' hbaseFin, G, hG, fun k => ?_⟩
  refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
  have hDscale : (D / 3 ^ n : ℝ≥0) =
      ⟨3 * Real.sqrt d * (r / 3 ^ n), by positivity⟩ := by
    apply NNReal.eq
    push_cast
    change (3 * Real.sqrt d * r) / 3 ^ n = _
    rw [mul_div_assoc]
    rfl
  have hR : (2 * D / 3 ^ n : ℝ≥0) = 2 * (D / 3 ^ n) := mul_div_assoc _ _ _
  rw [hR]
  have hcount := coveringNumber_mul_le_cubeCells_sum hd a hr n μ q
    (b := (↑(B / 3 ^ n) : ℝ≥0∞) ^ (α + ε))
    (c := (↑(D / 3 ^ n) : ℝ≥0∞) ^ (α - ε))
    (fun x hx => (hbounds k n hn x hx).1) (fun x hx => (hbounds k n hn x hx).2.1)
    (fun x hx => by rw [← hDscale]; exact (hbounds k n hn x hx).2.2)
  rw [← hDscale] at hcount
  refine (le_of_eq (congrArg (fun w : ℝ≥0∞ =>
    (Metric.coveringNumber (2 * (D / 3 ^ n)) (G k) : ℝ≥0∞) * w) ?_)).trans hcount
  by_cases hq : 0 < q
  · simp only [C, ite_eq_left hq, abs_of_pos hq, triadicRadius_rpow]
    let W := (3 : ℝ≥0∞) ^ (-(n : ℝ) * (α + ε))
    have heq : ((B : ℝ≥0∞) ^ (α + ε) * W) / (3 : ℝ≥0∞) ^ d = b₀ * W := by
      dsimp only [b₀]
      simp only [div_eq_mul_inv]
      ac_rfl
    rw [heq, ENNReal.mul_rpow_of_ne_top
      (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_ne_zero hB0 ENNReal.coe_ne_top) (by positivity))
      (show W ≠ ⊤ from ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))]
    change _ = b₀ ^ q * ((3 : ℝ≥0∞) ^ (-(n : ℝ) * (α + ε))) ^ q
    rw [← ENNReal.rpow_mul (3 : ℝ≥0∞), show -(n : ℝ) * (q * α + q * ε) = -(n : ℝ) * (α + ε) * q by ring]
  · simp only [C, ite_eq_right hq, abs_of_nonpos (le_of_not_gt hq), triadicRadius_rpow]
    rw [ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_ne_zero hD0 ENNReal.coe_ne_top)
      (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))]
    change _ = c₀ ^ q * ((3 : ℝ≥0∞) ^ (-(n : ℝ) * (α - ε))) ^ q
    rw [← ENNReal.rpow_mul (3 : ℝ≥0∞), show -(n : ℝ) * (q * α + -q * ε) = -(n : ℝ) * (α - ε) * q by ring]

end MatrixChaos
