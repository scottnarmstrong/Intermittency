module

public import MatrixChaos.Frozen.partitionRate_exactLevelSet
public import MatrixChaos.Frozen.Defs.partitionExponent
import MatrixChaos.Spectra.Variational.Power
import Mathlib.Topology.Order.LiminfLimsup

/-! # Partition rates and level dimensions for the energy spectra (`12-spectra.tex:187–202`)

The estimates common to the trace spectrum and to the spectrum of one direction: the power
comparison for the lower partition rate, convergence of the partition exponents from bounds on
the two rates, and the rate bound given by one level of known dimension. A countable family of
cubes through a prescribed cube covers the space.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

/-- The power inequality for partition sums, at the lower rate (`12-spectra.tex:187`). -/
theorem le_lowerPartitionRate_mul_order {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (𝒬 : ℕ → Finset (Set X)) {start : ℕ} (hstart : 0 < start)
    (h𝒬 : ∀ N, start ≤ N → (𝒬 N).Nonempty)
    (hBorel : ∀ N, start ≤ N → ∀ Q ∈ 𝒬 N, MeasurableSet Q) {q p a : ℝ} (hq : q ≠ 0) (hp : 1 ≤ p)
    (ha : (a : EReal) ≤ lowerPartitionRate μ q 𝒬 hq start hstart h𝒬 hBorel) :
    ((p * a : ℝ) : EReal) ≤ lowerPartitionRate μ (q * p) 𝒬
      (mul_ne_zero hq (zero_lt_one.trans_le hp).ne') start hstart h𝒬 hBorel := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine EReal.ge_of_forall_gt_iff_ge.1 fun b hb => ?_
  have hb' : b / p < a := (div_lt_iff₀ hp0).2 (by
    rw [mul_comm a p]; exact EReal.coe_lt_coe_iff.1 hb)
  have hev := eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hb').trans_le ha)
  refine le_liminf_of_le (by isBoundedDefault) (hev.mono fun N hN => ?_)
  have h := le_partitionExponent_mul_order μ (𝒬 (N + start)) (by omega) (h𝒬 _ (by omega))
    (hBorel _ (by omega)) hq hp hN.le
  rwa [mul_div_cancel₀ b hp0.ne'] at h

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {hr : 0 < r}
  {μ : Measure (EuclideanSpace ℝ (Fin d))}

/-- Matching bounds on the lower and upper rates give convergence of the partition exponents. -/
theorem tendsto_partitionExponent_of_rates {q : ℝ} (hq : q ≠ 0) {T : EReal}
    (hl : T ≤ lowerPartitionRate μ q (cubeCells a r hr) hq 1 (by decide)
      (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N))
    (hu : upperPartitionRate μ q (cubeCells a r hr) hq 1 (by decide)
      (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N) ≤ T) :
    Tendsto (fun N => partitionExponent μ q (cubeCells a r hr (N + 1)) (N + 1)
      (Nat.succ_pos N) hq (cubeCells_nonempty a r hr (N + 1))
      (cubeCells_measurableSet a r hr (N + 1))) atTop (𝓝 T) :=
  tendsto_of_le_liminf_of_limsup_le hl hu

/-- A set whose Hausdorff dimension is at least a real number is nonempty. -/
theorem nonempty_of_coe_le_hausdorffDim {X : Type*} [EMetricSpace X] {E : Set X} {s : ℝ}
    (h : (s : EReal) ≤ hausdorffDim E) : E.Nonempty := by
  by_contra! hE
  rw [hausdorffDim, ite_eq_left hE] at h
  exact (EReal.bot_lt_coe s).not_ge h

/-- A level of dimension at least `s` bounds the upper partition rate (`12-spectra.tex:189`). -/
theorem upperPartitionRate_le_of_level (hd : 2 ≤ d) [IsLocallyFiniteMeasure μ] {α s q : ℝ}
    (hq : q ≠ 0)
    (h : (s : EReal) ≤
      hausdorffDim (exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr))) :
    upperPartitionRate μ q (cubeCells a r hr) hq 1 (by decide)
      (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N) ≤
        ((q * α - s : ℝ) : EReal) := by
  refine ((partitionRate_exactLevelSet hd a hr μ α hq).2.2
    (nonempty_of_coe_le_hausdorffDim h)).trans ?_
  rw [EReal.coe_sub]
  exact EReal.sub_le_sub le_rfl h

/-- A prescribed cube belongs to a countable family of open cubes covering the space. -/
theorem exists_countable_openCube_cover (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒰 : Set (EuclideanSpace ℝ (Fin d) × ℝ), 𝒰.Countable ∧ (a, r) ∈ 𝒰 ∧
      ∃ hpos : ∀ U ∈ 𝒰, 0 < U.2,
        (⋃ U : 𝒰, openCube U.1.1 U.1.2 (hpos U.1 U.2)) = univ := by
  let c : ℕ → EuclideanSpace ℝ (Fin d) × ℝ := fun n =>
    (WithLp.toLp 2 fun _ => -((n : ℝ) + 1), 2 * ((n : ℝ) + 1))
  have hpos : ∀ U ∈ insert (a, r) (range c), 0 < U.2 := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hr
    · dsimp only [c]; positivity
  refine ⟨insert (a, r) (range c), (countable_range c).insert _, mem_insert _ _, hpos, ?_⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ‖WithLp.ofLp x‖
  refine mem_iUnion.2 ⟨⟨c n, mem_insert_of_mem _ ⟨n, rfl⟩⟩, ?_⟩
  have hc : (fun i : Fin d => (c n).1 i + (c n).2 / 2) = 0 := by
    ext i; simp only [c, Pi.zero_apply]; ring
  change WithLp.ofLp x ∈ Metric.ball (fun i : Fin d => (c n).1 i + (c n).2 / 2) ((c n).2 / 2)
  rw [hc, mem_ball_zero_iff]
  change _ < 2 * ((n : ℝ) + 1) / 2
  linarith only [hn]

end MatrixChaos.Spectra
