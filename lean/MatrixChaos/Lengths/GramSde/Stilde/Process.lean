module

public import MatrixChaos.Lengths.GramSde.Stilde.Close
public import MatrixChaos.Lengths.GramSde.Stilde.Modulus

/-! # The integral process `S̃_t = ∫_0^t O_uᵗ dS_u O_u` as an `L²` limit

For `S` a Brownian driver adapted to `𝓕` with increments independent of the past, and `O` orthogonal,
adapted, with continuous paths, the cell sums `gramZ` over the dyadic grids converge in `L²` and the
Riemann sums over the uniform partitions of `[s, t]` converge to the increment of the limit process
(`sections/06-pf-brownian.tex:47`, the Brownian motion `S̃`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {C₀ : ℝ} {S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The number of cells of the level-`m` grid needed to cover `[0, t]`. -/
@[expose] noncomputable def gramJ (m : ℕ) (t : ℝ≥0) : ℕ := ⌈(t : ℝ) * 2 ^ m⌉₊

theorem le_gramGrid_gramJ (m : ℕ) (t : ℝ≥0) : t ≤ gramGrid m (gramJ m t) := by
  rw [← NNReal.coe_le_coe, gramGrid_coe, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

theorem gramGrid_gramJ_le (m : ℕ) (t : ℝ≥0) : (gramGrid m (gramJ m t) : ℝ) ≤ t + (1 / 2 : ℝ) ^ m := by
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * 2 ^ m by positivity)
  have h2 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
  rw [gramGrid_coe, div_le_iff₀ (by positivity), add_mul, h2]
  exact h1.le

theorem gramJ_mono (m : ℕ) : Monotone (gramJ m) := fun s t h =>
  Nat.ceil_mono (by gcongr)

/-- Cells beyond the interval do not contribute. -/
theorem gramZ_extend (S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) {m J J' : ℕ} (hJ : J ≤ J')
    {s t : ℝ≥0} (hs : s ≤ gramGrid m J) (ht : t ≤ gramGrid m J) (ω : Ω) :
    gramZ S O m J' s t ω = gramZ S O m J s t ω := by
  unfold gramZ
  rw [← sum_range_add_sum_Ico _ hJ]
  suffices h : ∑ j ∈ Ico J J', (O (gramGrid m j) ω)ᵀ * (S (gramCell m j t) ω - S (gramCell m j s) ω) *
      O (gramGrid m j) ω = 0 by rw [h, add_zero]
  refine sum_eq_zero fun j hj => ?_
  have hj' := (gramGrid_mono m (mem_Ico.1 hj).1)
  rw [gramCell_of_le m j (ht.trans hj'), gramCell_of_le m j (hs.trans hj'), sub_self,
    Matrix.mul_zero, Matrix.zero_mul]

/-- The uniform partition of `[s, t]` into `N` steps, as in `stochSum`. -/
@[expose] noncomputable def gramUnif (s t : ℝ≥0) (N k : ℕ) : ℝ≥0 := s + k * (t - s) / N

theorem gramUnif_mono {s t : ℝ≥0} (N : ℕ) : Monotone (gramUnif s t N) := fun i j h => by
  unfold gramUnif; gcongr

theorem gramUnif_zero (s t : ℝ≥0) (N : ℕ) : gramUnif s t N 0 = s := by simp [gramUnif]

theorem gramUnif_last {s t : ℝ≥0} (hst : s ≤ t) {N : ℕ} (hN : 0 < N) : gramUnif s t N N = t := by
  unfold gramUnif
  rw [mul_div_cancel_left₀ _ (by positivity), add_tsub_cancel_of_le hst]

theorem gramUnif_step {s t : ℝ≥0} (hst : s ≤ t) (N k : ℕ) :
    (gramUnif s t N (k + 1) : ℝ) - gramUnif s t N k = ((t : ℝ) - s) / N := by
  simp only [gramUnif, NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_sub hst]
  push_cast; ring

end MatrixChaos
