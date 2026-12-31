module

public import QuenchedIntermittency.Lower.Cells.Index
public import ScalarMultifractal.Levels.OneParent.Children
public import ScalarMultifractal.Levels.OneParent.Regions
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Exponents.Dimension.Cells
import QuenchedIntermittency.Lower.Main.GoodScale

/-!
# The children from the partition sums near one surface

Source: `sections/07-levels.tex:120-133` (proof of Proposition 7.5, Steps 5 and 6). The sum of `a^b` runs over the
cells of the good cell `Q ⊆ U` and those of `a^{b ± ε}` over the cells of `U`; the neighbours of the cells of `Q` are
cells of `U`. All losses are at most `3^{θL}` with `θ` small compared with `ε δ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.TwoLevel IntermittentField QuenchedIntermittency
open ScalarMultifractal.Levels.Surfaces

namespace ScalarMultifractal.Levels.OneParent

open Parent

variable {d : ℕ}

/-- The point of a cell near a surface and a cube of scale `n + 4` around it. -/
private theorem closure_cube_subset (hd : 1 ≤ d) {c P : Vec d} {m j : ℕ} (hj : j ≤ m) {z : Fin d → ℤ}
    (hz : |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m)
    (hP : P ∈ cube (latticePt (boxScale d m) z) (boxScale d m)) {n : ℤ} (hn : n ≤ boxScale d m) :
    closure (cube P (n + 4)) ⊆ cube c (3 - (m : ℤ)) := by
  rw [Dimension.closure_cube_eq]
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [mem_cube_iff_norm_sub_lt] at hP ⊢
  have h1 := zpow_boxScale_le_cell hd m
  have h2 := surfaceRadius_le hj
  have h3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ boxScale d m := zpow_le_zpow_right₀ (by norm_num) hn
  have h4 : (0 : ℝ) < (3 : ℝ) ^ (-(m : ℤ)) := by positivity
  have h5 := norm_add₃_le (a := x - P) (b := P - latticePt (boxScale d m) z) (c := latticePt (boxScale d m) z - c)
  rw [show x - P + (P - latticePt (boxScale d m) z) + (latticePt (boxScale d m) z - c) = x - c by abel] at h5
  rw [zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (4 : ℤ) = 81 by norm_num] at hx
  rw [show (3 : ℤ) - m = -(m : ℤ) + 3 by ring, zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (3 : ℤ) = 27 by norm_num]
  linarith [(abs_le.1 hz).2]

/-- `3^{a L} ≤ 3^{b L}`. -/
private theorem pow_mono {a b : ℝ} (L : ℕ) (h : a ≤ b) : (3 : ℝ) ^ (a * L) ≤ (3 : ℝ) ^ (b * L) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)

/-- **The children from the partition sums.** -/
theorem hasChildren_of_partition {μ : Measure (Vec d)} [IsFiniteMeasure μ] (hd : 1 ≤ d) {c : Vec d} {m j : ℕ} (hj : j ≤ m)
    (hnull : ∀ z : Fin d → ℤ, μ (frontier (cube (latticePt (childScale m) z) (childScale m))) = 0)
    (hI : μ (cube c (-(m : ℤ))) ≠ 0) (hnv : childScale m ≤ boxScale d m) {z : Fin d → ℤ}
    (hz : |‖latticePt (boxScale d m) z - c‖ - surfaceRadius m j| ≤ 5 * (3 : ℝ) ^ boxScale d m) {l : ℤ} {i : Fin d → ℤ} (hnl : childScale m ≤ l) {b₀ : ℕ}
    (hsub : cube (latticePt l i) (l + 2 + b₀) ⊆ cube (latticePt (boxScale d m) z) (boxScale d m)) {b ε r t δ θ Tb T₁ T₂ : ℝ} {N J : ℕ}
    (hε : 0 < ε) (hb : 0 < b - ε) (hT₁ : Tb - ε * t - ε * (δ / 4) ≤ T₁) (hT₂ : Tb + ε * t - ε * (δ / 4) ≤ T₂)
    (hθ : 5 * θ ≤ 3 / 4 * (ε * δ)) (hr : r + 3 * θ ≤ b * t - b * δ - Tb)
    (h₁ : ∑ i ∈ (lowCellsOf_finite hnv z).toFinset, ((μ (cube (latticePt (childScale m) i) (childScale m))).toReal /
      (μ (cube c (-(m : ℤ)))).toReal) ^ (b - ε) ≤ (3 : ℝ) ^ ((2 * θ - T₁) * parentDepth m))
    (h₂ : ∑ i ∈ (lowCellsOf_finite hnv z).toFinset, ((μ (cube (latticePt (childScale m) i) (childScale m))).toReal /
      (μ (cube c (-(m : ℤ)))).toReal) ^ (b + ε) ≤ (3 : ℝ) ^ ((2 * θ - T₂) * parentDepth m))
    (h₃ : (3 : ℝ) ^ ((-Tb - 2 * θ) * parentDepth m) ≤ ∑ i ∈ (lowCellsOf_finite hnl i).toFinset,
      ((μ (cube (latticePt (childScale m) i) (childScale m))).toReal / (μ (cube c (-(m : ℤ)))).toReal) ^ b)
    (hN : 4 * ((2 * N + 1) ^ d * 82 ^ d : ℝ) ≤ (3 : ℝ) ^ (θ * parentDepth m)) (hJ : (3 : ℝ) ^ (2 * δ * parentDepth m) < 2 ^ J)
    (hJN : 40 * J ≤ N) (hNl : N * (3 : ℝ) ^ childScale m ≤ (3 : ℝ) ^ l) :
    HasChildren μ c m r t δ (1 / 2 * doublingConst d) := by
  set L := parentDepth m
  set n := childScale m
  have h3 (t : ℝ) : 0 < (3 : ℝ) ^ t := by positivity
  have hcnt : 1 ≤ ((2 * N + 1) ^ d : ℝ) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have h82 : 1 ≤ (82 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have h41 : 4 * ((2 * N + 1) ^ d : ℝ) ≤ (3 : ℝ) ^ (θ * L) := le_trans (by nlinarith) hN
  have h40 : (4 : ℝ) ≤ (3 : ℝ) ^ (θ * L) := le_trans (by linarith) h41
  have hrpow (a e : ℝ) : ((3 : ℝ) ^ (a * L)) ^ e = (3 : ℝ) ^ (a * e * L) := by
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  -- the neighbours of the cells of the good cell are cells of `U`
  have hnb (y : Fin d → ℤ) (hy : y ∈ (lowCellsOf_finite hnl i).toFinset) (w : Fin d → ℤ) (hw : w ∈ offsets d N) :
      latticePt n (y + w) ∈ cube (latticePt (boxScale d m) z) (boxScale d m) := by
    refine hsub ((chainA_cube_subset _ (by omega : l + 2 ≤ l + 2 + b₀)) ?_)
    have h4 := mem_cube_iff_norm_sub_lt.1 (show latticePt n y ∈ cube (latticePt l i) l from (show y ∈ lowCellsOf n l i from (Set.Finite.mem_toFinset _).1 hy))
    have h5 : ‖latticePt n w‖ ≤ N * (3 : ℝ) ^ n := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
      have h6 : |w k| ≤ (N : ℤ) := mem_offsets.1 hw k
      have h7 : |(w k : ℝ)| ≤ N := by exact_mod_cast h6
      rw [latticePt, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ n), mul_comm]
      gcongr
    rw [mem_cube_iff_norm_sub_lt, latticePt_add, add_sub_right_comm, zpow_add₀ three_ne_zero, show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num]
    have h8 : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
    linarith [norm_add_le (latticePt n y - latticePt l i) (latticePt n w)]
  refine hasChildren_of_sums hnull hI hε hb (N := N) (J := J) (S := (lowCellsOf_finite hnl i).toFinset) (S' := (lowCellsOf_finite hnv z).toFinset)
    (fun y hy w hw ↦ (Set.Finite.mem_toFinset _).2 (hnb y hy w hw)) (fun y hy w hw ↦ closure_cube_subset hd hj hz (hnb y hy w hw) hnv)
    h₁ h₂ h₃ ?_ ?_ ?_ hJN ?_
  · rw [← neg_mul, hrpow, ← Real.rpow_add (by norm_num), le_div_iff₀ (by norm_num)]
    calc _ ≤ (3 : ℝ) ^ (-(t + δ) * ε * L + (2 * θ - T₁) * L) * (3 : ℝ) ^ (θ * L) := by gcongr
      _ = (3 : ℝ) ^ ((-(t + δ) * ε + (2 * θ - T₁) + θ) * L) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ _ := pow_mono L (by linarith)
  · rw [← neg_mul, hrpow, le_div_iff₀ (by norm_num)]
    calc _ = (3 : ℝ) ^ (-(t - δ) * -ε * L) * (4 * ((2 * N + 1) ^ d : ℝ)) * (3 : ℝ) ^ ((2 * θ - T₂) * L) := by ring
      _ ≤ (3 : ℝ) ^ (-(t - δ) * -ε * L) * (3 : ℝ) ^ (θ * L) * (3 : ℝ) ^ ((2 * θ - T₂) * L) := by gcongr
      _ = (3 : ℝ) ^ ((-(t - δ) * -ε + θ + (2 * θ - T₂)) * L) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ _ := pow_mono L (by linarith)
  · calc _ = (3 : ℝ) ^ (2 * δ * L) * (3 : ℝ) ^ (-((t + δ) * L)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ < _ := by gcongr
  · rw [← neg_mul (t - δ), hrpow]
    calc _ ≤ (3 : ℝ) ^ (θ * L) / 4 * (3 : ℝ) ^ (r * L) := by gcongr; linarith
      _ ≤ (3 : ℝ) ^ (θ * L) / 2 * (3 : ℝ) ^ (r * L) := by gcongr; norm_num
      _ = (3 : ℝ) ^ ((θ + r) * L) / 2 := by rw [add_mul, Real.rpow_add (by norm_num)]; ring
      _ ≤ (3 : ℝ) ^ ((-Tb - 2 * θ + -(t - δ) * -b) * L) / 2 := by gcongr ?_ / 2; exact pow_mono L (by linarith)
      _ = _ := by rw [add_mul, Real.rpow_add (by norm_num)]; ring

end ScalarMultifractal.Levels.OneParent
