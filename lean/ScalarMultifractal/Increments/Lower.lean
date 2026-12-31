module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import QuenchedIntermittency.Frozen.Defs.slopeEnergyMeasure
public import ScalarMultifractal.Increments.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.ProbB
import IntermittentField.Exponents.Quenched.Step4.ProbY
import IntermittentField.Exponents.Quenched.Trace
import QuenchedIntermittency.Ext.Inc.Radius
import QuenchedIntermittency.Lower.Cells.Index
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Faces
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Increments.Upper
import ScalarMultifractal.Pressure.Almost.CellFamily

/-!
# Lower bound of the deviations on enlarged cells

`sections/06-pressure.tex:178` (proof of Proposition 6.5(b), "Increments: lower bound"). If `μ_ξ(A_*) > 0`, a cell `U`
whose enlargement lies in `A_*` has `μ_ξ(U) > 0`. On the cells `I` of `U` of scale `-N` the energy inequalities give
`|𝔹_I ξ| ≤ C (N+3)^{18} 3^N σ_I`, with `σ_I` the normalized `L²` deviation of `u_ξ` from its mean on `9I`. Hence the
limit of the cell averages of `|𝔹_I ξ|^p` on `U` bounds `∑_I |I| σ_I^p` from below.
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg)
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

/-- A measure which charges `A_*` and not the faces of the cells charges a cell whose enlargement lies in `A_*`. -/
private theorem exists_inner_cell {ν : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), ν (frontier (cube (latticePt n z) n)) = 0) (hpos : 0 < ν (cube 0 (-2))) :
    ∃ (j : ℕ) (z : Fin d → ℤ), 2 ≤ j ∧ cube (latticePt (-(j : ℤ)) z) (-(j : ℤ) + 1) ⊆ cube 0 (-2) ∧
      0 < ν (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) := by
  set R : ℝ := 3 ^ (-2 : ℤ) / 2 with hR
  have hcov : cube (0 : Vec d) (-2) ⊆ ⋃ m : ℕ, Metric.closedBall 0 (R - 1 / ((m : ℝ) + 1)) := fun x hx ↦ by
    rw [Dimension.cube_eq_ball, mem_ball_zero_iff] at hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx : 0 < R - ‖x‖)
    exact Set.mem_iUnion.2 ⟨m, by rw [mem_closedBall_zero_iff]; linarith⟩
  obtain ⟨m, hm⟩ := exists_measure_pos_of_not_measure_iUnion_null (hpos.trans_le (measure_mono hcov)).ne'
  set K : Set (Vec d) := Metric.closedBall 0 (R - 1 / ((m : ℝ) + 1))
  have hKU : K ⊆ cube 0 (-2) := by
    rw [Dimension.cube_eq_ball]
    exact Metric.closedBall_subset_ball (by have : 0 < 1 / ((m : ℝ) + 1) := by positivity
                                            linarith)
  obtain ⟨n₀, hn₀⟩ := Cells.exists_scale_closure_cube_subset (isCompact_closedBall _ _) (cube_isDomain (0 : Vec d) (-2)).1
    hKU 1
  obtain ⟨j, hj2, hj⟩ : ∃ j : ℕ, 2 ≤ j ∧ -(j : ℤ) ≤ n₀ := ⟨2 + n₀.natAbs, by omega, by omega⟩
  have hK : ν (⋃ z : Fin d → ℤ, K ∩ cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) ≠ 0 := by
    refine (hm.trans_le (measure_mono_ae ?_)).ne'
    filter_upwards [Cells.ae_exists_mem_cube hfr] with x hx hxK
    obtain ⟨z, hz⟩ := hx (-(j : ℤ))
    exact Set.mem_iUnion.2 ⟨z, hxK, hz⟩
  obtain ⟨z, hz⟩ := exists_measure_pos_of_not_measure_iUnion_null hK
  obtain ⟨x, hxK, hxz⟩ := nonempty_of_measure_ne_zero hz.ne'
  exact ⟨j, z, hj2, subset_closure.trans (hn₀ _ hj _ ⟨x, subset_closure hxz, hxK⟩),
    hz.trans_le (measure_mono Set.inter_subset_right)⟩

/-- The energy inequalities on one cell, combined. -/
private theorem vecNorm_le_of_energy {b : Vec d} {C₁ C₂ L g q s o σ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hg : 0 < g) (hs : 0 < s) (hσ : 0 ≤ σ) (ho : o = s / 9 * σ) (h1 : vecNormSq b ≤ C₁ * L ^ 12 * g * q)
    (h2 : q ≤ C₂ * L ^ 24 * g⁻¹ * o ^ 2) : Book.Ch02.vecNorm b ≤ Real.sqrt (C₁ * C₂) * L ^ 18 * (s * σ) := by
  have h3 : vecNormSq b ≤ C₁ * C₂ * L ^ 36 * o ^ 2 := by
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    field_simp
  have h4 : o ^ 2 ≤ (s * σ) ^ 2 := by
    have h0 : 0 ≤ s * σ := by positivity
    rw [ho]
    nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

/-- A lower bound of a logarithmic rate, as a power. -/
private theorem three_rpow_le_of_lt_rate {X : ℝ≥0∞} {b s : ℝ} (hs : 0 < s)
    (h : (b : EReal) < ENNReal.log X * (((s * Real.log 3)⁻¹ : ℝ) : EReal)) : 3 ^ (b * s) ≤ X := by
  have h2 := (Inc.qiinc_logSlope_bounds_iff (r := 3 ^ (-s)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)) (x := X) (a := -b)).2.1 (by
      rw [Real.log_rpow (by norm_num), neg_mul, inv_neg, EReal.coe_neg, EReal.coe_neg, mul_neg, EReal.neg_le_neg_iff]
      exact h.le)
  rw [← Real.rpow_mul (by norm_num), neg_mul_neg, mul_comm, ← ENNReal.ofReal_rpow_of_pos (by norm_num),
    ENNReal.ofReal_ofNat] at h2
  exact h2

/-- **The deviations on enlarged cells, lower bound** (`sections/06-pressure.tex:178`), from the limit of the cell averages
of `|𝔹_I ξ|^p` on the cells `U` of `A_*` which are charged by `μ_ξ` (Theorem 3.6(b)). -/
theorem exists_ae_deviation_ge (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → 0 < slopeEnergyMeasure ξ (μ ω) (cube 0 (-2)) →
        ∀ p : ℝ, 0 < p → ∀ x : ℝ,
        (∀ (j : ℕ) (z : Fin d → ℤ), 2 ≤ j → cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) →
          0 < slopeEnergyMeasure ξ (μ ω) (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) →
          Tendsto (fun N : ℕ ↦ ENNReal.log (ENNReal.ofReal
              (cellAvg (cellIndex d (-((j : ℤ) + N)) (-(j : ℤ))) fun y ↦
                Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0
                  (latticePt (-(j : ℤ)) z + latticePt (-((j : ℤ) + N)) y) (-((j : ℤ) + N)) ω) ξ) ^ p)) *
              ((((j : ℝ) + N) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))) →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ S : Finset (Fin d → ℤ),
          (∀ y ∈ S, cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2 + 2) ⊆ cube 0 (-2)) ∧
          3 ^ ((x - p - ε) * N) ≤ ∑ y ∈ S, volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) *
            ENNReal.ofReal (normalizedL2On (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2)) fun v ↦
              inviscidSolution 0 ξ ω v -
                volumeAverage (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ) + 2)) (inviscidSolution 0 ξ ω)) ^ p := by
  obtain ⟨C₁, γ₁, hC₁, hγ₁, H₁⟩ := quenched_as_B d hd cstar hcstar
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H₂⟩ := quenched_as_Y d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, H₃⟩ := Cells.exists_ae_energyMeasureOf_faces d hd cstar hcstar
  refine ⟨min γ₁ (min γ₂ γ₃), by positivity, fun γ hγ hle M hM hrot μ hμ ↦ ?_⟩
  simp only [le_min_iff] at hle
  filter_upwards [H₁ γ hγ hle.1 M hM hrot μ hμ, H₂ γ hγ hle.2.1 M hM hrot μ hμ, H₃ γ hγ hle.2.2 M hM hrot μ hμ]
    with ω hB hY hF ξ hξ hpos p hp x hlim ε hε
  obtain ⟨hA, hF⟩ := hF
  obtain ⟨j, z, hj, hjs, hjpos⟩ := exists_inner_cell (hF (some ⟨ξ, hξ⟩)).2.1 hpos
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hUs : cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) ⊆ cube 0 (-2) :=
    (cube_subset_cube_of_norm (by
      rw [sub_self, norm_zero, zero_add]
      exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) zero_le_two)).trans hjs
  have hAD : cube (0 : Vec d) (-2) ⊆ cube 0 0 := cube_subset_cube_of_norm (by norm_num)
  set V := volume (cube (latticePt (-(j : ℤ)) z) (-(j : ℤ))) with hV
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  set k : ℝ := Real.sqrt (C₁ * C₂)
  have hrate := (hlim j z hj hUs hjpos).eventually (lt_mem_nhds
    (show ((x - ε / 2 : ℝ) : EReal) < x from EReal.coe_lt_coe_iff.2 (by linarith)))
  filter_upwards [(tendsto_sub_atTop_nat j).eventually hrate, hB, hY, eventually_ge_atTop (j + 4),
    quenched_poly_le_exp k (18 : ℕ) (ε / (4 * p)) (by positivity),
    eventually_mul_three_rpow_le (show x - 3 * ε / 4 < x - ε / 2 by linarith) (ENNReal.inv_ne_top.2 hV0) 0]
    with N hN1 hNB hNY hN hNp hNV
  obtain ⟨m, rfl⟩ : ∃ m, N = j + m := ⟨N - j, by omega⟩
  rw [Nat.add_sub_cancel_left] at hN1
  have hm : 4 ≤ m := by omega
  have hn : -((j + m : ℕ) : ℤ) = -((j : ℤ) + m) := by push_cast; ring
  have hs : ((j + m : ℕ) : ℝ) = (j : ℝ) + m := by push_cast; ring
  have hle : -((j : ℤ) + m) ≤ -(j : ℤ) := by omega
  have hN0 : (0 : ℝ) < (j : ℝ) + m := by have : (4 : ℝ) ≤ m := by exact_mod_cast hm
                                         positivity
  rw [hs, add_zero] at hNV
  rw [hs] at hNp
  rw [hn] at hNB hNY
  simp only [hn, hs] at hNB hNY ⊢
  set n : ℤ := -((j : ℤ) + m) with hndef
  set s : ℝ := (j : ℝ) + m with hsdef
  have hS := lowCellsOf_finite hle z
  have hSmem (y : Fin d → ℤ) (hy : y ∈ hS.toFinset) : cube (latticePt n y) (n + 2 + 2) ⊆ cube 0 (-2) := by
    have h1 : latticePt n y ∈ cube (latticePt (-(j : ℤ)) z) (-(j : ℤ)) := (Set.Finite.mem_toFinset hS).1 hy
    rw [Dimension.cube_eq_ball, mem_ball_iff_norm] at h1
    refine (cube_subset_cube_of_norm ?_).trans hjs
    have h2 : (3 : ℝ) ^ (n + 2 + 2) ≤ 3 ^ (-(j : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h5 : (0 : ℝ) < 3 ^ (-(j : ℤ)) := by positivity
    rw [zpow_add_one₀ (by norm_num)]
    linarith
  refine ⟨hS.toFinset, hSmem, ?_⟩
  set σ : (Fin d → ℤ) → ℝ := fun y ↦ normalizedL2On (cube (latticePt n y) (n + 2)) fun v ↦
    inviscidSolution 0 ξ ω v - volumeAverage (cube (latticePt n y) (n + 2)) (inviscidSolution 0 ξ ω) with hσ
  set G : Vec d → ℝ := fun c ↦ Book.Ch02.vecNorm (matVecMul (inviscidCellMatrix 0 c n ω) ξ) with hG
  have hG0 (c : Vec d) : 0 ≤ G c := Book.Ch02.vecNorm_nonneg _
  -- the energy inequalities on the cells of `U`
  have hcell (y : Fin d → ℤ) (hy : y ∈ hS.toFinset) :
      ENNReal.ofReal (G (latticePt n y) ^ p) ≤ 3 ^ ((p + ε / 4) * s) * ENNReal.ofReal (σ y) ^ p := by
    have h1 : y ∈ cellIndex d n 0 :=
      mem_cellIndex_iff_latticePt.2 (hAD (hUs ((Set.Finite.mem_toFinset hS).1 hy)))
    have h2 : cube (latticePt n y) (n + 2) ⊆ cube 0 0 :=
      ((cube_subset_cube_of_norm (by
        rw [sub_self, norm_zero, zero_add]
        exact div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) zero_le_two)).trans
          (hSmem y hy)).trans hAD
    have h4 : G (latticePt n y) ≤ k * (s + 3) ^ 18 * (3 ^ s * σ y) := by
      refine vecNorm_le_of_energy hC₁ hC₂ (by positivity) (g := 3 ^ (γ * s)) (by positivity) (by positivity)
        (normalizedL2On_nonneg _ _) ?_ (hNB y h1 ξ) ((hNY y h1 h2 ξ).trans_eq ?_)
        (o := cubeOscillation (cube (latticePt n y) (n + 2)) (n + 2) (inviscidSolution 0 ξ ω))
      · have e : (3 : ℝ) ^ (-(n + 2)) = 3 ^ s / 9 := by
          rw [show -(n + 2) = ((j + m : ℕ) : ℤ) - 2 by rw [hndef]; push_cast; ring, zpow_sub₀ (by norm_num), zpow_natCast,
            ← Real.rpow_natCast, hs]
          norm_num
        rw [cubeOscillation, e]
      · rw [Real.rpow_neg (by norm_num)]
    have h5 : G (latticePt n y) ≤ 3 ^ (s * (ε / (4 * p))) * (3 ^ s * σ y) := by
      refine h4.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)))
      simpa only [Real.rpow_natCast] using hNp
    rw [← ENNReal.ofReal_rpow_of_nonneg (hG0 _) hp.le]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h5) hp.le).trans_eq ?_
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_mul]
    congr 2
    field_simp
    ring
  -- the average over the cells of `U`
  have havg : 3 ^ ((x - ε / 2) * s) ≤ ENNReal.ofReal (cellAvg (lowCellsOf n (-(j : ℤ)) z) fun y ↦ G (latticePt n y) ^ p) := by
    rw [← Pressure.Almost.powerAvg_cellFun_lowCellsOf z _ n hle hG0 hp.le,
      Pressure.Almost.powerAvg_cellFun z _ n hle hG0 hp.le]
    exact three_rpow_le_of_lt_rate hN0 hN1
  have hsum := sum_volume_mul_ofReal_of_ncard (n := n) hS (lowCellsOf_ncard_pos hle z).ne' (V := V)
    (by rw [lowCellsOf_ncard hle, hV, volume_cube_eq_ncard_mul hle])
    (g := fun y ↦ G (latticePt n y) ^ p) fun y ↦ Real.rpow_nonneg (hG0 _) p
  have hfin : V * 3 ^ ((x - ε / 2) * s) ≤ 3 ^ ((p + ε / 4) * s) * ∑ y ∈ hS.toFinset,
      volume (cube (latticePt n y) n) * ENNReal.ofReal (σ y) ^ p := by
    refine (mul_le_mul' le_rfl havg).trans (hsum.symm.trans_le ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ (mul_le_mul' le_rfl (hcell y hy)).trans_eq ?_
    ring
  refine (ENNReal.mul_le_mul_iff_right (a := 3 ^ ((p + ε / 4) * s)) (ENNReal.rpow_pos (by norm_num) h3').ne'
    (ENNReal.rpow_ne_top_of_ne_zero h3 h3')).1 (le_trans ?_ hfin)
  rw [← ENNReal.rpow_add _ _ h3 h3', show (p + ε / 4) * s + (x - p - ε) * s = (x - 3 * ε / 4) * s by ring]
  calc (3 : ℝ≥0∞) ^ ((x - 3 * ε / 4) * s) = V * (V⁻¹ * 3 ^ ((x - 3 * ε / 4) * s)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hNV

end ScalarMultifractal.Increments
