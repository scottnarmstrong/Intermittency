module

public import AnomalousScaling.Frozen.cube_isDomain
public import MatrixChaos.Frozen.Defs.exactLevelSet
public import ScalarMultifractal.Thin.Trees.Dimension
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Dimension.Cells
import MatrixChaos.Spectra.Addresses.Radii
import ScalarMultifractal.Cells.Cover

/-! # The local dimension on a tree of cells (Lemma 9.11, (a))

Source: `sections/09-thin.tex:129`. If the cells `P` of scale `n = r - gM` of a tree satisfy
`c 3^{αn} ≤ μ(P)` and `μ(3^{b+2} P) ≤ C 3^{αn}`, then `μ(B(x, ρ))` is comparable to `ρ^α` at each
point `x` of the tree, and the local dimension of `μ` at `x` is `α`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling IntermittentField MatrixChaos MatrixChaos.Spectra.Addresses
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Trees

variable {d : ℕ}

/-- A constant is absorbed by a small power. -/
theorem eventually_const_mul_rpow_le (C : ℝ) {s t : ℝ} (h : t < s) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), C * ρ ^ s ≤ ρ ^ t := by
  have h1 : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (s - t)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((Real.continuousAt_rpow_const 0 (s - t) (Or.inr (sub_pos.2 h).le)).tendsto).const_mul C
    rw [Real.zero_rpow (sub_pos.2 h).ne', mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (eventually_le_nhds one_pos), self_mem_nhdsWithin] with ρ h2 (h0 : 0 < ρ)
  calc C * ρ ^ s = C * ρ ^ (s - t) * ρ ^ t := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel]
    _ ≤ 1 * ρ ^ t := by gcongr
    _ = ρ ^ t := one_mul _

/-- Two sided bounds of the masses of the balls give the local dimension. -/
theorem localDim_eq_of_ballMass {μ : Measure (Vec d)} {x : Vec d} {α c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c * ρ ^ α) ≤ μ (Metric.ball x ρ) ∧
      μ (Metric.ball x ρ) ≤ ENNReal.ofReal (C * ρ ^ α)) :
    lowerLocalDim μ x = α ∧ upperLocalDim μ x = α := by
  have h1 : (α : EReal) ≤ lowerLocalDim μ x := by
    refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    refine le_lowerLocalDim_of_eventually_ballMass_le (μ := μ) (x := x) ?_
    filter_upwards [h, eventually_const_mul_rpow_le C (EReal.coe_lt_coe_iff.1 ht), self_mem_nhdsWithin]
      with ρ h2 h3 (h0 : 0 < ρ)
    rw [ENNReal.ofReal_rpow_of_pos h0]
    exact h2.2.trans (ENNReal.ofReal_le_ofReal h3)
  have h2 : upperLocalDim μ x ≤ α := by
    refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ ?_
    refine upperLocalDim_le_of_eventually_rpow_le_ballMass (μ := μ) (x := x) ?_
    filter_upwards [h, eventually_const_mul_rpow_le c⁻¹ (EReal.coe_lt_coe_iff.1 ht), self_mem_nhdsWithin]
      with ρ h2 h3 (h0 : 0 < ρ)
    rw [ENNReal.ofReal_rpow_of_pos h0]
    refine (ENNReal.ofReal_le_ofReal ?_).trans h2.1
    rwa [inv_mul_le_iff₀ hc] at h3
  have h3 : lowerLocalDim μ x ≤ upperLocalDim μ x := liminf_le_limsup
  exact ⟨(h3.trans h2).antisymm h1, h2.antisymm (h1.trans h3)⟩

/-- A ratio between `1` and `3^M` changes a power by a bounded factor. -/
theorem rpow_le_of_ratio {a u v : ℝ} (hu : 0 < u) (hv : 0 < v) {M : ℕ} (h1 : u ≤ 3 ^ M * v)
    (h2 : v ≤ 3 ^ M * u) : u ^ a ≤ 3 ^ (M * |a|) * v ^ a := by
  have h3 : u ^ a = (u / v) ^ a * v ^ a := by rw [← Real.mul_rpow (by positivity) hv.le, div_mul_cancel₀ _ hv.ne']
  have h0 : 0 < u / v := by positivity
  rw [h3]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h4 : u / v ≤ 3 ^ M := (div_le_iff₀ hv).2 h1
  have h5 : (u / v)⁻¹ ≤ 3 ^ M := by rw [inv_div]; exact (div_le_iff₀ hu).2 h2
  obtain ha | ha := le_total 0 a
  · rw [abs_of_nonneg ha]
    exact Real.rpow_le_rpow h0.le h4 ha
  · rw [abs_of_nonpos ha, ← neg_neg a, Real.rpow_neg h0.le, ← Real.inv_rpow h0.le, neg_neg]
    exact Real.rpow_le_rpow (by positivity) h5 (by linarith)

/-- The generation of the tree at a small radius. -/
theorem exists_generation (r : ℤ) {M : ℕ} (hM : 1 ≤ M) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 3 ^ r) :
    ∃ g : ℕ, (3 : ℝ) ^ (r - (g + 1 : ℕ) * M) < ρ ∧ ρ ≤ (3 : ℝ) ^ (r - g * M) := by
  have hn (g : ℕ) : (3 : ℝ) ^ (r - g * M) = ((3 : ℝ)⁻¹ ^ M) ^ g * 3 ^ r := by
    rw [zpow_sub₀ (by norm_num), ← pow_mul, inv_pow, div_eq_mul_inv, mul_comm M g, ← zpow_natCast]
    push_cast
    ring
  obtain ⟨g, h2, h3⟩ := exists_nat_pow_near_of_lt_one (x := ρ / 3 ^ r) (by positivity)
    (by rwa [div_le_one (by positivity)]) (y := (3 : ℝ)⁻¹ ^ M) (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  exact ⟨g, by rwa [hn, ← lt_div_iff₀ (by positivity)], by rwa [hn, ← div_le_iff₀ (by positivity)]⟩

/-- Successive generations differ by the factor `3^M`. -/
theorem zpow_generation (r : ℤ) (M g : ℕ) :
    (3 : ℝ) ^ (r - g * M) = 3 ^ M * 3 ^ (r - (g + 1 : ℕ) * M) := by
  rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1
  push_cast
  ring

/-- **The points of the tree have the local dimension `α`.** -/
theorem treeSet_subset_exactLevelSet {μ : Measure (Vec d)} {r : ℤ} {M b : ℕ} (hM : 1 ≤ M)
    {zR : Fin d → ℤ} {Tr : ℕ → Finset (Fin d → ℤ)} (h0 : Tr 0 = {zR})
    (hR : closure (cube (latticePt r zR) r) ⊆ cube 0 (-2)) {α c C : ℝ} (hc : 0 < c)
    (hlow : ∀ g : ℕ, ∀ y ∈ Tr g, ENNReal.ofReal (c * ((3 : ℝ) ^ (r - g * M)) ^ α) ≤
      μ (cube (latticePt (r - g * M) y) (r - g * M)))
    (hup : ∀ g : ℕ, ∀ y ∈ Tr g, μ (cube (latticePt (r - g * M) y) (r - g * M + b + 2)) ≤
      ENNReal.ofReal (C * ((3 : ℝ) ^ (r - g * M)) ^ α)) :
    treeSet r M Tr ⊆ exactLevelSet μ α (cube 0 (-2)) (cube_isDomain 0 (-2)).1 := by
  intro x hx
  have hxg (g : ℕ) : ∃ y ∈ Tr g, x ∈ closure (cube (latticePt (r - g * M) y) (r - g * M)) := by
    simpa using Set.mem_iInter.1 hx g
  refine ⟨hR ?_, localDim_eq_of_ballMass (c := c * (3 ^ (M * |α|))⁻¹) (C := |C| * 3 ^ (M * |α|))
    (by positivity) ?_⟩
  · obtain ⟨y, hy, hy'⟩ := hxg 0
    rw [h0, Finset.mem_singleton] at hy
    simpa [hy] using hy'
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 3 ^ r by positivity)] with ρ hρ
  obtain ⟨g, h1, h2⟩ := exists_generation r hM hρ.1 hρ.2
  have h3 := zpow_generation r M g
  have hM1 : (1 : ℝ) ≤ 3 ^ M := one_le_pow₀ (by norm_num)
  constructor
  · obtain ⟨y, hy, hy'⟩ := hxg (g + 1)
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hlow (g + 1) y hy).trans (measure_mono ?_))
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      rw [inv_mul_le_iff₀ (by positivity)]
      exact rpow_le_of_ratio hρ.1 (by positivity) (h2.trans_eq h3) (h1.le.trans (le_mul_of_one_le_left hρ.1.le hM1))
    · exact subset_closure.trans ((Cells.closure_cube_subset_closedBall hy').trans
        (Metric.closedBall_subset_ball h1))
  · obtain ⟨y, hy, hy'⟩ := hxg g
    refine (measure_mono ?_).trans ((hup g y hy).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Dimension.cube_eq_ball]
      rw [Dimension.closure_cube_eq, Metric.mem_closedBall] at hy'
      refine Metric.ball_subset_ball' ?_
      have h4 : (3 : ℝ) ^ (r - g * M + 2) ≤ 3 ^ (r - g * M + b + 2) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_add₀ (by norm_num)] at h4
      have h5 : (0 : ℝ) < 3 ^ (r - g * M) := by positivity
      norm_num at h4
      linarith
    · rw [mul_assoc]
      refine mul_le_mul (le_abs_self C) (rpow_le_of_ratio (by positivity) hρ.1 (h3.trans_le ?_) ?_)
        (by positivity) (abs_nonneg C)
      · gcongr
      · exact h2.trans (le_mul_of_one_le_left (by positivity) hM1)

end ScalarMultifractal.Thin.Trees
