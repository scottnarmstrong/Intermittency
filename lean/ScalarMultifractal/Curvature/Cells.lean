module

public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Convex.Stieltjes.Measure
public import ScalarMultifractal.Curvature.LogPartition
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.TwoLevel.Window.Objects
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Curvature.Vague

/-! # The normalized variances converge vaguely to the curvature of the pressure

Let `ρ` be a finite measure with `ρ(A_*) > 0` whose partition exponents converge on `J` to
`d(q - 1) - m(q)`, `m` convex. The functions `(n log 3)⁻¹ log ∑_Q P_n(Q)^q + d(q - 1)` are convex and
converge to `m` on `J`, so the measures `(n log 3)⁻¹ v_n(q) dq` converge vaguely on `J` to `m''`
(`sections/10-typical.tex:62-64`, Steps 1 and 2). -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Curvature

open Convex.Stieltjes

variable {d : ℕ}

/-- `log ∑_Q ρ(Q)^q = q log m + log ∑_Q P(Q)^q` for `P(Q) = ρ(Q)/m`. -/
private theorem log_sum_rpow {𝒬 : Finset (Set (Vec d))} {ρ : Measure (Vec d)} {m : ℝ≥0∞}
    (hm : 0 < m) (hm' : m ≠ ∞)
    (hP : (∀ Q ∈ 𝒬, ρ Q / m ≤ 1) ∧ ∃ Q ∈ 𝒬, 0 < ρ Q / m) {q : ℝ} (hq : 0 < q) :
    ENNReal.log (∑ Q ∈ 𝒬, ρ Q ^ q) =
      ((q * Real.log m.toReal + Real.log (partitionSum 𝒬 (fun Q ↦ ρ Q / m) q) : ℝ) : EReal) := by
  classical
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos hm.ne' hm'
  have hZ := partitionSum_pos ⟨_, hP⟩ q
  have h1 : ∑ Q ∈ 𝒬, (ρ Q / m) ^ q = ENNReal.ofReal (partitionSum 𝒬 (fun Q ↦ ρ Q / m) q) := by
    rw [partitionSum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      Finset.sum_filter_of_ne fun Q _ h ↦ ?_]
    · refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal ((hP.1 Q hQ).trans_lt ENNReal.one_lt_top).ne]
    · refine pos_iff_ne_zero.2 fun h0 ↦ h ?_
      rw [h0, ENNReal.toReal_zero, Real.zero_rpow hq.ne', ENNReal.ofReal_zero]
  have h2 : ∑ Q ∈ 𝒬, ρ Q ^ q =
      ENNReal.ofReal (m.toReal ^ q * partitionSum 𝒬 (fun Q ↦ ρ Q / m) q) := by
    rw [ENNReal.ofReal_mul (by positivity), ← h1, ← ENNReal.ofReal_rpow_of_nonneg hm0.le hq.le,
      ENNReal.ofReal_toReal hm', Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.mul_div_cancel hm.ne' hm']
  rw [h2, ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul (by positivity) hZ.ne',
    Real.log_rpow hm0]

/-- The partition exponents converge on `J` to `d(q - 1) - m(q)`. -/
private theorem tendsto_logPartition {ρ : Measure (Vec d)} [IsFiniteMeasure ρ]
    (hA : 0 < ρ (cube 0 (-2))) {q x : ℝ} (hq : 0 < q)
    (hP : ∀ k : ℕ, (∀ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega),
        ρ Q / ρ (cube 0 (-2)) ≤ 1) ∧
      ∃ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega), 0 < ρ Q / ρ (cube 0 (-2)))
    (hlim : Tendsto (fun N : ℕ ↦ partitionExponent ρ q
        (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
        (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
      (𝓝 (((d : ℝ) * (q - 1) - x : ℝ) : EReal))) :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) * Real.log 3)⁻¹ * Real.log (partitionSum
        (cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega))
        (fun Q ↦ ρ Q / ρ (cube 0 (-2))) q) + d * (q - 1)) atTop (𝓝 x) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set Λ := Real.log (ρ (cube 0 (-2))).toReal
  set L : ℕ → ℝ := fun k ↦ Real.log (partitionSum
        (cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega)) (fun Q ↦ ρ Q / ρ (cube 0 (-2))) q)
  have h1 : Tendsto (fun k : ℕ ↦ -(q * Λ + L k) / (((k : ℝ) + 3) * Real.log 3)) atTop
      (𝓝 (d * (q - 1) - x)) := by
    refine EReal.tendsto_coe.1 (((tendsto_add_atTop_iff_nat 1).2 hlim).congr fun k ↦ ?_)
    have e : cubeCells (d := d) 0 (-2) (-(((k + 1 : ℕ) : ℤ) + 2)) (by omega) =
        cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega) := by
      congr 1
    simp only [partitionExponent, e]
    rw [log_sum_rpow hA (measure_ne_top _ _) (hP k) hq, ← EReal.coe_neg, ← EReal.coe_div]
    congr 3
    push_cast
    ring
  have h2 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h4 := ((h1.mul ((h2.const_mul 2).const_add 1)).neg.sub
    (h2.const_mul (q * Λ / Real.log 3))).add_const ((d : ℝ) * (q - 1))
  refine (h4.congr fun k ↦ ?_).trans_eq (by congr 1; ring)
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

/-- If the partition exponents have a finite limit at one order, some cell of every scale has a positive
mass. -/
private theorem exists_cell_pos {ρ : Measure (Vec d)} {q x : ℝ} (hq : 0 < q)
    (hlim : Tendsto (fun N : ℕ ↦ partitionExponent ρ q
        (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
        (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop (𝓝 (x : EReal)))
    (k : ℕ) : ∃ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega), 0 < ρ Q := by
  by_contra! h
  obtain ⟨N, hN, hkN⟩ := ((hlim.eventually_lt_const (EReal.coe_lt_top x)).and
    (eventually_ge_atTop (k + 1))).exists
  refine hN.ne ?_
  have h0 : ∑ Q ∈ cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega), ρ Q ^ q = 0 := by
    refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    obtain ⟨w, hw, hQw⟩ := Cells.exists_parent_of_mem_cubeCells (j := -((k : ℤ) + 3)) (by omega)
      (by omega) hQ
    rw [measure_mono_null (Cells.subset_of_mem_cubeCells hQw) (nonpos_iff_eq_zero.1 (h _ hw)),
      ENNReal.zero_rpow_of_pos hq]
  rw [partitionExponent, h0, ENNReal.log_zero, EReal.neg_bot]
  exact EReal.top_div_of_pos_ne_top (by exact_mod_cast by positivity) (EReal.coe_ne_top _)

/-- **Vague convergence of the normalized variances** to the second derivative of `m`. -/
theorem tendsto_tiltedLogVariance (ρ : Measure (Vec d)) [IsFiniteMeasure ρ] {q0 q1 : ℝ}
    (h0 : 0 < q0) (h01 : q0 < q1) {m : ℝ → ℝ} (hm : ConvexOn ℝ (Set.Ioo q0 q1) m)
    (hlim : ∀ (q : ℝ) (hq : 0 < q), q ∈ Set.Ioo q0 q1 → Tendsto (fun N : ℕ ↦ partitionExponent ρ q
        (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
        (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop
      (𝓝 (((d : ℝ) * (q - 1) - m q : ℝ) : EReal)))
    (hA : 0 < ρ (cube 0 (-2))) :
    ∃ hPn : ∀ k : ℕ, (∀ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega),
        ρ Q / ρ (cube 0 (-2)) ≤ 1) ∧
      ∃ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega), 0 < ρ Q / ρ (cube 0 (-2)),
      ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo q0 q1 →
        (∀ k : ℕ, Integrable fun q ↦ φ q * ((((k : ℝ) + 1) * Real.log 3)⁻¹ *
          tiltedLogVariance (cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega))
            ⟨fun Q ↦ ρ Q / ρ (cube 0 (-2)), hPn k⟩ q)) ∧
        Tendsto (fun k : ℕ ↦ ∫ q, φ q * ((((k : ℝ) + 1) * Real.log 3)⁻¹ *
          tiltedLogVariance (cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega))
            ⟨fun Q ↦ ρ Q / ρ (cube 0 (-2)), hPn k⟩ q)) atTop
          (𝓝 (∫ q, φ q ∂secondDerivMeasure hm)) := by
  have hfin : ρ (cube 0 (-2)) ≠ ∞ := measure_ne_top _ _
  obtain ⟨q, hq⟩ := exists_between h01
  have hPn (k : ℕ) : (∀ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega),
        ρ Q / ρ (cube 0 (-2)) ≤ 1) ∧
      ∃ Q ∈ cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega), 0 < ρ Q / ρ (cube 0 (-2)) := by
    refine ⟨fun Q hQ ↦ ENNReal.div_le_of_le_mul ?_, ?_⟩
    · rw [one_mul]
      simpa only [TwoLevel.latticePt_zero] using measure_mono (μ := ρ) (Cells.subset_of_mem_cubeCells hQ)
    · obtain ⟨Q, hQ, h⟩ := exists_cell_pos (h0.trans hq.1) (hlim q (h0.trans hq.1) hq) k
      exact ⟨Q, hQ, ENNReal.div_pos h.ne' hfin⟩
  refine ⟨hPn, fun φ hφ hc hJ ↦ ?_⟩
  have hc0 (k : ℕ) : 0 ≤ (((k : ℝ) + 1) * Real.log 3)⁻¹ := by
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    positivity
  let v (k : ℕ) (q : ℝ) : ℝ := (((k : ℝ) + 1) * Real.log 3)⁻¹ *
    tiltedLogVariance (cubeCells (d := d) 0 (-2) (-((k : ℤ) + 3)) (by omega)) ⟨_, hPn k⟩ q
  have hv (k : ℕ) : Continuous (v k) := (continuous_tiltedLogVariance _).const_mul _
  have hv0 (k : ℕ) (q : ℝ) : 0 ≤ v k q := mul_nonneg (hc0 k) (tiltedLogVariance_nonneg _ q)
  have hd1 (k : ℕ) (q : ℝ) := ((hasDerivAt_log_partitionSum ⟨_, hPn k⟩ q).const_mul
    (((k : ℝ) + 1) * Real.log 3)⁻¹).add (((hasDerivAt_id q).sub_const 1).const_mul (d : ℝ))
  have hd2 (k : ℕ) (q : ℝ) := ((hasDerivAt_tiltedLogMean ⟨_, hPn k⟩ q).const_mul
    (((k : ℝ) + 1) * Real.log 3)⁻¹).add_const ((d : ℝ) * 1)
  have hg (k : ℕ) := convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioo q0 q1)
    (fun q _ ↦ (hd1 k q).continuousAt.continuousWithinAt) (fun q _ ↦ (hd1 k q).hasDerivWithinAt)
    (fun q _ ↦ (hd2 k q).hasDerivWithinAt) (fun q _ ↦ hv0 k q)
  refine ⟨fun k ↦ (hφ.mul (hv k)).integrable_of_hasCompactSupport hc.mul_right, ?_⟩
  refine (tendsto_integral_secondDerivMeasure hm hg (fun q hq ↦ ?_) hφ hc hJ).congr fun k ↦
    integral_secondDerivMeasure_eq (hg k) (hd1 k) (hd2 k) (hv k) (hv0 k) hJ
  exact tendsto_logPartition hA (h0.trans hq.1) hPn (hlim q (h0.trans hq.1) hq)

end ScalarMultifractal.Curvature
