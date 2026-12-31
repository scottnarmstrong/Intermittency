module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import ScalarMultifractal.Frozen.Defs.traceMeasure
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Quenched.Prob
import QuenchedIntermittency.Common.Rates.LogRateMul
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Dimension.Lower.TraceMoment
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # Almost sure bounds for the cell masses near a compact subset of `D` (Theorem 3.1(b))

Source: `sections/05-dimension.tex:67`. Markov's inequality and the Borel–Cantelli lemma turn the moment bound of
`trace_moment_interior` into `∑_Q τ_K(Q)^q ≤ 3^{-(d(q-1) - μ_q - u)N}` for large `N`, where `τ_K` is the restriction of
`τ` to the closed cube `K = [-1/2 + 3^{-k-1}, 1/2 - 3^{-k-1}]^d` and the sum is over all lattice cells of scale `-N`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Dimension.Lower

variable {d : ℕ}

/-- `log₃ x_k / (k+2) → s` with `s < s'` gives `x_k ≤ 3^{s'(k+2)}` for large `k`. -/
private theorem eventually_le_of_tendsto_logb {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {s s' : ℝ} (hs : s < s')
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (x k) / ((k : ℝ) + 2)) atTop (𝓝 s)) :
    ∀ᶠ k : ℕ in atTop, x k ≤ (3 : ℝ) ^ (s' * ((k : ℝ) + 2)) := by
  filter_upwards [h.eventually (gt_mem_nhds hs)] with k hk
  rcases (hx k).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [div_lt_iff₀ (by positivity)] at hk
    exact ((Real.logb_lt_iff_lt_rpow (by norm_num) h0).1 hk).le

/-- A lattice cell which meets a subset of `D` is a cell of `D`. -/
private theorem mem_cellIndex_of_inter {N : ℕ} {w : Fin d → ℤ} {K : Set (Vec d)} (hK : K ⊆ cube 0 0)
    (h : (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ)) ∩ K).Nonempty) : w ∈ cellIndex d (-(N : ℤ)) 0 := by
  obtain ⟨x, hxw, hxK⟩ := h
  have h0 : latticePt 0 (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero 0
  have hsub := Cells.cube_subset_of_mem (j := 0) (w := 0) (by omega) (by rw [h0]; exact hK hxK) hxw
  rw [h0] at hsub
  have hc := hsub (Cells.latticePt_mem_cube (-(N : ℤ)) w)
  rw [← zero_add (latticePt (-(N : ℤ)) w)] at hc
  exact TwoLevel.two_window_grid_centre_mem_iff.1 hc

/-- The closed cube `[-1/2 + 3^{-k-1}, 1/2 - 3^{-k-1}]^d` lies in `D`. -/
private theorem closedBall_subset_unit (k : ℕ) :
    Metric.closedBall (0 : Vec d) (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1))) ⊆ cube 0 0 := by
  rw [IntermittentField.Dimension.cube_eq_ball, zpow_zero]
  exact Metric.closedBall_subset_ball (sub_lt_self _ (by positivity))

/-- The masses of all lattice cells for the restriction of `τ` to the closed cube of index `k` are bounded by those of
`trace_moment_interior`. -/
private theorem tsum_restrict_le {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef)
    (k N : ℕ) {q : ℝ} (hq : 0 < q) :
    ∑' w : Fin d → ℤ, (traceMeasure A hA).restrict (Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1))))
        (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ))) ^ q ≤
      ∑ᶠ y ∈ {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩
          Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1)))).Nonempty},
        ENNReal.ofReal (Matrix.trace (A (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))))) ^ q := by
  set K : Set (Vec d) := Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1))) with hK
  have hT : {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩ K).Nonempty}.Finite :=
    (finite_cellIndex d (-(N : ℤ)) 0).subset fun _ h ↦ h.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hT, tsum_eq_sum (s := hT.toFinset) fun w hw ↦ ?_]
  · refine Finset.sum_le_sum fun w _ ↦ ENNReal.rpow_le_rpow ?_ hq.le
    rw [← traceMeasure_apply hA (measurableSet_cube _ _)]
    exact Measure.restrict_apply_le _ _
  · have he : cube (latticePt (-(N : ℤ)) w) (-(N : ℤ)) ∩ K = ∅ := by
      by_contra hne
      have hne' := Set.nonempty_iff_ne_empty.2 hne
      exact hw ((Set.Finite.mem_toFinset hT).2 ⟨mem_cellIndex_of_inter (closedBall_subset_unit k) hne', hne'⟩)
    rw [Measure.restrict_apply (measurableSet_cube _ _), he, measure_empty, ENNReal.zero_rpow_of_pos hq]

/-- **Almost sure bounds near a compact subset of `D`.** For `γ` small, `1 < q ≤ p_*/2` and the exponent `x` of
`𝒮⁰_{2q}(N)`: almost surely, for all large `N`, the sum of `τ_K(Q)^q` over the cells of scale `-N` is at most
`3^{-tN}`, for a given `t < d(q-1) + γq - x`. -/
theorem exists_ae_tsum_restrict_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ k : ℕ, 2 ≤ k → ∀ q : ℝ, 1 < q → q ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) / 2 →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ x : ℝ,
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 x) → ∀ t : ℝ, t < d * (q - 1) + γ * q - x →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef, ∀ᶠ N : ℕ in atTop,
          ∑' w : Fin d → ℤ,
            (traceMeasure (μ ω) hA).restrict (Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1))))
              (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ))) ^ q ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(t * N))) := by
  obtain ⟨γB, crg, hγB, hcrg, H⟩ := trace_moment_interior d hd cstar hcstar κ hκ
  refine ⟨γB, crg, hγB, hcrg, fun γ hγ hle M hM hrot μ hμ k hk q hq hqp e' he' x hx t ht ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H γ hγ hle k hk q hq hqp
  have hq0 : 0 < q := by linarith
  set ε := d * (q - 1) + γ * q - x - t with hε
  have hε0 : 0 < ε := by linarith
  have hshift {p : ℕ → Prop} (hp : ∀ᶠ j in atTop, p (j + 2)) : ∀ᶠ N in atTop, p N := by
    rw [← map_add_atTop_eq_nat 2]
    exact hp
  let F (N : ℕ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
    ∑ᶠ y ∈ {y | y ∈ cellIndex d (-(N : ℤ)) 0 ∧ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ∩
        Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-((k : ℤ) + 1)))).Nonempty},
      ENNReal.ofReal (Matrix.trace (μ ω (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))))) ^ q
  have hFtop (N : ℕ) (ω) : F N ω ≠ ⊤ := by
    simp only [F]
    rw [finsum_mem_eq_finite_toFinset_sum _ ((finite_cellIndex d (-(N : ℤ)) 0).subset fun _ h ↦ h.1)]
    exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
  -- the growth of the right side of the moment bound
  have h1 := eventually_le_of_tendsto_logb (fun j ↦ by positivity)
    (show -(d * (q - 1) + γ * q) < -(d * (q - 1) + γ * q) + ε / 4 by linarith)
    (QuenchedIntermittency.Common.qicommon_tendsto_logb_polyExp (c := C * 2 ^ (24 * q)) (by positivity) (24 * q)
      (-(d * (q - 1) + γ * q)))
  have h2 := eventually_le_of_tendsto_logb (fun _ ↦ ENNReal.toReal_nonneg) (show x < x + ε / 4 by linarith) hx
  have hmean : ∀ᶠ N : ℕ in atTop, AEMeasurable (F N) M.P.toMeasure ∧
      ∫⁻ ω, F N ω ∂M.P.toMeasure ≤ ENNReal.ofReal ((3 : ℝ) ^ ((N : ℝ) * (-t - ε + ε / 2))) := by
    refine hshift ?_
    filter_upwards [h1, h2, eventually_ge_atTop (k + 7)] with j h1 h2 hj
    obtain ⟨hmeas, hS, hle⟩ := H M hM hrot μ hμ e' he' (j + 2) (by omega)
    refine ⟨hmeas, hle.trans ?_⟩
    have hS2 : inviscidStructureFn M e' (2 * q) ((j + 2 : ℕ) : ℤ) (by omega) ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((x + ε / 4) * ((j : ℝ) + 2))) :=
      (ENNReal.le_ofReal_iff_toReal_le hS.ne (by positivity)).2 (by simpa only [Nat.cast_add, Nat.cast_ofNat] using h2)
    have hpoly : C * (((j + 2 : ℕ) : ℝ) + 3) ^ (24 * q) *
        (3 : ℝ) ^ (-((d * (q - 1) + γ * q) * ((j + 2 : ℕ) : ℝ))) ≤
        (3 : ℝ) ^ ((-(d * (q - 1) + γ * q) + ε / 4) * ((j : ℝ) + 2)) := by
      refine le_trans ?_ h1
      have h5 : ((j : ℝ) + 2 + 3) ^ (24 * q) ≤ 2 ^ (24 * q) * ((j : ℝ) + 3) ^ (24 * q) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
      push_cast
      rw [neg_mul, mul_assoc C (2 ^ (24 * q))]
      gcongr
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hpoly) hS2).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    congr 2
    push_cast
    rw [hε]
    ring
  have key := quenched_ae_eventually_le M.P.toMeasure (X := fun N ω ↦ (F N ω).toReal)
    (hmean.mono fun N h ↦ h.1.ennreal_toReal) (-t - ε) hε0
    (hmean.mono fun N h ↦ by simpa only [ENNReal.ofReal_toReal (hFtop _ _)] using h.2)
  filter_upwards [key] with ω hω hA
  filter_upwards [hω] with N hN
  refine (tsum_restrict_le hA k N hq0).trans
    ((ENNReal.le_ofReal_iff_toReal_le (hFtop N ω) (by positivity)).2 (hN.trans_eq ?_))
  congr 1
  ring

end ScalarMultifractal.Dimension.Lower
