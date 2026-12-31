module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import ScalarMultifractal.Forced.Recursion.Contraction
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Quenched.Cells
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import ScalarMultifractal.Cells.Family

/-! # The fractional moment of the dissipation measure (Proposition 13.6(c))

Source: `sections/14-forced.tex:255`, last sentence. If `∫ χ ν_j|∇θ_j|² → ∫ χ dμ` almost surely for
all `χ ∈ C_c`, a bound for the means of the averages of `y_P^q` along `ν_j` holds for the averages
of `(μ(P)/|P|)^q`. The mass of an open cell is the limit of the integrals of smooth functions
`χ_{P,i} ↑ 1_P`, and Fatou's lemma is used in `j` and in `i`. -/

public section

open MeasureTheory Homogenization Filter Topology
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- Smooth functions with compact support which converge to the indicator of a bounded open set from
below. -/
theorem exists_smooth_tendsto_indicator {U : Set (Vec d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) :
    ∃ χ : ℕ → Vec d → ℝ, ∀ i, ContDiff ℝ (⊤ : ℕ∞) (χ i) ∧ HasCompactSupport (χ i) ∧
      (∀ x, 0 ≤ χ i x ∧ χ i x ≤ U.indicator 1 x) ∧
      ∀ x, Tendsto (fun i ↦ χ i x) atTop (𝓝 (U.indicator 1 x)) := by
  obtain ⟨φ, hφU, hφ, hφ01⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have h0 {x : Vec d} (hx : x ∉ U) : φ x = 0 := Function.notMem_support.1 (by rwa [hφU])
  refine ⟨fun i x ↦ Real.smoothTransition (i * φ x), fun i ↦
    ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul hφ), ?_, fun x ↦
      ⟨Real.smoothTransition.nonneg _, ?_⟩,
      fun x ↦ ?_⟩⟩
  · refine HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure fun x hx ↦
      subset_closure ?_
    by_contra h
    exact hx (by simp only [h0 h, mul_zero, Real.smoothTransition.zero])
  · by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact Real.smoothTransition.le_one _
    · simp only [Set.indicator_of_notMem hx, h0 hx, mul_zero, Real.smoothTransition.zero, le_refl]
  · by_cases hx : x ∈ U
    · have hpos : 0 < φ x :=
        lt_of_le_of_ne (hφ01 ⟨x, rfl⟩).1 (Ne.symm (Function.mem_support.1 (by rwa [hφU])))
      rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1] with
        i hi
      exact (Real.smoothTransition.one_of_one_le hi).symm
    · simp only [Set.indicator_of_notMem hx, h0 hx, mul_zero, Real.smoothTransition.zero,
        tendsto_const_nhds]

/-- The average over the cells is a continuous function of the masses. -/
theorem tendsto_cellDensityAvg {ι : Type*} {l : Filter ι} {m : ι → Set (Vec d) → ℝ≥0∞}
    {m₀ : Set (Vec d) → ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) (z : Fin d → ℤ) {k n : ℤ} (h : n ≤ k)
    (hm : ∀ Q ∈ cubeCells z k n h, Tendsto (fun i ↦ m i Q) l (𝓝 (m₀ Q))) :
    Tendsto (fun i ↦ cellDensityAvg (m i) q hq z k n h) l (𝓝 (cellDensityAvg m₀ q hq z k n h)) := by
  refine ENNReal.Tendsto.div_const (tendsto_finsetSum _ fun Q hQ ↦ ?_) (.inr ?_)
  · obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
    exact (ENNReal.continuous_rpow_const.tendsto _).comp
      (ENNReal.Tendsto.div_const (hm _ hQ) (.inr (volume_cube_pos _ _).ne'))
  · rw [Cells.card_cubeCells]
    positivity

/-- The average over the cells of integrals `∫ χ_Q ν|∇θ|²`, `χ_Q ≤ 1_Q`, is at most the average of
`y_Q^q`. -/
private theorem cellDensityAvg_test_le {ν : ℝ} (hν : 0 < ν)
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))) {χ : Set (Vec d) → Vec d → ℝ}
    {q : ℝ} (hq : 0 < q)
    (z : Fin d → ℤ) {k n : ℤ} (h : n ≤ k) (hχ : ∀ Q ∈ cubeCells z k n h, Continuous (χ Q) ∧
      ∀ x, 0 ≤ χ Q x ∧ χ Q x ≤ Q.indicator 1 x) :
    cellDensityAvg (fun Q ↦ ENNReal.ofReal (∫ x, χ Q x * (ν * ‖g x‖ ^ 2))) q hq z k n h ≤
      ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦
        cellDissipation ν g (cube (latticePt k z + latticePt n y) n) ^ q) := by
  have hS := finite_cellIndex d n k
  have hc : (0 : ℝ) < (cellIndex d n k).ncard := by
    have h1 := Cells.card_cubeCells z k n h
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones,
      ← Set.ncard_eq_toFinset_card _ hS] at h1
    rw [h1]
    positivity
  have hcard : ((cubeCells z k n h).card : ℝ≥0∞) = ENNReal.ofReal (cellIndex d n k).ncard := by
    rw [Finset.card_eq_sum_ones, Cells.sum_cubeCells, ← Finset.card_eq_sum_ones,
      ← Set.ncard_eq_toFinset_card _ hS, ENNReal.ofReal_natCast]
  rw [quenched_cellAvg_eq hS fun y ↦
    cellDissipation ν g (cube (latticePt k z + latticePt n y) n) ^ q,
    ENNReal.ofReal_div_of_pos hc, ← hcard, cellDensityAvg,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg (cellDissipation_nonneg hν g _) q,
    ← Cells.sum_cubeCells z k n h fun Q ↦ ENNReal.ofReal (cellDissipation ν g Q ^ q)]
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun Q hQ ↦ ?_) _
  obtain ⟨hχc, hχ1⟩ := hχ Q hQ
  obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
  generalize latticePt k z + latticePt n y = c at hχc hχ1 ⊢
  have hV : 0 < (volume (cube c n)).toReal := ENNReal.toReal_pos (volume_cube_pos _ _).ne'
    (volume_cube_lt_top _ _).ne
  rw [← ENNReal.ofReal_rpow_of_nonneg (cellDissipation_nonneg hν g _) hq.le,
    ← ENNReal.ofReal_toReal (volume_cube_lt_top _ _).ne, ← ENNReal.ofReal_div_of_pos hV]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq.le
  rw [div_eq_inv_mul, cellDissipation, volumeAverage]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hV.le)
  have he (x : Vec d) : ν * vecNormSq (WithLp.ofLp (g x)) = ν * ‖g x‖ ^ 2 :=
    congrArg (ν * ·) (Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq _).symm
  have hi := integrable_dissipationDensity ν g
  simp only [he] at hi ⊢
  rw [← integral_indicator (cube_isDomain _ _).1.measurableSet]
  refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hχ1 x).1 (by positivity))
    (hi.indicator (cube_isDomain _ _).1.measurableSet) (.of_forall fun x ↦ ?_)
  have h1 := mul_le_mul_of_nonneg_right (hχ1 x).2 (by positivity : 0 ≤ ν * ‖g x‖ ^ 2)
  refine h1.trans_eq ?_
  by_cases hx : x ∈ cube c n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

/-- **The fractional moment passes to the limit measure.** Let `∫ χ ν_j|∇θ_j|² → ∫ χ dμ` almost
surely, for all `χ ∈ C_c` at once. If `E ⨍_P y_P^q ≤ B` for large `j`, then
`E ⨍_P (μ(P)/|P|)^q ≤ B`. -/
theorem lintegral_cellDensityAvg_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Ω → Measure (Vec d)}
    {G : ℕ → Ω → Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))} {ν : ℕ → ℝ}
    (hν : ∀ j, 0 < ν j)
    (hm : ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → ∀ j,
      AEMeasurable (fun ω ↦ ∫ x, χ x * (ν j * ‖G j ω x‖ ^ 2)) P)
    (hfin : ∀ᵐ ω ∂P, IsFiniteMeasure (μ ω))
    (hlim : ∀ᵐ ω ∂P, ∀ χ : Vec d → ℝ, Continuous χ → HasCompactSupport χ →
      Tendsto (fun j ↦ ∫ x, χ x * (ν j * ‖G j ω x‖ ^ 2)) atTop (𝓝 (∫ x, χ x ∂μ ω)))
    {q : ℝ} (hq : 0 < q) (z : Fin d → ℤ) {k n : ℤ} (h : n ≤ k) {B : ℝ≥0∞}
    (hB : ∀ᶠ j in atTop, ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦
      cellDissipation (ν j) (G j ω) (cube (latticePt k z + latticePt n y) n) ^ q) ∂P ≤ B) :
    ∫⁻ ω, cellDensityAvg (μ ω) q hq z k n h ∂P ≤ B := by
  have hcell {Q : Set (Vec d)} (hQ : Q ∈ cubeCells z k n h) : IsOpen Q ∧ Bornology.IsBounded Q := by
    obtain ⟨y, -, rfl⟩ := Cells.mem_cubeCells.1 hQ
    exact ⟨(cube_isDomain _ _).1, (cube_isDomain _ _).2.1⟩
  choose! χ hχ using fun (Q : Set (Vec d)) (hQ : Q ∈ cubeCells z k n h) ↦
    exists_smooth_tendsto_indicator (hcell hQ).1 (hcell hQ).2
  let F (i j : ℕ) (ω : Ω) : ℝ≥0∞ :=
    cellDensityAvg (fun Q ↦ ENNReal.ofReal (∫ x, χ Q i x * (ν j * ‖G j ω x‖ ^ 2))) q hq z k n h
  let F' (i : ℕ) (ω : Ω) : ℝ≥0∞ := cellDensityAvg (fun Q ↦ ENNReal.ofReal (∫ x, χ Q i x ∂μ ω))
    q hq z k n h
  have hFm (i j : ℕ) : AEMeasurable (F i j) P := by
    refine AEMeasurable.div_const (Finset.aemeasurable_fun_sum _ fun Q hQ ↦ ?_) _
    exact ((hm _ (hχ Q hQ i).1 (hχ Q hQ i).2.1 j).ennreal_ofReal.div_const _).pow_const q
  have hF (i : ℕ) : ∀ᵐ ω ∂P, Tendsto (fun j ↦ F i j ω) atTop (𝓝 (F' i ω)) := by
    filter_upwards [hlim] with ω hω
    exact tendsto_cellDensityAvg hq z h fun Q hQ ↦
      ENNReal.tendsto_ofReal (hω _ (hχ Q hQ i).1.continuous (hχ Q hQ i).2.1)
  have hF' : ∀ᵐ ω ∂P, Tendsto (fun i ↦ F' i ω) atTop (𝓝 (cellDensityAvg (μ ω) q hq z k n h)) := by
    filter_upwards [hfin] with ω hω
    refine tendsto_cellDensityAvg hq z h fun Q hQ ↦ ?_
    have h1 : Tendsto (fun i ↦ ∫ x, χ Q i x ∂μ ω) atTop (𝓝 (∫ x, Q.indicator 1 x ∂μ ω)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun i ↦ (hχ Q hQ i).1.continuous.aestronglyMeasurable) (integrable_const _)
          (fun i ↦ .of_forall fun x ↦ ?_)
        (.of_forall fun x ↦ (hχ Q hQ 0).2.2.2 x)
      rw [Real.norm_of_nonneg ((hχ Q hQ i).2.2.1 x).1]
      exact ((hχ Q hQ i).2.2.1 x).2.trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
    rw [integral_indicator_one (hcell hQ).1.measurableSet] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ofReal_measureReal] at h2
  have hF'm (i : ℕ) : AEMeasurable (F' i) P := aemeasurable_of_tendsto_metrizable_ae atTop (hFm i)
    (hF i)
  have hF'B (i : ℕ) : ∫⁻ ω, F' i ω ∂P ≤ B := by
    refine (lintegral_mono_ae ((hF i).mono fun ω hω ↦ hω.liminf_eq.ge)).trans
      ((lintegral_liminf_le' (hFm i)).trans ?_)
    refine liminf_le_of_frequently_le' (hB.mono fun j hj ↦
      (lintegral_mono fun ω ↦ ?_).trans hj).frequently
    exact cellDensityAvg_test_le (hν j) (G j ω) hq z h fun Q hQ ↦
      ⟨(hχ Q hQ i).1.continuous, (hχ Q hQ i).2.2.1⟩
  refine (lintegral_mono_ae (hF'.mono fun ω hω ↦ hω.liminf_eq.ge)).trans
    ((lintegral_liminf_le' hF'm).trans ?_)
  exact liminf_le_of_frequently_le' (.of_forall hF'B)

end ScalarMultifractal.Forced
