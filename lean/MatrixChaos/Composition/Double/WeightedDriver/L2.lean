module

public import MatrixChaos.Composition.Double.WeightedDriver.Grid
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Filter.AtTopBot.Prod

/-! # The square-integrable limit of the weighted sums -/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem wGridSum_cauchy {U : ℝ≥0 → Ω → ℝ} {w K : ℝ → ℝ}
    (hw : Continuous w) (hK : Continuous K) (hU : ∀ t, MemLp (U t) 2 P)
    (hUU : ∀ r r', (∫ ω, U r ω * U r' ω ∂P) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K s) (r : ℝ≥0) :
    CauchySeq (fun n => (memLp_wGridSum hU w r n).toLp (wGridSum w U r n)) := by
  let F n := (memLp_wGridSum hU w r n).toLp (wGridSum w U r n)
  let a : ℝ := ∫ s in (0 : ℝ)..(min r r : ℝ≥0), (w s * w s) * K s
  refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
  have h {f g : ℕ × ℕ → ℕ} (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
      Tendsto (fun n => ⟪F (f n), F (g n)⟫_ℝ) atTop (𝓝 a) := by
    refine (tendsto_integral_wGridSum_mul hw hw hK hU hU hUU r r hf hg).congr fun n => ?_
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_wGridSum hU w r (f n)).coeFn_toLp,
      (memLp_wGridSum hU w r (g n)).coeFn_toLp] with ω h₁ h₂
    change _ = ⟪F (f n) ω, F (g n) ω⟫_ℝ
    rw [show F (f n) ω = _ from h₁, show F (g n) ω = _ from h₂]
    rw [Real.inner_apply, mul_comm]
  have hf : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hg : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hd : Tendsto (fun n : ℕ × ℕ => dist (F n.1) (F n.2) ^ 2) atTop (𝓝 0) := by
    have hh := ((h hf hf).sub (h hf hg)).sub ((h hg hf).sub (h hg hg))
    simp only [sub_self] at hh
    refine hh.congr fun n => ?_
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left,
      inner_sub_right, inner_sub_right]
  simpa only [Real.sqrt_zero, Real.sqrt_sq dist_nonneg] using hd.sqrt

/-- A pathwise limit of the weighted sums is also their square-integrable limit. -/
theorem tendsto_L2_wGridSum [IsProbabilityMeasure P] {U : ℝ≥0 → Ω → ℝ} {w K : ℝ → ℝ}
    (hw : Continuous w) (hK : Continuous K) (hU : ∀ t, MemLp (U t) 2 P)
    (hUU : ∀ r r', (∫ ω, U r ω * U r' ω ∂P) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K s)
    (r : ℝ≥0) {B : Ω → ℝ}
    (hB : ∀ ω, Tendsto (fun n => wGridSum w U r n ω) atTop (𝓝 (B ω))) :
    MemLp B 2 P ∧ Tendsto (fun n => eLpNorm (fun ω => wGridSum w U r n ω - B ω) 2 P) atTop (𝓝 0) := by
  let S := wGridSum w U r
  let hS n := memLp_wGridSum hU w r n
  have hc := wGridSum_cauchy hw hK hU hUU r
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  have hL' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' S hS (L : Ω → ℝ) (Lp.memLp L)).mp
    (by simpa only [Lp.toLp_coeFn] using hL)
  have hmeasure : TendstoInMeasure P S atTop (L : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hL'
  have heq : (L : Ω → ℝ) =ᵐ[P] B :=
    tendstoInMeasure_ae_unique hmeasure
      (tendstoInMeasure_of_tendsto_ae (fun n => (hS n).aestronglyMeasurable) (.of_forall hB))
  refine ⟨(Lp.memLp L).ae_eq heq, hL'.congr fun n => eLpNorm_congr_ae ?_⟩
  exact EventuallyEq.rfl.sub heq

end MatrixChaos
