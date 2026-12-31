module

public import IntermittentField.Inviscid.Coarse.Upper
public import SpontaneousStochasticity.Classical.CubeGeometry
public import AnomalousScaling.Prelim.CountGeo.Paths

import Mathlib.Analysis.Convex.Measure

/-!
# (e.inv.upper) on the triple cube `3Q`

`sections/07-inviscid.tex:84-86`. `ivcoarse_upper_majorant` bounds the size of `a_0 - a_n` on a cell
`x + □_n`. The triple cube `3Q = z + □_{n+1}` is covered, up to null sets, by the `3^d` cells
`z + 3^n k + □_n`, `k ∈ {-1,0,1}^d`; the size on `3Q` is at most the sum of the sizes on the cells
(the supremum norms of the derivatives are essential suprema), and `L^q` norms add.
-/

public section

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The AZ cube `x + □_l` is the SS open cube of side `3^l`. -/
theorem ivcell_cube_eq_openCube (x : Vec d) (l : ℤ) : cube x l = openCube x ((3 : ℝ) ^ l) := by
  rw [Classical.openCube_eq_supBall x (by positivity)]
  ext y
  simpa only [Metric.mem_ball, dist_eq_norm] using mem_cube_iff_norm_sub_lt (c := x) (y := y) (l := l)

/-- An essential supremum over `U` is bounded by the sum of those over an a.e. cover by sets
with null frontier. -/
private theorem ivcell_essSup_cover {ι : Type*} [Fintype ι] {U : Set (Vec d)} (hU : MeasurableSet U)
    (Q : ι → Set (Vec d)) (hQ : ∀ i, MeasurableSet (Q i)) (hnull : ∀ i, volume (frontier (Q i)) = 0)
    (hcov : U ⊆ ⋃ i, closure (Q i)) (f : Vec d → ℝ≥0∞) :
    essSup f (volume.restrict U) ≤ ∑ i, essSup f (volume.restrict (Q i)) := by
  refine essSup_le_of_ae_le _ ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' hU]
  have h1 : ∀ᵐ x ∂volume, ∀ i, x ∈ Q i → f x ≤ ∑ j, essSup f (volume.restrict (Q j)) := by
    rw [ae_all_iff]
    intro i
    have := ae_le_essSup (μ := volume.restrict (Q i)) (f := f)
    rw [ae_restrict_iff' (hQ i)] at this
    filter_upwards [this] with x hx hxi
    exact (hx hxi).trans (Finset.single_le_sum (f := fun j ↦ essSup f (volume.restrict (Q j)))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i))
  have h2 : ∀ᵐ x ∂volume, ∀ i, x ∉ frontier (Q i) := by
    rw [ae_all_iff]
    intro i
    exact (measure_eq_zero_iff_ae_notMem.1 (hnull i))
  filter_upwards [h1, h2] with x hx hx' hxU
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hxU)
  rw [closure_eq_self_union_frontier] at hi
  exact hx i (hi.resolve_right (hx' i))

/-- The centre of the sub-cell `z + 3^n (k - 1)` of the triple cube. -/
private noncomputable def ivcell_centre (z : Vec d) (n : ℤ) (e : Fin d → Fin 3) : Vec d :=
  z + (3 : ℝ) ^ n • fun i ↦ ((e i : ℕ) : ℝ) - 1

/-- A point of an interval of length three about zero is within `1/2` of `-1`, `0` or `1`. -/
private theorem ivcell_round (t : ℝ) (ht : |t| < 3 / 2) :
    ∃ k : Fin 3, |t - (((k : ℕ) : ℝ) - 1)| ≤ 1 / 2 := by
  rw [abs_lt] at ht
  by_cases h1 : t ≤ -1 / 2
  · exact ⟨0, by rw [abs_le]; norm_num; constructor <;> linarith [ht.1]⟩
  · by_cases h2 : t ≤ 1 / 2
    · exact ⟨1, by rw [abs_le]; norm_num; constructor <;> linarith⟩
    · exact ⟨2, by rw [abs_le]; norm_num; constructor <;> linarith [ht.2]⟩

private theorem ivcell_cover (z : Vec d) (n : ℤ) :
    openCube z ((3 : ℝ) ^ (n + 1)) ⊆ ⋃ e : Fin d → Fin 3,
      closure (openCube (ivcell_centre z n e) ((3 : ℝ) ^ n)) := by
  intro y hy
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hy' : ∀ i, |(y i - z i) / (3 : ℝ) ^ n| < 3 / 2 := by
    intro i
    have := hy i (mem_univ i)
    rw [mem_Ioo] at this
    rw [abs_div, abs_of_pos h3, div_lt_iff₀ h3, abs_lt]
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at this
    constructor <;> nlinarith [this.1, this.2]
  choose e he using fun i ↦ ivcell_round _ (hy' i)
  refine mem_iUnion.2 ⟨e, ?_⟩
  rw [Classical.closure_openCube_eq_supClosedBall _ h3, Metric.mem_closedBall, dist_eq_norm,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have := he i
  rw [Real.norm_eq_abs]
  have h4 : y i - ivcell_centre z n e i = (3 : ℝ) ^ n * ((y i - z i) / (3 : ℝ) ^ n -
      (((e i : ℕ) : ℝ) - 1)) := by
    simp only [ivcell_centre, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [Pi.sub_apply, h4, abs_mul, abs_of_pos h3]
  nlinarith

/-- The size on `3Q` is at most the sum of the sizes on the `3^d` sub-cells. -/
private theorem ivcell_skewSize_le_cells (σ : ℝ) (n : ℤ) (z : Vec d) (K : Vec d → Mat d) :
    skewSize σ n (openCube z ((3 : ℝ) ^ (n + 1))) K ≤
      ∑ e : Fin d → Fin 3, skewSize σ n (cube (ivcell_centre z n e) n) K := by
  have hm (x : Vec d) (r : ℝ) (hr : 0 < r) : MeasurableSet (openCube x r) := by
    rw [Classical.openCube_eq_supBall x hr]; exact Metric.isOpen_ball.measurableSet
  have hn (x : Vec d) (r : ℝ) (hr : 0 < r) : volume (frontier (openCube x r)) = 0 := by
    rw [Classical.openCube_eq_supBall x hr]
    exact Convex.addHaar_frontier volume (convex_ball x (r / 2))
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have h31 : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
  have E1 := ivcell_essSup_cover (hm z _ h31) (fun e : Fin d → Fin 3 ↦
    openCube (ivcell_centre z n e) ((3 : ℝ) ^ n)) (fun e ↦ hm _ _ h3) (fun e ↦ hn _ _ h3)
    (ivcell_cover z n) (fun x ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ K x)))
  have E2 := ivcell_essSup_cover (hm z _ h31) (fun e : Fin d → Fin 3 ↦
    openCube (ivcell_centre z n e) ((3 : ℝ) ^ n)) (fun e ↦ hm _ _ h3) (fun e ↦ hn _ _ h3)
    (ivcell_cover z n) (fun x ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm (fderiv ℝ (fderiv ℝ K) x)))
  simp only [ivcell_cube_eq_openCube]
  unfold skewSize
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  gcongr

/-- Minkowski for a finite sum of measurable `[0,∞]`-valued functions. -/
private theorem ivcell_lp_sum_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, (∑ i ∈ s, f i a) ^ q ∂μ) ^ (1 / q) ≤ ∑ i ∈ s, (∫⁻ a, f i a ^ q ∂μ) ^ (1 / q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hq0 : 0 < q := by linarith
    simp [hq0]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine le_trans (ENNReal.lintegral_Lp_add_le (hf j).aemeasurable
      (Finset.measurable_sum s (fun i _ ↦ hf i)).aemeasurable hq) ?_
    gcongr

/-- (e.inv.upper) on `3Q`: a measurable majorant of the skew size of `a_0 - a_n` on `z + □_{n+1}`
with `L^q` norms at most `C √q`. -/
theorem ivcell_upper_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar →
      ∀ (ν : {v : ℝ // 0 < v}) (n : ℤ), n ≤ 0 → ∀ (z : Vec d),
        ∃ g : (ℤ → ShellField d) → ℝ≥0∞, Measurable g ∧
          (∀ ω, skewSize (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } n) n
            (openCube z ((3 : ℝ) ^ (n + 1)))
            (fun y ↦ coeffField ν.1 0 ω y - coeffField ν.1 n ω y) ≤ g ω) ∧
          ∀ q : ℝ, 1 ≤ q → (∫⁻ ω, g ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt q) := by
  obtain ⟨C, γA, hC, hγA, h⟩ := ivcoarse_upper_majorant d hd cstar hc
  refine ⟨(3 : ℝ) ^ d * C, γA, by positivity, hγA, fun γ hγ hγle M hM ν n hn z ↦ ?_⟩
  choose g hgm hgp hgq using fun e : Fin d → Fin 3 ↦ h γ hγ hγle M hM ν n hn (ivcell_centre z n e)
  refine ⟨fun ω ↦ ∑ e, g e ω, Finset.measurable_sum _ (fun e _ ↦ hgm e), fun ω ↦ ?_, fun q hq ↦ ?_⟩
  · exact (ivcell_skewSize_le_cells _ n z _).trans (Finset.sum_le_sum fun e _ ↦ hgp e ω)
  · refine (ivcell_lp_sum_le Finset.univ g hgm hq).trans ?_
    calc ∑ e : Fin d → Fin 3, (∫⁻ ω, g e ω ^ q ∂M.P.toMeasure) ^ (1 / q)
        ≤ ∑ e : Fin d → Fin 3, ENNReal.ofReal (C * Real.sqrt q) :=
          Finset.sum_le_sum fun e _ ↦ hgq e q hq
      _ = ENNReal.ofReal ((3 : ℝ) ^ d * C * Real.sqrt q) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          ring

end IntermittentField
