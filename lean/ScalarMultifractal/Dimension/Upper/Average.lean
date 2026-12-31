module

public import ScalarMultifractal.Pressure.Almost.PowerAverage
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import AnomalousScaling.Frozen.Defs.latticePt
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Count
import QuenchedIntermittency.Ext.UpdB.OrderWideScale.WindowAverage
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Frozen.cubeCells_nonempty

/-! # Averages of powers below one over the cells of a cube (Lemma 5.7, Step 2)

Source: `sections/05-dimension.tex:284, 290-296`. For an order `q ≤ 1` and a measure with null faces the average of
`(μ(Q)/|Q|)^q` over the cells of `I₀` is nonincreasing in the depth (Jensen's inequality), and Hölder's inequality
bounds the average at an order between `q` and one, the first line of (e.dm.interp). -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Dimension.Upper

open Pressure.Almost (powerAvg)

/-- Hölder's inequality for averages over a finite set, with the weights `a + b = 1`. -/
theorem average_rpow_mul_rpow_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : (∑ i ∈ s, f i ^ a * g i ^ b) / (s.card : ℝ≥0∞) ≤
      ((∑ i ∈ s, f i) / (s.card : ℝ≥0∞)) ^ a * ((∑ i ∈ s, g i) / (s.card : ℝ≥0∞)) ^ b := by
  let : MeasurableSpace s := ⊤
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := (Measure.count : Measure s)) (f := fun i ↦ f i)
    (g := fun i ↦ g i) measurable_from_top.aemeasurable measurable_from_top.aemeasurable ha hb hab
  simp only [lintegral_count, tsum_fintype, Finset.sum_coe_sort s f, Finset.sum_coe_sort s g,
    Finset.sum_coe_sort s fun i ↦ f i ^ a * g i ^ b] at h
  rw [ENNReal.div_rpow_of_nonneg _ _ ha, ENNReal.div_rpow_of_nonneg _ _ hb]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hc : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hc' : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_div_mul_comm (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb hc'))
    (Or.inr (by simp [ENNReal.rpow_eq_zero_iff, hc, hc'])), ← ENNReal.rpow_add _ _ hc hc', hab, ENNReal.rpow_one]
  exact ENNReal.div_le_div_right h _

/-- Hölder's inequality between the orders `q` and one. -/
theorem powerAvg_interpolate {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : powerAvg s f (a * q + b) ≤ powerAvg s f q ^ a * powerAvg s f 1 ^ b := by
  refine le_of_eq_of_le ?_ (average_rpow_mul_rpow_le s (fun i ↦ f i ^ q) (fun i ↦ f i ^ (1 : ℝ)) ha hb hab)
  refine congrArg (· / _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_mul, mul_comm q a, ENNReal.rpow_add_of_nonneg _ _ (by positivity) hb]

variable {d : ℕ}

/-- **Monotonicity in the depth**: for `0 < q ≤ 1` and null faces, `⨍_{Q ∈ 𝒞_n(V)} (μ(Q)/|Q|)^q` is at most the same
average at a coarser scale `j ≥ n`. -/
theorem cellDensityAvg_le_of_le {μ : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (z : Fin d → ℤ) {k j n : ℤ} (hj : j ≤ k) (hn : n ≤ j) :
    cellDensityAvg μ q hq z k n (hn.trans hj) ≤ cellDensityAvg μ q hq z k j hj := by
  -- one cell of the scale `j`
  have hcell (w : Fin d → ℤ) : ∑ Q ∈ cubeCells w j n hn, (μ Q / volume Q) ^ q ≤
      (cubeCells w j n hn).card * (μ (cube (latticePt j w) j) / volume (cube (latticePt j w) j)) ^ q := by
    have hc : ((cubeCells w j n hn).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos.ne'
    have h : powerAvg (cubeCells w j n hn) (fun Q ↦ μ Q / volume Q) q ≤
        powerAvg (cubeCells w j n hn) (fun Q ↦ μ Q / volume Q) 1 ^ q := by
      simpa only [powerAvg, div_eq_mul_inv, mul_comm, ENNReal.rpow_one] using
        QuenchedIntermittency.order_mean_rpow_le _ (cubeCells_nonempty w j n hn) (fun Q ↦ μ Q / volume Q) hq hq1
    rw [show powerAvg (cubeCells w j n hn) (fun Q ↦ μ Q / volume Q) 1 = _ from
      Cells.cellDensityAvg_one μ w j n hn fun Q hQ ↦ by
        obtain ⟨v, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
        exact hfr n v] at h
    rwa [powerAvg, ENNReal.div_le_iff' hc (ENNReal.natCast_ne_top _)] at h
  have hcard : ((cubeCells z k n (hn.trans hj)).card : ℝ≥0∞) =
      (cubeCells z k j hj).card * (3 ^ (d * (j - n).toNat) : ℕ) := by
    rw [Cells.card_cubeCells, Cells.card_cubeCells, ← Nat.cast_mul, ← pow_add, ← mul_add]
    congr 4
    omega
  have h3 : ((3 ^ (d * (j - n).toNat) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  rw [cellDensityAvg, cellDensityAvg, hcard]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← mul_assoc, ENNReal.div_mul_cancel (by exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos.ne')
    (ENNReal.natCast_ne_top _), Cells.sum_cubeCells_nested z hj hn, Cells.sum_cubeCells z k j hj, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ ↦ (hcell _).trans_eq ?_
  rw [Cells.card_cubeCells, Cells.latticePt_add_latticePt hj, mul_comm]

/-- **(e.dm.interp), first line**: for null faces and `q' = a q + b`, `a + b = 1`, the average at the order `q'` is at most
`(⨍ (μ(Q)/|Q|)^q)^a (μ(V)/|V|)^b`. -/
theorem cellDensityAvg_interpolate {μ : Measure (Vec d)}
    (hfr : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) {q q' a b : ℝ} (hq : 0 < q)
    (hq' : 0 < q') (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (h : q' = a * q + b) (z : Fin d → ℤ) {k n : ℤ}
    (hn : n ≤ k) :
    cellDensityAvg μ q' hq' z k n hn ≤ cellDensityAvg μ q hq z k n hn ^ a *
      (μ (cube (latticePt k z) k) / volume (cube (latticePt k z) k)) ^ b := by
  rw [← Cells.cellDensityAvg_one μ z k n hn fun Q hQ ↦ by
    obtain ⟨v, rfl, -⟩ := Cells.mem_cubeCells_iff_subset.1 hQ
    exact hfr n v]
  subst h
  exact powerAvg_interpolate (cubeCells z k n hn) (fun Q ↦ μ Q / volume Q) hq ha hb hab

end ScalarMultifractal.Dimension.Upper
