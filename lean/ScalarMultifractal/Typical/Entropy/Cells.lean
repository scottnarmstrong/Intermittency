module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ConditionalProbability
public import ScalarMultifractal.Frozen.Defs.cubeCells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Frozen.cellOf_eq_of_mem
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.One.Pair.Coding
import ScalarMultifractal.One.Pair.Partition
import ScalarMultifractal.Stationary.State.Information

/-! # The information of a point of a cell (Proposition 10.3)

Source: `sections/10-typical.tex:53-55`. Let `μ` be a finite measure for which the faces of the cells are
null sets, and `I` a cell with `μ(I) > 0`. The digits of a point of `I` form a triadic address, and under
`μ|_I / μ(I)` the conditional law of a digit is the law `π_j` of the cell of the next scale. The martingale law
of large numbers for addresses, `Stationary.ae_tendsto_information`, then compares the logarithm of the
mass of the cell of `x` with the sum of the entropies `H₃(π_j(x))`. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField
open PiNat (cylinder)
open ScalarMultifractal.One.Pair
open scoped ENNReal

namespace ScalarMultifractal.Typical

variable {d : ℕ}

/-- `H₃(π)` for the law `π` of the cell of scale `m - 1` which contains `y`, when `y` has the law `μ`
restricted to the cell of scale `m` containing `x` and normalized; `H₃(π) = -∑ π_i log₃ π_i`, where a zero
weight contributes `0`. -/
@[expose] noncomputable def cellEntropy (μ : Measure (Vec d)) (m : ℤ) (x : Vec d) : ℝ :=
  -∑ R ∈ cubeCells (cellOf m x) m (m - 1) (sub_one_lt m).le,
    (ProbabilityTheory.cond μ (cube (latticePt m (cellOf m x)) m)).real R *
      Real.logb 3 ((ProbabilityTheory.cond μ (cube (latticePt m (cellOf m x)) m)).real R)

/-- The chart of the cell of scale `m` and index `w` onto `A_*`. -/
private noncomputable def chart (m : ℤ) (w : Fin d → ℤ) (y : Vec d) : Vec d :=
  fun i ↦ (3 : ℝ) ^ (-2 - m) * y i - 3 ^ (-2 : ℤ) * w i

private theorem cellOf_chart (m : ℤ) (w : Fin d → ℤ) (y : Vec d) (n : ℕ) :
    cellOf (-2 - (n : ℤ)) (chart m w y) = cellOf (m - n) y - fun i ↦ 3 ^ n * w i := by
  funext i
  have h : chart m w y i / (3 : ℝ) ^ (-2 - (n : ℤ)) = y i / 3 ^ (m - n) - ((3 ^ n * w i : ℤ) : ℝ) := by
    rw [chart, sub_div, zpow_sub₀ three_ne_zero, zpow_sub₀ three_ne_zero, zpow_sub₀ three_ne_zero, zpow_natCast]
    push_cast
    field_simp
  change round _ = round _ - 3 ^ n * w i
  rw [h, round_sub_intCast]

private theorem centre_chart {m : ℤ} {w : Fin d → ℤ} {y : Vec d} (hy : cellOf m y = w) (n : ℕ) :
    centre (address (chart m w y)) n = cellOf (m - n) y - fun i ↦ 3 ^ n * w i := by
  rw [← cellOf_chart, centre_address]
  have h := cellOf_chart m w y 0
  simp only [Nat.cast_zero, sub_zero, hy, pow_zero, one_mul] at h
  exact h.trans (sub_self w)

/-- The next cell of a point is given by the next digit. -/
private theorem cellOf_sub_one {m : ℤ} {w : Fin d → ℤ} {y : Vec d} (hy : cellOf m y = w) (n : ℕ) (i : Fin d) :
    cellOf (m - n - 1) y i = 3 * cellOf (m - n) y i + digitVal (address (chart m w y) n i) := by
  have h := congrFun (centre_chart hy (n + 1)) i
  have h' := congrFun (centre_chart hy n) i
  simp only [centre, Pi.sub_apply, Nat.cast_add, Nat.cast_one, ← sub_sub, pow_succ] at h h'
  rw [h'] at h
  linarith

private theorem mem_cylinder_chart {m : ℤ} {w : Fin d → ℤ} {x y : Vec d} (hx : cellOf m x = w) (hy : cellOf m y = w)
    (n : ℕ) : address (chart m w y) ∈ cylinder (address (chart m w x)) n ↔ cellOf (m - n) y = cellOf (m - n) x := by
  rw [← centre_eq_iff, centre_chart hy, centre_chart hx, sub_left_inj]

private theorem digit_injective {a b : Digit d} (h : ∀ i, digitVal (a i) = digitVal (b i)) : a = b :=
  funext fun i ↦ Fin.ext (by have := h i; simp only [digitVal] at this; omega)

/-- The cells of the next scale are given by the digits. -/
private theorem sum_children (m : ℤ) (c : Fin d → ℤ) (f : Set (Vec d) → ℝ) :
    ∑ R ∈ cubeCells c m (m - 1) (sub_one_lt m).le, f R =
      ∑ a : Digit d, f (cube (latticePt (m - 1) fun i ↦ 3 * c i + digitVal (a i)) (m - 1)) := by
  have h3 : (3 : ℝ) ^ m = 3 * 3 ^ (m - 1) := by rw [← zpow_one_add₀ three_ne_zero, add_sub_cancel]
  have h0 : (0 : ℝ) < 3 ^ (m - 1) := by positivity
  refine (Finset.sum_nbij (fun a : Digit d ↦ cube (latticePt (m - 1) fun i ↦ 3 * c i + digitVal (a i)) (m - 1))
    (fun a _ ↦ ?_) (fun a _ b _ h ↦ ?_) (fun R hR ↦ ?_) fun _ _ ↦ rfl).symm
  · refine Cells.mem_cubeCells_iff_subset.2 ⟨_, rfl, Cells.cube_subset_of_mem (sub_one_lt m).le ?_
      (Cells.latticePt_mem_cube _ _)⟩
    rw [mem_cube_iff_norm_sub_lt, pi_norm_lt_iff (by positivity)]
    intro i
    have h1 : |(digitVal (a i) : ℝ)| ≤ 1 := by
      have : |digitVal (a i)| ≤ 1 := by rw [abs_le, digitVal]; omega
      exact_mod_cast this
    have h2 : latticePt (m - 1) (fun i ↦ 3 * c i + digitVal (a i)) i - latticePt m c i =
        3 ^ (m - 1) * digitVal (a i) := by
      simp only [latticePt, Pi.smul_apply, smul_eq_mul, h3]
      push_cast
      ring
    rw [Pi.sub_apply, h2, Real.norm_eq_abs, abs_mul, abs_of_pos h0, h3]
    nlinarith only [h0, h1]
  · have h1 := Cells.cube_latticePt_injective _ h
    exact digit_injective fun i ↦ add_left_cancel (congrFun h1 i)
  · obtain ⟨v, rfl, hv⟩ := Cells.mem_cubeCells_iff_subset.1 hR
    have h1 := Cells.latticePt_mem_cube (m - 1) v
    have h2 := cellOf_eq_of_mem (hv h1)
    refine ⟨address (chart m c (latticePt (m - 1) v)) 0, Finset.mem_coe.2 (Finset.mem_univ _), ?_⟩
    have h4 : v = fun i ↦ 3 * c i + digitVal (address (chart m c (latticePt (m - 1) v)) 0 i) := by
      funext i
      have h5 := cellOf_sub_one h2 0 i
      rwa [Nat.cast_zero, sub_zero, cellOf_eq_of_mem h1, h2] at h5
    exact congrArg (fun u ↦ cube (latticePt (m - 1) u) (m - 1)) h4.symm

variable {μ : Measure (Vec d)} [IsFiniteMeasure μ]

/-- **The information of a point.** For `μ`-almost every `x` of a cell `I` of scale `m` and positive mass,
`n⁻¹ (-log₃ (μ(Q_n(x)) / μ(I)) - ∑_{j<n} H₃(π_j(x))) → 0`, with `Q_n(x)` the cell of scale `m - n` containing `x`;
these cells have positive mass. -/
theorem ae_tendsto_cell_information
    (hμ : ∀ (n : ℤ) (z : Fin d → ℤ), μ (frontier (cube (latticePt n z) n)) = 0) (m : ℤ) (w : Fin d → ℤ)
    (h0 : μ (cube (latticePt m w) m) ≠ 0) :
    ∀ᵐ x ∂μ.restrict (cube (latticePt m w) m), Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      (-Real.logb 3 ((μ.real (cube (latticePt m w) m))⁻¹ * μ.real (cube (latticePt (m - n) (cellOf (m - n) x)) (m - n))) -
        ∑ j ∈ Finset.range n, cellEntropy μ (m - j) x)) atTop (𝓝 0) := by
  set I := cube (latticePt m w) m with hI
  have hIm : MeasurableSet I := measurableSet_cube _ _
  have hT : Measurable fun y ↦ address (chart m w y) := measurable_address.comp <| Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).const_mul _).sub_const _
  have hP : IsProbabilityMeasure (ProbabilityTheory.cond μ I) := ProbabilityTheory.cond_isProbabilityMeasure h0
  let P : Stationary.AddressLaw (Digit d) := ⟨(ProbabilityTheory.cond μ I).map fun y ↦ address (chart m w y),
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hP⟩
  have hac : ae (ProbabilityTheory.cond μ I) = ae (μ.restrict I) :=
    Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) _
  have hinfo := ae_of_ae_map hT.aemeasurable (Stationary.ae_tendsto_information P)
  have hpos := ae_of_ae_map hT.aemeasurable (ae_cylinder_ne_zero P)
  rw [hac] at hinfo hpos
  -- the mass of a set of addresses
  have hmass {E : Set (ℕ → Digit d)} (hE : MeasurableSet E) {S : Set (Vec d)}
      (h : ∀ᵐ y ∂μ.restrict I, address (chart m w y) ∈ E ↔ y ∈ S) :
      (P : Measure (ℕ → Digit d)) E = ProbabilityTheory.cond μ I S := by
    refine (Measure.map_apply hT hE).trans (measure_congr (eventuallyEqSet_iff.2 ?_))
    rw [hac]
    exact h
  have hgood : ∀ᵐ y ∂μ.restrict I, y ∈ I ∧ ∀ (l : ℤ) (z : Fin d → ℤ), cellOf l y = z ↔ y ∈ cube (latticePt l z) l :=
    (ae_restrict_mem hIm).and (ae_restrict_of_ae (ae_cellOf_eq_iff hμ))
  filter_upwards [hinfo, hpos, hgood] with x hx hxpos ⟨hxI, hxc⟩
  have hxw : cellOf m x = w := cellOf_eq_of_mem hxI
  set α := address (chart m w x) with hα
  let Q (n : ℕ) : Set (Vec d) := cube (latticePt (m - n) (cellOf (m - n) x)) (m - n)
  have hQI (n : ℕ) : Q n ⊆ I := Cells.cube_subset_of_mem (by omega) hxI ((hxc _ _).1 rfl)
  have hcyl (n : ℕ) : (P : Measure (ℕ → Digit d)) (cylinder α n) = ProbabilityTheory.cond μ I (Q n) :=
    hmass (measurableSet_cylinder _ _) <| hgood.mono fun y ⟨hyI, hyc⟩ ↦
      (mem_cylinder_chart hxw (cellOf_eq_of_mem hyI) n).trans (hyc _ _)
  have hcond {S : Set (Vec d)} (hS : S ⊆ I) : ProbabilityTheory.cond μ I S = (μ I)⁻¹ * μ S := by
    rw [ProbabilityTheory.cond_apply hIm, inter_eq_right.2 hS]
  have hQ0 (n : ℕ) : μ (Q n) ≠ 0 := fun h ↦ hxpos n (by rw [hcyl, hcond (hQI n), h, mul_zero])
  -- the law of a digit
  have hdigit (n : ℕ) (a : Digit d) : Stationary.digitProb (Stationary.condLaw P α n) a =
      (ProbabilityTheory.cond μ (Q n)).real
        (cube (latticePt (m - n - 1) fun i ↦ 3 * cellOf (m - n) x i + digitVal (a i)) (m - n - 1)) := by
    set R := cube (latticePt (m - n - 1) fun i ↦ 3 * cellOf (m - n) x i + digitVal (a i)) (m - n - 1)
    have h1 := Stationary.measure_cylinder_inter P α n (Stationary.measurableSet_firstDigit a)
    have h2 : (P : Measure (ℕ → Digit d)) (cylinder α n ∩ shift n ⁻¹' Stationary.firstDigit a) =
        ProbabilityTheory.cond μ I (Q n ∩ R) := by
      refine hmass ((measurableSet_cylinder _ _).inter (measurable_shift n (Stationary.measurableSet_firstDigit a))) <|
        hgood.mono fun y ⟨hyI, hyc⟩ ↦ ?_
      have hyw : cellOf m y = w := cellOf_eq_of_mem hyI
      refine Iff.trans (and_congr_right fun h ↦ ?_)
        (and_congr ((mem_cylinder_chart hxw hyw n).trans (hyc _ _)) (hyc _ _))
      have h' := (mem_cylinder_chart hxw hyw n).1 h
      have h3 : shift n (address (chart m w y)) 0 = address (chart m w y) n := congrArg _ (add_zero n)
      change shift n (address (chart m w y)) 0 = a ↔ _
      rw [h3, funext_iff (f := cellOf (m - n - 1) y)]
      simp only [cellOf_sub_one hyw, h', add_right_inj]
      exact ⟨fun e i ↦ by rw [e], digit_injective⟩
    rw [h2, hcyl, hcond (inter_subset_left.trans (hQI n)), hcond (hQI n), mul_assoc] at h1
    have hi0 := ENNReal.inv_ne_zero.2 (measure_ne_top μ I)
    have h4 := (ENNReal.mul_right_inj hi0 (ENNReal.inv_ne_top.2 h0)).1 h1
    rw [Stationary.digitProb, measureReal_def, measureReal_def, ProbabilityTheory.cond_apply (measurableSet_cube _ _), h4,
      ← mul_assoc, ENNReal.inv_mul_cancel (hQ0 n) (measure_ne_top _ _), one_mul]
  refine hx.congr fun n ↦ ?_
  have h5 : (P : Measure (ℕ → Digit d)).real (cylinder α n) = (μ.real I)⁻¹ * μ.real (Q n) := by
    rw [measureReal_def, hcyl, hcond (hQI n), ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [h5]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Stationary.digitEntropy, cellEntropy, sum_children]
  simp only [hdigit, Q]

end ScalarMultifractal.Typical
