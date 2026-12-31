module

public import IntermittentField.Genealogy.Config.Design
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Prelim.CountGeo.Whitney

/-! # The starting point `U₀` (Step 3 of Lemma 9.2, 06:76-79)

`gnsplitU d lp h s` is the law of the uniform point of the union `𝖦` of the cores of the tiles in `□_{s-2}`:
a tile `c` of scale `n_* = l_+ + h` is chosen uniformly and then the point `3^{n_*} c + W` with `W` of law
`gnsplitNu` (uniform on the ball of radius `ρ`). It has density at most `2 · 3^{-d(s-2)}` with respect
to Lebesgue measure on `□_{s-2}` (`gnsplitU_le`), and the cells of the points `U + r_j` form a tuple chosen by
the design `gnsplitDesign` (`gnsplitU_lintegral`). The set `𝖦` is the union of the sets `𝖳'` of the paper
with `𝖳'` replaced by its core. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The law of the starting point `U^♯` (and of `U₀` at the scale `s = m₀`): a tile of scale `l_+ + h`
of `□_{s-2}` chosen uniformly, and a point `W` uniform on its core. -/
@[expose] noncomputable def gnsplitU (d : ℕ) (lp h s : ℤ) : Measure (Vec d) :=
  ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞)⁻¹) • Measure.sum fun c : cellIndex d (lp + h) (s - 2) ↦
    (gnsplitNu d lp h).map fun W ↦ latticePt (lp + h) (c : Fin d → ℤ) + W

/-- The core of the tile `c` (a ball of radius `ρ` about its centre). -/
@[expose] def gnCore (lp h : ℤ) (c : Fin d → ℤ) : Set (Vec d) :=
  (fun x ↦ -latticePt (lp + h) c + x) ⁻¹' Metric.ball (0 : Vec d) (gnsplitCore lp h)

private theorem gn_cellOf_eq_zero {n : ℤ} {y : Vec d} (hy : ‖y‖ < (3 : ℝ) ^ n / 2) : cellOf n y = 0 := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  funext i
  have := abs_lt.1 (Real.norm_eq_abs _ ▸ ((pi_norm_lt_iff (by positivity)).1 hy i))
  have e : y i / 3 ^ n < 1 / 2 ∧ -(1 / 2) ≤ y i / 3 ^ n := by
    constructor
    · rw [div_lt_iff₀ h3]; linarith [this.2]
    · rw [le_div_iff₀ h3]; linarith [this.1]
  simp only [cellOf, Pi.zero_apply, round_eq_zero_iff, Set.mem_Ico]
  exact ⟨e.2, e.1⟩

private theorem gn_ball_lt {lp h : ℤ} :
    gnsplitCore lp h < (3 : ℝ) ^ (lp + h) / 2 := by
  have h3 : (0 : ℝ) < 3 ^ lp := zpow_pos (by norm_num) _
  unfold gnsplitCore
  linarith

private theorem gn_norm_lt {lp h : ℤ} {c : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ gnCore lp h c) : ‖-latticePt (lp + h) c + x‖ < (3 : ℝ) ^ (lp + h) / 2 :=
  (mem_ball_zero_iff.1 hx).trans gn_ball_lt

private theorem gn_cellOf_core {lp h : ℤ} {c : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ gnCore lp h c) : cellOf (lp + h) x = c := by
  have hW := gn_norm_lt hx
  have := gnsplit_cellOf_lattice_add (le_refl (lp + h)) c (-latticePt (lp + h) c + x)
  rw [add_neg_cancel_left, gn_cellOf_eq_zero hW] at this
  simpa using this

private theorem gn_disjoint {lp h : ℤ} {c c' : Fin d → ℤ} (hc : c ≠ c') :
    Disjoint (gnCore lp h c) (gnCore lp h c') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ hc ((gn_cellOf_core hx).symm.trans (gn_cellOf_core hx'))

private theorem gn_core_subset {lp h s : ℤ} (hs : lp + h ≤ s - 2) {c : Fin d → ℤ}
    (hc : c ∈ cellIndex d (lp + h) (s - 2)) : gnCore lp h c ⊆ cube 0 (s - 2) := by
  intro x hx
  refine cube_add_cell_subset (0 : Vec d) hs hc ?_
  have hW := gn_norm_lt hx
  have h3 : (0 : ℝ) < 3 ^ (lp + h) := zpow_pos (by norm_num) _
  rw [zero_add, cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  intro i
  have := abs_lt.1 (Real.norm_eq_abs _ ▸ ((pi_norm_lt_iff (by positivity)).1 hW i))
  change -(1 / 2) * 3 ^ (lp + h) < (-latticePt (lp + h) c + x) i ∧
    (-latticePt (lp + h) c + x) i < 1 / 2 * 3 ^ (lp + h)
  constructor <;> linarith [this.1, this.2]

variable {lp h s : ℤ}

private theorem gn_measurable_core (c : Fin d → ℤ) : MeasurableSet (gnCore (d := d) lp h c) :=
  Metric.isOpen_ball.measurableSet.preimage (measurable_const.add measurable_id)

private theorem gn_volume_ball (hh : 1 ≤ h) :
    volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)) = ENNReal.ofReal ((2 * gnsplitCore lp h) ^ d) := by
  have := gnsplitCore_pos (lp := lp) hh
  simp [Real.volume_pi_ball _ this]

private theorem gnsplitU_apply {S : Set (Vec d)} (hS : MeasurableSet S) :
    gnsplitU d lp h s S = ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
      ∑' c : cellIndex d (lp + h) (s - 2), (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹ *
        volume (gnCore lp h (c : Fin d → ℤ) ∩ S) := by
  rw [gnsplitU, Measure.smul_apply, Measure.sum_apply _ hS, smul_eq_mul]
  congr 1
  refine tsum_congr fun c ↦ ?_
  have hm : Measurable fun W : Vec d ↦ latticePt (lp + h) (c : Fin d → ℤ) + W :=
    measurable_const.add measurable_id
  rw [Measure.map_apply hm hS, gnsplitNu, cond_apply Metric.isOpen_ball.measurableSet]
  congr 1
  have : (Metric.ball (0 : Vec d) (gnsplitCore lp h)) ∩
      (fun W : Vec d ↦ latticePt (lp + h) (c : Fin d → ℤ) + W) ⁻¹' S =
      (fun W : Vec d ↦ latticePt (lp + h) (c : Fin d → ℤ) + W) ⁻¹' (gnCore lp h (c : Fin d → ℤ) ∩ S) := by
    ext W
    simp [gnCore]
  rw [this, measure_preimage_add]

/-- The law of `U^♯` is the normalized Lebesgue measure on the good set `𝖦 = ⋃_c core(c)`, which is a measurable
subset of `□_{s-2}`: `U^♯ = (N · |B_ρ|)⁻¹ • vol|_𝖦`, with `N` the number of tiles. -/
theorem gnsplitU_eq_restrict (hs : lp + h ≤ s - 2) :
    gnsplitU d lp h s = (((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
      (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹) •
      volume.restrict (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)) ∧
    MeasurableSet (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)) ∧
    (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)) ⊆ cube 0 (s - 2) := by
  have hm : MeasurableSet (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)) :=
    MeasurableSet.iUnion fun c ↦ gn_measurable_core _
  refine ⟨Measure.ext fun S hS ↦ ?_, hm, Set.iUnion_subset fun c ↦ gn_core_subset hs c.2⟩
  rw [gnsplitU_apply hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul,
    Set.inter_comm S (⋃ c : cellIndex d (lp + h) (s - 2), gnCore lp h (c : Fin d → ℤ)), Set.iUnion_inter,
    measure_iUnion (fun c c' hcc' ↦ (gn_disjoint (fun e ↦ hcc' (Subtype.ext e))).mono
      Set.inter_subset_left Set.inter_subset_left) (fun c ↦ (gn_measurable_core _).inter hS),
    ENNReal.tsum_mul_left, mul_assoc]

/-- The law of `U^♯` has density at most `2 · 3^{-d(s-2)}` on `□_{s-2}`, once `(1 - 2·3^{-h})^d ≥ 1/2`. -/
theorem gnsplitU_le (hh : 1 ≤ h) (hs : lp + h ≤ s - 2)
    (hε : ((3 : ℝ) ^ (lp + h)) ^ d ≤ 2 * (2 * gnsplitCore lp h) ^ d) :
    gnsplitU d lp h s ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) •
      volume.restrict (cube 0 (s - 2)) := by
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [gnsplitU_apply hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
  have hρ := gnsplitCore_pos (lp := lp) hh
  have h1 : ∑' c : cellIndex d (lp + h) (s - 2), volume (gnCore lp h (c : Fin d → ℤ) ∩ S) ≤
      volume (S ∩ cube 0 (s - 2)) := by
    rw [← measure_iUnion (fun c c' hcc' ↦ (gn_disjoint (fun e ↦ hcc' (Subtype.ext e))).mono
      Set.inter_subset_left Set.inter_subset_left)
      (fun c ↦ (gn_measurable_core _).inter hS)]
    refine measure_mono (Set.iUnion_subset fun c ↦ ?_)
    exact fun x hx ↦ ⟨hx.2, gn_core_subset hs c.2 hx.1⟩
  rw [ENNReal.tsum_mul_left]
  have hconst : ((Nat.card (cellIndex d (lp + h) (s - 2)) : ℝ≥0∞))⁻¹ *
      (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹ ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) := by
    rw [gn_volume_ball hh, Nat.card_coe_set_eq, TwoLevel.ncard_cellIndex_eq_pow hs]
    set A : ℝ := (3 : ℝ) ^ (d * (s - 2 - (lp + h)).toNat) with hA
    have hA0 : 0 < A := by positivity
    have hB0 : 0 < (2 * gnsplitCore lp h) ^ d := by positivity
    have hAX : A * ((3 : ℝ) ^ (lp + h)) ^ d = (3 : ℝ) ^ ((d : ℤ) * (s - 2)) := by
      rw [hA, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
      congr 1
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]
      ring
    have e1 : ((3 ^ (d * (s - 2 - (lp + h)).toNat) : ℕ) : ℝ≥0∞) = ENNReal.ofReal A := by
      rw [hA, ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [e1, ← ENNReal.ofReal_inv_of_pos hA0, ← ENNReal.ofReal_inv_of_pos hB0,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hA0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [zpow_neg, ← hAX, ← mul_inv]
    have e2 : 2 * (A * ((3 : ℝ) ^ (lp + h)) ^ d)⁻¹ = (A * ((3 : ℝ) ^ (lp + h)) ^ d / 2)⁻¹ := by
      field_simp
    rw [e2]
    exact inv_anti₀ (by positivity) (by nlinarith [hε, hA0])
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl h1)) ?_
  rw [← mul_assoc]
  exact mul_le_mul' hconst le_rfl

end IntermittentField
