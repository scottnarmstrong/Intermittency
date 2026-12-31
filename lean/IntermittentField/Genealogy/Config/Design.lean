module

public import IntermittentField.Genealogy.Config.Cells
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.CountGeo.Paths
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # The design of Step 3 (06:76)

Tiles are the cells of scale `n_* = l_+ + h`. The offsets satisfy `|r_i|_∞ ≤ 3^{l_+}`, so a point `W`
of the cube `B` of radius `ρ = (3^{n_*} - 2·3^{l_+})/2` has `W + r_i` in the same tile. The law of
the cells of `W + r_i`, `W` uniform in `B`, is a design with ambient scale `n_*`, slot scales `n_i`
and marginal constant `2` once `(1 - 2·3^{-h})^d ≥ 1/2`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The radius `ρ = (3^{l_+ + h} - 2·3^{l_+})/2` of the core of a tile. -/
@[expose] noncomputable def gnsplitCore (lp h : ℤ) : ℝ := ((3 : ℝ) ^ (lp + h) - 2 * 3 ^ lp) / 2

/-- The uniform law on the core of a tile, `W` of the design (the ball of radius `ρ` for `|·|_∞`). -/
@[expose] noncomputable def gnsplitNu (d : ℕ) (lp h : ℤ) : Measure (Vec d) :=
  cond volume (Metric.ball (0 : Vec d) (gnsplitCore lp h))

/-- The core of a tile has positive radius once `h ≥ 1`. -/
theorem gnsplitCore_pos {lp h : ℤ} (hh : 1 ≤ h) : 0 < gnsplitCore lp h := by
  have h3 : (0 : ℝ) < 3 ^ lp := zpow_pos (by norm_num) _
  have : (3 : ℝ) ^ (lp + h) = 3 ^ lp * 3 ^ h := zpow_add₀ (by norm_num) _ _
  have h4 : (3 : ℝ) ≤ 3 ^ h := by
    simpa using zpow_le_zpow_right₀ (a := (3 : ℝ)) (by norm_num) hh
  unfold gnsplitCore
  rw [this]
  nlinarith

/-- The uniform law on the core is a probability measure. -/
theorem gnsplitNu_isProbabilityMeasure {lp h : ℤ} (hh : 1 ≤ h) :
    IsProbabilityMeasure (gnsplitNu d lp h) := by
  have hρ := gnsplitCore_pos (lp := lp) hh
  have hpos : volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hρ⟩).ne'
  exact cond_isProbabilityMeasure_of_finite hpos measure_ball_lt_top.ne

/-- The ball of radius `ρ`, translated by `r` with `|r|_∞ ≤ 3^{l_+}`, lies in `□_{l_+ + h}`. -/
theorem gnsplit_norm_add_lt {lp h : ℤ} {W r : Vec d} (hW : W ∈ Metric.ball (0 : Vec d) (gnsplitCore lp h))
    (hr : ‖r‖ ≤ (3 : ℝ) ^ lp) : ‖W + r‖ < (3 : ℝ) ^ (lp + h) / 2 := by
  have := (norm_add_le W r).trans_lt (add_lt_add_of_lt_of_le (by simpa using hW) hr)
  refine this.trans_eq ?_
  unfold gnsplitCore
  ring

/-- The set of cell indices of scale `n` in a cube of scale `nst` is finite. -/
instance gnsplit_finite_cellIndex (n nst : ℤ) : Finite (cellIndex d n nst) :=
  (finite_cellIndex d n nst).to_subtype

variable {k : ℕ} (n : Fin k → ℤ) (r : Fin k → Vec d) (lp h : ℤ)

/-- The tuples of cells of scales `n_j` of the cube `□_{l_+ + h}`. -/
abbrev GnTup (d : ℕ) {k : ℕ} (n : Fin k → ℤ) (nst : ℤ) := (j : Fin k) → cellIndex d (n j) nst

/-- The points `W` for which the cells of the points `W + r_j` are the cells `T_j`. -/
@[expose] def gnsplitEvent (T : GnTup d n (lp + h)) : Set (Vec d) :=
  {W | ∀ j, cellOf (n j) (W + r j) = (T j : Fin d → ℤ)}

/-- The event of a tuple is measurable. -/
theorem measurableSet_gnsplitEvent (T : GnTup d n (lp + h)) :
    MeasurableSet (gnsplitEvent n r lp h T) := by
  have : gnsplitEvent n r lp h T = ⋂ j, (fun W : Vec d ↦ cellOf (n j) (W + r j)) ⁻¹'
      {(T j : Fin d → ℤ)} := by
    ext; simp [gnsplitEvent]
  rw [this]
  exact MeasurableSet.iInter fun j ↦
    ((gnsplit_measurable_cellOf _).comp (measurable_id.add_const _)) (measurableSet_singleton _)

/-- The events of distinct tuples are disjoint. -/
theorem disjoint_gnsplitEvent {T T' : GnTup d n (lp + h)} (hT : T ≠ T') :
    Disjoint (gnsplitEvent n r lp h T) (gnsplitEvent n r lp h T') := by
  refine Set.disjoint_left.2 fun W hW hW' ↦ hT (funext fun j ↦ Subtype.ext ?_)
  exact (hW j).symm.trans (hW' j)

variable {n r lp h}

/-- Every point of the core lies in the event of one tuple. -/
theorem gnsplit_ball_subset (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) :
    Metric.ball (0 : Vec d) (gnsplitCore lp h) ⊆ ⋃ T : GnTup d n (lp + h), gnsplitEvent n r lp h T := by
  intro W hW
  refine Set.mem_iUnion.2 ⟨fun j ↦ ⟨cellOf (n j) (W + r j),
    gnsplit_cellOf_mem (by have := hn j; omega) (gnsplit_norm_add_lt hW (hr j))⟩, fun j ↦ rfl⟩

variable (n r lp h)

/-- The weight of the tuple `T`: the probability that the cells of `W + r_j` are the `T_j`. -/
@[expose] noncomputable def gnsplitWeight (T : GnTup d n (lp + h)) : ℝ≥0∞ :=
  gnsplitNu d lp h (gnsplitEvent n r lp h T)

variable {n r lp h}

/-- The law `ν` gives mass `1` to every set containing the core. -/
theorem gnsplit_nu_superset (hh : 1 ≤ h) {S : Set (Vec d)}
    (hS : Metric.ball (0 : Vec d) (gnsplitCore lp h) ⊆ S) : gnsplitNu d lp h S = 1 := by
  have hρ := gnsplitCore_pos (lp := lp) hh
  have hpos : volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hρ⟩).ne'
  rw [gnsplitNu, cond_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.2 hS]
  exact ENNReal.inv_mul_cancel hpos measure_ball_lt_top.ne

/-- The weights of the tuples sum to `1`. -/
theorem gnsplit_hasSum_weight (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) :
    HasSum (gnsplitWeight n r lp h) 1 := by
  let _ : Fintype (GnTup d n (lp + h)) := Fintype.ofFinite _
  have hs : ∑ T, gnsplitWeight n r lp h T = 1 := by
    have hU : ∑ T, gnsplitWeight n r lp h T =
        gnsplitNu d lp h (⋃ T : GnTup d n (lp + h), gnsplitEvent n r lp h T) := by
      rw [measure_iUnion (fun T T' hT ↦ disjoint_gnsplitEvent n r lp h hT)
        (measurableSet_gnsplitEvent n r lp h), tsum_fintype]
      rfl
    rw [hU]
    exact gnsplit_nu_superset hh (gnsplit_ball_subset hh hn hr)
  exact hs ▸ hasSum_fintype _

/-- The design of Step 3: ambient scale `n_* = l_+ + h`, slot scales `n_j`, and the law of the
tuple of cells of the points `W + r_j`, `W` uniform on the core of a tile. -/
@[expose] noncomputable def gnsplitDesign (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp) (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp) :
    Design d k where
  ambient := lp + h
  slot := n
  slot_le := fun j ↦ by have := hn j; omega
  law := ⟨gnsplitWeight n r lp h, gnsplit_hasSum_weight hh hn hr⟩


/-- The marginal constant of the design is `2` once `(3^{l_+ + h})^d ≤ 2 (3^{l_+ + h} - 2·3^{l_+})^d`
(that is, `(1 - 2·3^{-h})^d ≥ 1/2`). -/
theorem gnsplitDesign_marginal (hh : 1 ≤ h) (hn : ∀ j, n j ≤ lp)
    (hr : ∀ j, ‖r j‖ ≤ (3 : ℝ) ^ lp)
    (hε : ((3 : ℝ) ^ (lp + h)) ^ d ≤ 2 * (2 * gnsplitCore lp h) ^ d) :
    (gnsplitDesign hh hn hr).HasMarginalConstant 2 := by
  refine ⟨by norm_num, fun j (Q : cellIndex d (n j) (lp + h)) ↦ ?_⟩
  change (gnsplitDesign hh hn hr).law.toOuterMeasure {T : GnTup d n (lp + h) | T j = Q} ≤
    ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (lp + h - n j))))
  let _ : Fintype (GnTup d n (lp + h)) := Fintype.ofFinite _
  have hρ := gnsplitCore_pos (lp := lp) hh
  set E : Set (Vec d) := {W | cellOf (n j) (W + r j) = (Q : Fin d → ℤ)} with hE
  have hEm : MeasurableSet E :=
    ((gnsplit_measurable_cellOf _).comp (measurable_id.add_const _)) (measurableSet_singleton _)
  have hlaw : ∀ T : GnTup d n (lp + h), (gnsplitDesign hh hn hr).law T = gnsplitWeight n r lp h T :=
    fun T ↦ rfl
  have h1 : ∀ T : GnTup d n (lp + h), {T : GnTup d n (lp + h) | T j = Q}.indicator
      (gnsplitWeight n r lp h) T = gnsplitNu d lp h (gnsplitEvent n r lp h T ∩ E) := by
    intro T
    by_cases hT : T j = Q
    · have : gnsplitEvent n r lp h T ∩ E = gnsplitEvent n r lp h T :=
        Set.inter_eq_left.2 fun W hW ↦ by
          show cellOf (n j) (W + r j) = (Q : Fin d → ℤ)
          rw [hW j, hT]
      rw [this, Set.indicator_of_mem (show T ∈ {T : GnTup d n (lp + h) | T j = Q} from hT)]
      rfl
    · have : gnsplitEvent n r lp h T ∩ E = ∅ :=
        Set.eq_empty_of_forall_notMem fun W ⟨hW1, hW2⟩ ↦
          hT (Subtype.ext ((hW1 j).symm.trans hW2))
      rw [this, Set.indicator_of_notMem (show T ∉ {T : GnTup d n (lp + h) | T j = Q} from hT),
        measure_empty]
  have h2 : (gnsplitDesign hh hn hr).law.toOuterMeasure {T : GnTup d n (lp + h) | T j = Q} ≤
      gnsplitNu d lp h E := by
    rw [PMF.toOuterMeasure_apply]
    refine le_of_eq_of_le (tsum_congr fun T : GnTup d n (lp + h) ↦ h1 T) ?_
    refine le_trans (le_of_eq (measure_iUnion (fun T T' hT ↦
      (disjoint_gnsplitEvent n r lp h hT).mono Set.inter_subset_left Set.inter_subset_left)
      (fun T ↦ (measurableSet_gnsplitEvent n r lp h T).inter hEm)).symm) ?_
    exact measure_mono (Set.iUnion_subset fun T ↦ Set.inter_subset_right)
  refine h2.trans ?_
  have hball : volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)) =
      ENNReal.ofReal ((2 * gnsplitCore lp h) ^ d) := by
    simp [Real.volume_pi_ball _ hρ]
  have h3 : (0 : ℝ) < 3 ^ n j := zpow_pos (by norm_num) _
  have ha : 0 < (2 * gnsplitCore lp h) ^ d := by positivity
  have hvE : volume E = ENNReal.ofReal ((3 ^ n j) ^ d) := by
    change volume ((fun W : Vec d ↦ W + r j) ⁻¹' {y : Vec d | cellOf (n j) y = Q}) = _
    rw [measure_preimage_add_right, gnsplit_volume_cellOf, ENNReal.ofReal_pow h3.le]
  have hc : (3 : ℝ) ^ (-((d : ℤ) * (lp + h - n j))) = (3 ^ n j) ^ d / ((3 : ℝ) ^ (lp + h)) ^ d := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_sub₀ (by norm_num)]
    congr 1
    ring
  calc gnsplitNu d lp h E
      = (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹ *
          volume (Metric.ball (0 : Vec d) (gnsplitCore lp h) ∩ E) := by
        rw [gnsplitNu, cond_apply Metric.isOpen_ball.measurableSet]
    _ ≤ (volume (Metric.ball (0 : Vec d) (gnsplitCore lp h)))⁻¹ * volume E :=
        by gcongr; exact Set.inter_subset_right
    _ = ENNReal.ofReal (((2 * gnsplitCore lp h) ^ d)⁻¹ * (3 ^ n j) ^ d) := by
        rw [hball, hvE, ← ENNReal.ofReal_inv_of_pos ha,
          ← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hc, inv_mul_eq_div]
        have hc' : 0 < ((3 : ℝ) ^ (lp + h)) ^ d := by positivity
        rw [← mul_div_assoc, div_le_div_iff₀ ha hc']
        nlinarith [pow_pos h3 d]

end IntermittentField
