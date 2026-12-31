module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Model.Core.Rotation
import AnomalousScaling.Fresh.Inner.Cells
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import AnomalousScaling.Weighted.Defs.Window
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Corollaries.LLN.Single
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Variance.Main.Cells
import ScalarMultifractal.WeightedRecursion.Averages

/-!
# The triadic averages of a field in `L¹` (Section 7.4)

For a cube `R = x + □_i`, `P_j g` is the function equal to the mean of `g` on each of the triadic
subcubes of `R` of scale `i - j` (*The intermittent field*, Section 11.1), and
`M₁(R; f) = 3^{-i} ⨍_R |f - (f)_R|` (`sections/07-levels.tex:7`). This file defines
`‖P_j g‖_{L̲¹(R)}` and `M₁`, and gives the algebra of the averages over nested families.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- `‖P_j g‖_{L̲¹(x + □_i)}`: the average over the triadic subcubes `Q` of scale `i - j` of
`|(g)_Q|`. -/
@[expose] noncomputable def projNorm (x : Vec d) (i : ℤ) (g : Vec d → Vec d) (j : ℕ) : ℝ :=
  cellAvg (cellIndex d (i - j) i) fun y ↦
    vecNorm (volumeAverageVec (cube (x + latticePt (i - j) y.1) (i - j)) g)

/-- `M₁(Q; f) = 3^{-i} ‖f - (f)_Q‖_{L̲¹(Q)}` for a cube `Q` of scale `i`. -/
@[expose] noncomputable def oscillationOne (Q : Set (Vec d)) (i : ℤ) (f : Vec d → ℝ) : ℝ :=
  (3 : ℝ) ^ (-i) * volumeAverage Q fun p ↦ |f p - volumeAverage Q f|

theorem projNorm_nonneg (x : Vec d) (i : ℤ) (g : Vec d → Vec d) (j : ℕ) :
    0 ≤ projNorm x i g j :=
  dpair_cellAvg_nonneg (finite_cellIndex d _ _) fun _ ↦ vecNorm_nonneg _

/-- `P_0 g` is the mean of `g`. -/
theorem projNorm_zero (x : Vec d) (i : ℤ) (g : Vec d → Vec d) :
    projNorm x i g 0 = vecNorm (volumeAverageVec (cube x i) g) := by
  have h (n : ℤ) (hn : n = i) : (cellAvg (cellIndex d n i) fun y ↦
      vecNorm (volumeAverageVec (cube (x + latticePt n y.1) n) g)) =
      vecNorm (volumeAverageVec (cube x i) g) := by
    subst hn
    rw [IntermittentField.Corollaries.LLN.cellAvg_of_eq_singleton (Fresh.cellIndex_self_eq_singleton d n)
      (fun y ↦ vecNorm (volumeAverageVec (cube (x + latticePt n y) n) g))]
    rw [show latticePt n (0 : Fin d → ℤ) = 0 by ext; simp [latticePt], add_zero]
  exact h _ (by simp)

theorem oscillationOne_nonneg (Q : Set (Vec d)) (i : ℤ) (f : Vec d → ℝ) :
    0 ≤ oscillationOne Q i f :=
  mul_nonneg (zpow_nonneg three_pos.le _) (compare_average_nonneg fun _ ↦ abs_nonneg _)

/-! ### Averages over one set -/

theorem volume_real_cube_ne_zero (c : Vec d) (k : ℤ) : (volume (cube c k)).toReal ≠ 0 :=
  (ENNReal.toReal_pos (volume_cube_pos c k).ne' (volume_cube_lt_top c k).ne).ne'

theorem volumeAverage_mono_of_le {S : Set (Vec d)} (hS : MeasurableSet S) {f g : Vec d → ℝ}
    (hf : IntegrableOn f S) (hg : IntegrableOn g S) (h : ∀ p ∈ S, f p ≤ g p) :
    volumeAverage S f ≤ volumeAverage S g :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on hf hg hS h) (inv_nonneg.2 ENNReal.toReal_nonneg)

theorem abs_volumeAverage_le_abs (S : Set (Vec d)) (f : Vec d → ℝ) :
    |volumeAverage S f| ≤ volumeAverage S fun p ↦ |f p| := by
  rw [volumeAverage, abs_mul, abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.2 ENNReal.toReal_nonneg)

theorem integrableOn_abs_sub {c : Vec d} {k : ℤ} {f : Vec d → ℝ} (hf : IntegrableOn f (cube c k))
    (r : ℝ) : IntegrableOn (fun p ↦ |f p - r|) (cube c k) :=
  (hf.sub (integrableOn_const (volume_cube_lt_top c k).ne)).abs

/-- The mean is a minimizer of the `L¹` deviation, up to the factor `2`. -/
theorem average_abs_sub_average_le {c : Vec d} {k : ℤ} {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube c k)) (r : ℝ) :
    (volumeAverage (cube c k) fun p ↦ |f p - volumeAverage (cube c k) f|) ≤
      2 * volumeAverage (cube c k) fun p ↦ |f p - r| := by
  have hc (t : ℝ) : IntegrableOn (fun _ : Vec d ↦ t) (cube c k) :=
    integrableOn_const (volume_cube_lt_top c k).ne
  have h1 : |r - volumeAverage (cube c k) f| ≤ volumeAverage (cube c k) fun p ↦ |f p - r| := by
    have h2 := Homogenization.volumeAverage_add hf (hc (-r))
    rw [compare_average_const (volume_real_cube_ne_zero _ _)] at h2
    rw [abs_sub_comm, sub_eq_add_neg, ← h2]
    exact abs_volumeAverage_le_abs _ _
  have h3 := volumeAverage_mono_of_le (measurableSet_cube c k) (integrableOn_abs_sub hf _)
    ((integrableOn_abs_sub hf r).add (hc |r - volumeAverage (cube c k) f|)) fun p _ ↦
      (sub_add_sub_cancel (f p) r _ ▸ abs_add_le _ _ :
        |f p - volumeAverage (cube c k) f| ≤ |f p - r| + |r - volumeAverage (cube c k) f|)
  have h4 := Homogenization.volumeAverage_add (integrableOn_abs_sub hf r) (hc |r - volumeAverage (cube c k) f|)
  rw [compare_average_const (volume_real_cube_ne_zero _ _)] at h4
  have h5 := h3.trans_eq h4
  linarith

/-- The sum of the coordinates in absolute value, averaged, bounds the mean of the field. -/
theorem vecNorm_volumeAverageVec_le (S : Set (Vec d)) (g : Vec d → Vec d) :
    vecNorm (volumeAverageVec S g) ≤ ∑ a, volumeAverage S fun p ↦ |g p a| :=
  (TwoLevel.chain_vecNorm_le_sum _).trans
    (Finset.sum_le_sum fun a _ ↦ abs_volumeAverage_le_abs S fun p ↦ g p a)

/-! ### Averages over the cells -/

/-- Averages over the subcubes of scale `n` of the averages over them. -/
theorem volumeAverage_eq_cellAvg {n k : ℤ} (hk : n ≤ k) (c : Vec d) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube c k)) :
    volumeAverage (cube c k) f =
      cellAvg (cellIndex d n k) fun y ↦ volumeAverage (cube (c + latticePt n y.1) n) f :=
  volumeAverage_cube_eq_cellAvg hk c hf

theorem cell_subset {n k : ℤ} (hk : n ≤ k) (c : Vec d) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n k) :
    cube (c + latticePt n y) n ⊆ cube c k :=
  (cube_cellPartition hk c).2.1 y hy

/-- `P_{j+m}` of a cube is the average over its subcubes of depth `m` of `P_j`. -/
theorem cellAvg_projNorm (c : Vec d) (k : ℤ) (g : Vec d → Vec d) (m j : ℕ) :
    (cellAvg (cellIndex d (k - m) k) fun v ↦ projNorm (c + latticePt (k - m) v.1) (k - m) g j) =
      projNorm c k g (j + m) := by
  have e : k - (m : ℤ) - j = k - ((j + m : ℕ) : ℤ) := by push_cast; ring
  unfold projNorm
  rw [← e]
  exact (WeightedRecursion.cellAvg_nested (by lia) (by lia)
    (fun z ↦ vecNorm (volumeAverageVec (cube z (k - m - j)) g)) c).symm

/-- `‖P_j g‖_{L̲¹}` is at most the `L̲¹` norm of the coordinates. -/
theorem projNorm_le {c : Vec d} {k : ℤ} {g : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k)) (j : ℕ) :
    projNorm c k g j ≤ ∑ a, volumeAverage (cube c k) fun p ↦ |g p a| := by
  have h := dpair_cellAvg_mono (finite_cellIndex d (k - j) k) fun y ↦
    vecNorm_volumeAverageVec_le (cube (c + latticePt (k - j) y.1) (k - j)) g
  refine h.trans_eq ?_
  have h1 := dpair_cellAvg_finset_sum (finite_cellIndex d (k - j) k) Finset.univ
    (fun a y ↦ volumeAverage (cube (c + latticePt (k - j) y.1) (k - j)) fun p ↦ |g p a|) 1
  simp only [div_one] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun a _ ↦ (volumeAverage_eq_cellAvg (by lia) c (hg a).abs).symm

/-- Two fields: `‖P_j g‖ ≤ ‖P_j h‖ + ‖g - h‖`. -/
theorem projNorm_le_add {c : Vec d} {k : ℤ} {g h : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k))
    (hh : ∀ a, IntegrableOn (fun p ↦ h p a) (cube c k)) (j : ℕ) :
    projNorm c k g j ≤
      projNorm c k h j + ∑ a, volumeAverage (cube c k) fun p ↦ |g p a - h p a| := by
  refine le_trans ?_ (add_le_add_right (projNorm_le (g := fun p a ↦ g p a - h p a)
    (fun a ↦ (hg a).sub (hh a)) j) _)
  unfold projNorm
  rw [← gndesc_cellAvg_add (finite_cellIndex d (k - j) k)]
  refine dpair_cellAvg_mono (finite_cellIndex d (k - j) k) fun y ↦ ?_
  have hs := cell_subset (by lia : k - (j : ℤ) ≤ k) c y.2
  refine le_trans (le_of_eq (congrArg vecNorm (funext fun a ↦ ?_))) (TwoLevel.chain_vecNorm_add_le _ _)
  have h1 := Homogenization.volumeAverage_add ((hh a).mono_set hs) (((hg a).sub (hh a)).mono_set hs)
  simp only [add_sub_cancel] at h1
  exact h1

/-- The weighted series of the projections converges. -/
theorem summable_projNorm {c : Vec d} {k : ℤ} {g : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k)) :
    Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm c k g j := by
  have h3 : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one h3).summable.add
    (summable_geometric_of_norm_lt_one h3)).mul_right
      (∑ a, volumeAverage (cube c k) fun p ↦ |g p a|)
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by positivity) (projNorm_nonneg ..))
    (fun j ↦ ?_) hs
  have e : ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) = (j : ℝ) * (1 / 3) ^ j + (1 / 3) ^ j := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left (projNorm_le hg j) (by positivity)

end ScalarMultifractal.Levels.LOne
