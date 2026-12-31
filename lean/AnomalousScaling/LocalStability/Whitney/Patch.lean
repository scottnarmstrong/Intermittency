module

public import Homogenization.Geometry.CubeMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening
import Algsuperdiff.Section5.Support.VecGauge

/-!
# The radius and scale of the graded patch

This is the field-independent geometry of AZ Definition 12.1, with Euclidean
distance for neighborhoods and the supremum metric for axis-aligned cubes.
-/

public section

namespace AnomalousScaling.LocalStability.Whitney

open Homogenization Metric
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The concentric dilation of a grid cube, in the supremum metric. -/
@[expose] def dilatedCube (a : ℝ) (Q : TriadicCube d) : Set (Vec d) :=
  ball (cubeCenter Q) (a * cubeRadius Q)

/-- The Euclidean neighborhood of the grandchild on which the radius is constant. -/
@[expose] def nearNeighbourhood (W : Set (Vec d)) (L : ℤ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  thickening (2 * Real.sqrt d * (3 : ℝ) ^ L) (WithLp.toLp 2 '' W)

/-- The slope of the radius in AZ Definition 12.1(a). -/
@[expose] def patchDelta (d : ℕ) : ℝ := (4 * Real.sqrt d)⁻¹

/-- The signed radius of the graded patch. -/
@[expose] def patchRadius (W : Set (Vec d)) (L : ℤ) (x : Vec d) : ℝ :=
  (3 : ℝ) ^ L - patchDelta d * infDist (WithLp.toLp 2 x) (nearNeighbourhood W L)

/-- The patch (N_\delta) is the region of positive radius. -/
@[expose] def patch (W : Set (Vec d)) (L : ℤ) : Set (Vec d) :=
  {x | 0 < patchRadius W L x}

/-- On the patch this gives the real local scale in the modified field. -/
@[expose] def localScale (W : Set (Vec d)) (L : ℤ) (x : Vec d) : ℝ :=
  Real.logb 3 (patchRadius W L x)

/-- A grid cube is admissible when the radius is at least three side lengths on its fivefold dilation. -/
@[expose] def Admissible (W : Set (Vec d)) (L : ℤ) (Q : TriadicCube d) : Prop :=
  ∀ x ∈ dilatedCube 5 Q, (3 : ℝ) ^ (Q.scale + 1) ≤ patchRadius W L x

/-- The Whitney family consists of admissible cubes with no larger admissible ancestor. -/
@[expose] def whitneyCubes (W : Set (Vec d)) (L : ℤ) : Set (TriadicCube d) :=
  {Q | Admissible W L Q ∧
    ∀ R, Admissible W L R → cubeSet Q ⊆ cubeSet R → R.scale ≤ Q.scale}

/-- The separation test of AZ 12:77, expressed by a pair of points witnessing strict inequality. -/
@[expose] def IsNear (W : Set (Vec d)) (L : ℤ) (Q : TriadicCube d) : Prop :=
  ∃ x ∈ dilatedCube 81 Q, ∃ y ∈ W,
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) <
      Real.sqrt d * (3 : ℝ) ^ L

theorem patchRadius_le (W : Set (Vec d)) (L : ℤ) (x : Vec d) :
    patchRadius W L x ≤ (3 : ℝ) ^ L :=
  sub_le_self _ (mul_nonneg (by unfold patchDelta; positivity) infDist_nonneg)

theorem patchRadius_eq_of_mem_nearNeighbourhood {W : Set (Vec d)} {L : ℤ} {x : Vec d}
    (hx : WithLp.toLp 2 x ∈ nearNeighbourhood W L) :
    patchRadius W L x = (3 : ℝ) ^ L := by
  rw [patchRadius, infDist_zero_of_mem hx, mul_zero, sub_zero]

theorem abs_patchRadius_sub_le [NeZero d] (W : Set (Vec d)) (L : ℤ) (x y : Vec d) :
    |patchRadius W L x - patchRadius W L y| ≤ dist x y / 4 := by
  have hd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  have he : dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)
      ≤ Real.sqrt d * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    exact Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm (x - y)
  have h := (lipschitz_infDist_pt (s := nearNeighbourhood W L)).dist_le_mul
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h
  unfold patchRadius
  rw [show (3 : ℝ) ^ L - patchDelta d * infDist (WithLp.toLp 2 x) (nearNeighbourhood W L) -
      (3 ^ L - patchDelta d * infDist (WithLp.toLp 2 y) (nearNeighbourhood W L)) =
      patchDelta d * (infDist (WithLp.toLp 2 y) (nearNeighbourhood W L) -
        infDist (WithLp.toLp 2 x) (nearNeighbourhood W L)) by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ patchDelta d by unfold patchDelta; positivity), abs_sub_comm]
  calc
    _ ≤ patchDelta d * (Real.sqrt d * dist x y) :=
      mul_le_mul_of_nonneg_left (h.trans he) (by unfold patchDelta; positivity)
    _ = dist x y / 4 := by unfold patchDelta; field_simp

end

end AnomalousScaling.LocalStability.Whitney
