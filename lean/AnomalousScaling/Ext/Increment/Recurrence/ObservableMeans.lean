module

public import AnomalousScaling.Ext.Increment.Recurrence.WindowObservable
public import AnomalousScaling.Ext.Increment.PointValues
import AnomalousScaling.Ext.Increment.Continuity
import AnomalousScaling.Ext.Increment.Specification
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.Proof.Recurrence.Observations
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Average

/-!
# The increment observable and the increment vectors

AZ, Section 14.4 (`e.inc.affine`, `sections/14-increments.tex:189-214`): on an unrotated window
centred at a point of `3^n ℤ^d` the observable of the affine solution of slope `ξ` is the average of
`|𝐡_{V,y} · ξ|^p`. So `S'°_V(a_l)` is at most the average of `|𝐡_{V,y}|^p`, and this average is at
most `d^p` times the supremum over the unit slopes.
-/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Topology

namespace AnomalousScaling

variable {d : ℕ}

private theorem ballAverage_comp_add (u : Vec d → ℝ) (x c : Vec d) (ε : ℝ) :
    ⨍ w in Metric.ball x ε, u (w + c) = ⨍ w in Metric.ball (x + c) ε, u w := by
  have hpre : (fun w : Vec d ↦ w + c) ⁻¹' Metric.ball (x + c) ε = Metric.ball x ε := by
    ext w
    simp only [Set.mem_preimage, Metric.mem_ball, dist_add_right]
  have hm := measurePreserving_add_right (volume : Measure (Vec d)) c
  have he := (Homeomorph.addRight c).measurableEmbedding
  have hv := hm.measure_preimage_emb he (Metric.ball (x + c) ε)
  rw [hpre] at hv
  rw [setAverage_eq, setAverage_eq, ← hm.setIntegral_preimage_emb he u, hpre, measureReal_def,
    measureReal_def, hv]

private theorem increment_vecNorm_le_sum_abs (v : Vec d) : vecNorm v ≤ ∑ i, |v i| := by
  have hs : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (sq_le_sq₀ (vecNorm_nonneg _) hs).1 ?_
  rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (v i))
  exact (by rw [sq_abs, sq] : v i * v i = |v i| ^ 2).le

/-- The average of the powers of vectors, from the averages for each coordinate. -/
theorem average_vecNorm_rpow_le [NeZero d] {n l : ℤ} {p : ℝ} (hp : 1 ≤ p)
    (H : cellIndex d n l → Vec d) {A : ℝ≥0∞}
    (hA : ∀ i, (∑ᶠ y, ENNReal.ofReal |H y i| ^ p) / ((cellIndex d n l).ncard : ℝ≥0∞) ≤ A) :
    ENNReal.ofReal (cellAvg (cellIndex d n l) fun y ↦ vecNorm (H y) ^ p) ≤
      (d : ℝ≥0∞) ^ p * A := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have : Finite (cellIndex d n l) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n l)
  have hne : 0 < ((cellIndex d n l).ncard : ℝ) :=
    Nat.cast_pos.2 ((Set.ncard_pos (finite_cellIndex d n _)).2
      ⟨0, Proof.recurrence_zero_mem_cellIndex d n _⟩)
  simp only [finsum_eq_sum_of_fintype] at hA
  have hpt (y) : ENNReal.ofReal (vecNorm (H y) ^ p) ≤
      (d : ℝ≥0∞) ^ (p - 1) * ∑ i, ENNReal.ofReal |H y i| ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) hp0]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (increment_vecNorm_le_sum_abs (H y)))
      hp0).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ
      (fun i ↦ ENNReal.ofReal |H y i|) hp).trans_eq ?_
    rw [Finset.card_univ, Fintype.card_fin]
  unfold cellAvg
  simp only [Nat.card_coe_set_eq, finsum_eq_sum_of_fintype]
  rw [ENNReal.ofReal_div_of_pos hne, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _]
  calc
    _ ≤ (∑ y, (d : ℝ≥0∞) ^ (p - 1) * ∑ i, ENNReal.ofReal |H y i| ^ p) /
        ((cellIndex d n l).ncard : ℝ≥0∞) := by
      gcongr with y
      exact hpt y
    _ = (d : ℝ≥0∞) ^ (p - 1) * ∑ i, (∑ y, ENNReal.ofReal |H y i| ^ p) /
        ((cellIndex d n l).ncard : ℝ≥0∞) := by
      rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (d : ℝ≥0∞) ^ (p - 1) * ∑ _i : Fin d, A := by
      gcongr with i
      exact hA i
    _ = _ := by
      have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne d
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      congr 1
      conv_lhs => rw [← ENNReal.rpow_one (d : ℝ≥0∞), ← ENNReal.rpow_mul, one_mul]
      rw [← ENNReal.rpow_add _ _ hd0 (ENNReal.natCast_ne_top d), sub_add_cancel]

variable [NeZero d] {ν : ℝ} {n : ℤ} {r : ℝ} {e' : Vec d} {V : Root.Window d} {z : Fin d → ℤ}

/-- The ball increment of an affine solution is the component of the increment vector. -/
theorem ballIncrement_solution_eq (hd : 2 ≤ d) (hν : 0 < ν) (hrot : V.rot = 1)
    (hz : V.centre = latticePt n z) (hl : n + 2 ≤ V.scale) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1)
    (ω : ℤ → ShellField d) (ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω))
    (ξ : Vec d) (y : cellIndex d n (V.scale - 2)) :
    ballIncrement r (latticePt n y + (3 : ℝ) ^ n • ϑ.1)
      (latticePt n y + (3 : ℝ) ^ n • ϑ.1 + r • e')
      (fun w ↦ TwoLevel.solutionFun V.carrier (rotCube_isDomain V.rot.2 V.centre V.scale)
        (coeffField ν V.scale ω) ha ξ 0 (matVecMul (V.rot : Mat d) (w + V.centre))) =
      ENNReal.ofReal |vecDot (incrementVector hν n V.scale hl z (z + y)
        (by simp) ϑ r hr e' he' ω) ξ| := by
  have hr0 : 0 < r := (zpow_pos three_pos _).trans hr.1
  have hone : ∀ w : Vec d, matVecMul (V.rot : Mat d) w = w := fun w ↦ by
    rw [hrot]
    exact Matrix.one_mulVec w
  have hW : V.carrier = cube (latticePt n z) V.scale := by
    change (matVecMul (V.rot : Mat d)) '' cube V.centre V.scale = _
    rw [funext hone, Set.image_id', hz]
  have key : ∀ (W : Set (Vec d)) (_ : W = cube (latticePt n z) V.scale)
      (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
      (ha : IsUniformlyElliptic W (coeffField ν V.scale ω)),
      TwoLevel.solutionFun W hW (coeffField ν V.scale ω) ha ξ 0 =
        TwoLevel.solutionFun (cube (latticePt n z) V.scale) (cube_isDomain _ V.scale)
          (coeffField ν V.scale ω)
          (coeffField_isUniformlyElliptic hν V.scale ω (cube_isDomain _ V.scale).2.1) ξ 0 := by
    rintro W rfl _ _
    rfl
  obtain ⟨s₀, s₁, h₀, h₁, hs⟩ := incrementVector_spec hν n V.scale hl z (z + y) (by simp) r hr
    e' he' ω ϑ hd ξ
  have hpt : latticePt n (z + y.1) + (3 : ℝ) ^ n • ϑ.1 =
      latticePt n y + (3 : ℝ) ^ n • ϑ.1 + latticePt n z := by
    ext i
    simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
    ring
  rw [hs, abs_div, abs_of_pos hr0,
    key V.carrier hW (rotCube_isDomain V.rot.2 V.centre V.scale) ha]
  simp only [hone, hz]
  refine ballIncrement_eq ?_ ?_
  · simp only [ballAverage_comp_add, ← hpt]
    exact h₀
  · simp only [ballAverage_comp_add, add_right_comm _ (r • e'), ← hpt]
    exact h₁

omit [NeZero d] in
/-- The ball increment of a function with a continuous representative, read after a translation. -/
theorem ballIncrement_eq_of_continuousOn {U : Set (Vec d)} (hU : IsOpen U) {u w : Vec d → ℝ}
    (hw : ContinuousOn w U) (hwi : IntegrableOn w U) (hu : u =ᵐ[volume.restrict U] w)
    {r : ℝ} (hr : 0 < r) {x x' c : Vec d} (hx : x + c ∈ U) (hx' : x' + c ∈ U) :
    ballIncrement r x x' (fun y ↦ u (y + c)) =
      ENNReal.ofReal |(w (x' + c) - w (x + c)) / r| := by
  rw [abs_div, abs_of_pos hr]
  refine ballIncrement_eq ?_ ?_
  · simp only [ballAverage_comp_add]
    exact tendsto_increment_ballAverage hU hw hwi hu hx
  · simp only [ballAverage_comp_add]
    exact tendsto_increment_ballAverage hU hw hwi hu hx'

omit [NeZero d] in
/-- The average of the powers `|f y|^p` over the cells, in `ℝ≥0∞`. -/
private theorem ofReal_cellAvg_abs_rpow {k : ℤ} (f : cellIndex d n k → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ |f y| ^ p) =
      (∑ᶠ y, ENNReal.ofReal |f y| ^ p) / ((cellIndex d n k).ncard : ℝ≥0∞) := by
  have : Finite (cellIndex d n k) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n k)
  have hne : 0 < ((cellIndex d n k).ncard : ℝ) :=
    Nat.cast_pos.2 ((Set.ncard_pos (finite_cellIndex d n _)).2 ⟨0, Proof.recurrence_zero_mem_cellIndex d n _⟩)
  unfold cellAvg
  simp only [Nat.card_coe_set_eq, finsum_eq_sum_of_fintype,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]
  rw [ENNReal.ofReal_div_of_pos hne, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]

/-- The observable of an affine solution is the average of the powers of `𝐡_{V,y} · ξ`. -/
theorem incrementObservable_solution_eq (hd : 2 ≤ d) (hν : 0 < ν) (hrot : V.rot = 1)
    (hz : V.centre = latticePt n z) (hl : n + 2 ≤ V.scale) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 0 ≤ p) (ω : ℤ → ShellField d)
    (ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω)) (ξ : Vec d) :
    incrementObservable n ϑ r e' p V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) (coeffField ν V.scale ω) ha ξ 0) =
      ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
        |vecDot (incrementVector hν n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω) ξ| ^ p) := by
  rw [ofReal_cellAvg_abs_rpow _ hp]
  unfold incrementObservable
  simp only [ballIncrement_solution_eq hd hν hrot hz hl ϑ hr he' ω ha ξ]

/-- `S'°_V(a_l) ≤ ⨍_y |𝐡_{V,y}|^p`, at each unit slope. -/
theorem incrementObservable_solution_le (hd : 2 ≤ d) (hν : 0 < ν) (hrot : V.rot = 1)
    (hz : V.centre = latticePt n z) (hl : n + 2 ≤ V.scale) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 0 ≤ p) (ω : ℤ → ShellField d)
    (ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω)) {ξ : Vec d}
    (hξ : vecNorm ξ = 1) :
    incrementObservable n ϑ r e' p V (TwoLevel.solutionFun V.carrier
      (rotCube_isDomain V.rot.2 V.centre V.scale) (coeffField ν V.scale ω) ha ξ 0) ≤
      ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
        vecNorm (incrementVector hν n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p) := by
  have : Finite (cellIndex d n (V.scale - 2)) := (finite_cellIndex d n _).to_subtype
  have := Fintype.ofFinite (cellIndex d n (V.scale - 2))
  rw [incrementObservable_solution_eq hd hν hrot hz hl ϑ hr he' hp ω ha ξ]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ ?_) (Nat.cast_nonneg _)
  refine Real.rpow_le_rpow (abs_nonneg _) ((abs_vecDot_le_vecNorm_mul_vecNorm _ _).trans_eq ?_) hp
  rw [hξ, mul_one]

/-- `⨍_y |𝐡_{V,y}|^p ≤ d^p S'°_V(a_l)`, for any bound of the observable at the unit slopes. -/
theorem incrementVector_average_le (hd : 2 ≤ d) (hν : 0 < ν) (hrot : V.rot = 1)
    (hz : V.centre = latticePt n z) (hl : n + 2 ≤ V.scale) (ϑ : cube (0 : Vec d) 0)
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) (he' : vecNorm e' = 1) {p : ℝ}
    (hp : 1 ≤ p) (ω : ℤ → ShellField d)
    (ha : IsUniformlyElliptic V.carrier (coeffField ν V.scale ω)) {A : ℝ≥0∞}
    (hA : ∀ ξ : Vec d, vecNorm ξ = 1 → incrementObservable n ϑ r e' p V
      (TwoLevel.solutionFun V.carrier (rotCube_isDomain V.rot.2 V.centre V.scale)
        (coeffField ν V.scale ω) ha ξ 0) ≤ A) :
    ENNReal.ofReal (cellAvg (cellIndex d n (V.scale - 2)) fun y ↦
      vecNorm (incrementVector hν n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω) ^ p) ≤
      (d : ℝ≥0∞) ^ p * A := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  set H := fun y : cellIndex d n (V.scale - 2) ↦
    incrementVector hν n V.scale hl z (z + y) (by simp) ϑ r hr e' he' ω with hH
  have hunit (i : Fin d) : vecNorm (Pi.single i 1 : Vec d) = 1 := by
    rw [← sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one, vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    simp [Pi.single_apply]
  have hA' (i : Fin d) : (∑ᶠ y, ENNReal.ofReal |H y i| ^ p) /
      ((cellIndex d n (V.scale - 2)).ncard : ℝ≥0∞) ≤ A := by
    refine le_trans (le_of_eq ?_) (hA (Pi.single i 1) (hunit i))
    have hdot (y) : vecDot (H y) (Pi.single i 1) = H y i := by simp [vecDot, Pi.single_apply]
    rw [incrementObservable_solution_eq hd hν hrot hz hl ϑ hr he' hp0 ω ha,
      ofReal_cellAvg_abs_rpow _ hp0]
    exact congrArg (· / _) (finsum_congr fun y ↦
      congrArg (fun t : ℝ ↦ ENNReal.ofReal |t| ^ p) (hdot y).symm)
  exact average_vecNorm_rpow_le hp H hA'

end AnomalousScaling
