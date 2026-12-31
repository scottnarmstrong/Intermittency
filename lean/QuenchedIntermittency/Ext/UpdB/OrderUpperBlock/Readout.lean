module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import AnomalousScaling.TwoLevel.A2.ChildPointwise
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The affine readout on a concentric cube

The best affine slope and the excess of a function on `x + □_l`, as functions of
the function itself. These are the two parts of the quantity `Φ_j` of Step 5d of
Section 11 (`sections/12-order.tex:174`). Both are subadditive, both are at most a
constant times the oscillation, and the pair passes to a smaller concentric cube
at the cost of a volume factor.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ} {x : Vec d} {l : ℤ}

/-- The slope of the affine function closest to `f` in `L²(x + □_l)`, and zero for
`f` not square integrable there. -/
@[expose] noncomputable def cubeSlope (x : Vec d) (l : ℤ) (f : Vec d → ℝ) : Vec d :=
  open scoped Classical in
  if h : MemLp f 2 (volume.restrict (cube x l)) then
    affineSlope (cube x l) (cube_isDomain x l) (h.toLp f) else 0

/-- The scale-invariant excess of `f` on `x + □_l`. -/
@[expose] noncomputable def cubeExcess (x : Vec d) (l : ℤ) (f : Vec d → ℝ) : ℝ :=
  affineExcessScaled l (cube x l) f

/-- `Φ = |∇ℓ(f, x + □_l)| + K E(f, x + □_l)`. -/
@[expose] noncomputable def cubeFit (K : ℝ) (x : Vec d) (l : ℤ) (f : Vec d → ℝ) : ℝ :=
  vecNorm (cubeSlope x l f) + K * cubeExcess x l f

theorem cubeSlope_eq {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeSlope x l f = affineSlope (cube x l) (cube_isDomain x l) (hf.toLp f) := by
  rw [cubeSlope, dite_eq_left hf]

theorem cubeExcess_nonneg (x : Vec d) (l : ℤ) (f : Vec d → ℝ) : 0 ≤ cubeExcess x l f :=
  mul_nonneg (zpow_nonneg zero_le_three _) (affineExcessRaw_nonneg _ _)

theorem cubeFit_nonneg {K : ℝ} (hK : 0 ≤ K) (x : Vec d) (l : ℤ) (f : Vec d → ℝ) :
    0 ≤ cubeFit K x l f :=
  add_nonneg (vecNorm_nonneg _) (mul_nonneg hK (cubeExcess_nonneg x l f))

theorem cubeSlope_minimizer {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    ∃ c, IsAffineMinimizer (cube x l) f c (cubeSlope x l f) := by
  rw [cubeSlope_eq hf]
  exact affineMinimizer_toLp (cube_isDomain x l) hf

theorem cubeSlope_congr {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict (cube x l)] g) :
    cubeSlope x l f = cubeSlope x l g := by
  by_cases hf : MemLp f 2 (volume.restrict (cube x l))
  · rw [cubeSlope_eq hf, cubeSlope_eq (hf.ae_eq h), (MemLp.toLp_eq_toLp_iff hf (hf.ae_eq h)).2 h]
  · have hg : ¬ MemLp g 2 (volume.restrict (cube x l)) := fun hg ↦ hf (hg.ae_eq h.symm)
    rw [cubeSlope, cubeSlope, dite_eq_right hf, dite_eq_right hg]

theorem cubeExcess_congr {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict (cube x l)] g) :
    cubeExcess x l f = cubeExcess x l g := by
  have hd (c : ℝ) (t : Vec d) :
      affineDistOn (cube x l) f c t = affineDistOn (cube x l) g c t := by
    unfold affineDistOn normalizedL2On volumeAverage
    exact congrArg Real.sqrt (congrArg _ (integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])))
  unfold cubeExcess affineExcessScaled affineExcessRaw affineDistSet
  simp only [hd]

theorem cubeSlope_add {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
    (hg : MemLp g 2 (volume.restrict (cube x l))) :
    cubeSlope x l (fun y ↦ f y + g y) = cubeSlope x l f + cubeSlope x l g := by
  rw [cubeSlope_eq hf, cubeSlope_eq hg, cubeSlope_eq (f := fun y ↦ f y + g y) (hf.add hg),
    ← (FirstOrder.osa_isLinearMap_affineSlope (cube_isDomain x l)).map_add]
  rfl

theorem cubeSlope_smul (t : ℝ) {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeSlope x l (fun y ↦ t * f y) = t • cubeSlope x l f := by
  rw [cubeSlope_eq hf, cubeSlope_eq (f := fun y ↦ t * f y) (hf.const_mul t),
    ← (FirstOrder.osa_isLinearMap_affineSlope (cube_isDomain x l)).map_smul]
  rfl

theorem memLp_affine (x : Vec d) (l : ℤ) (c : ℝ) (t : Vec d) :
    MemLp (affineEval c t) 2 (volume.restrict (cube x l)) := by
  have hc : Continuous (affineEval c t) := by
    unfold affineEval vecDot
    fun_prop
  have hb := (cube_isDomain x l).2.1
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact MemLp.of_bound hc.aestronglyMeasurable B
    ((ae_restrict_mem (cube_isDomain x l).1.measurableSet).mono fun y hy ↦ hB y (subset_closure hy))

/-- An affine competitor bounds the excess. -/
theorem cubeExcess_le_dist (x : Vec d) (l : ℤ) (f : Vec d → ℝ) (c : ℝ) (t : Vec d) :
    cubeExcess x l f ≤ (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) (fun y ↦ f y - affineEval c t y) :=
  mul_le_mul_of_nonneg_left (affineExcessRaw_le_affineDistOn _ _ c t) (zpow_nonneg zero_le_three _)

theorem cubeExcess_affine (x : Vec d) (l : ℤ) (c : ℝ) (t : Vec d) :
    cubeExcess x l (affineEval c t) = 0 := by
  refine le_antisymm ((cubeExcess_le_dist x l _ c t).trans_eq ?_) (cubeExcess_nonneg _ _ _)
  simp [normalizedL2On, volumeAverage]

theorem cubeSlope_affine (x : Vec d) (l : ℤ) (c : ℝ) (t : Vec d) :
    cubeSlope x l (affineEval c t) = t := by
  have hz := cubeExcess_affine x l c t
  have hmem := memLp_affine x l c t
  obtain ⟨c', hc'⟩ := cubeSlope_minimizer hmem
  have hraw : affineExcessRaw (cube x l) (affineEval c t) = 0 :=
    (mul_eq_zero.1 hz).resolve_left (zpow_ne_zero _ three_ne_zero)
  have hmin : IsAffineMinimizer (cube x l) (affineEval c t) c t := by
    unfold IsAffineMinimizer
    rw [hraw]
    simp [affineDistOn, normalizedL2On, volumeAverage]
  have h := vecNorm_slope_sub_le_of_subset_box (isBox_cube x l) (isBox_cube x l) subset_rfl hmem
    hmin hc'
  change _ ≤ 14 * (_ * cubeExcess x l (affineEval c t)) at h
  rw [hz, mul_zero, mul_zero] at h
  have h0 := norm_eq_zero.1 (le_antisymm h (vecNorm_nonneg _))
  exact sub_eq_zero.1 ((WithLp.toLp_eq_zero 2).1 h0)

/-- The excess is subadditive. -/
theorem cubeExcess_add_le {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
    (hg : MemLp g 2 (volume.restrict (cube x l))) :
    cubeExcess x l (fun y ↦ f y + g y) ≤ cubeExcess x l f + cubeExcess x l g := by
  obtain ⟨c, hc⟩ := cubeSlope_minimizer hf
  obtain ⟨c', hc'⟩ := cubeSlope_minimizer hg
  refine (cubeExcess_le_dist x l _ (c + c') (cubeSlope x l f + cubeSlope x l g)).trans ?_
  rw [cubeExcess, cubeExcess, affineExcessScaled, affineExcessScaled, ← mul_add, ← hc, ← hc']
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg _ (funext fun y ↦ ?_))
    (normalizedL2On_add_le (hf.sub (memLp_affine x l c _)) (hg.sub (memLp_affine x l c' _))))
    (zpow_nonneg zero_le_three _)
  simp only [affineEval, vecDot_add_left]
  ring

theorem cubeExcess_smul_le (t : ℝ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeExcess x l (fun y ↦ t * f y) ≤ |t| * cubeExcess x l f := by
  obtain ⟨c, hc⟩ := cubeSlope_minimizer hf
  refine (cubeExcess_le_dist x l _ (t * c) (t • cubeSlope x l f)).trans_eq ?_
  rw [cubeExcess, affineExcessScaled, ← hc, affineDistOn, mul_left_comm, ← normalizedL2On_const_mul]
  refine congrArg _ (congrArg _ (funext fun y ↦ ?_))
  simp only [affineEval, vecDot_smul_left]
  ring

theorem cubeExcess_le_oscillation (x : Vec d) (l : ℤ) (f : Vec d → ℝ) :
    cubeExcess x l f ≤ cubeOscillation (cube x l) l f :=
  mul_le_mul_of_nonneg_left (affineExcessRaw_le_normalizedL2On_sub_const _ _ _)
    (zpow_nonneg zero_le_three _)

theorem vecNorm_cubeSlope_le {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    vecNorm (cubeSlope x l f) ≤ 14 * cubeOscillation (cube x l) l f := by
  rw [cubeSlope_eq hf]
  exact FirstOrder.osa_vecNorm_affineSlope_le x l hf

theorem cubeFit_le_oscillation {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeFit 1 x l f ≤ 15 * cubeOscillation (cube x l) l f := by
  unfold cubeFit
  linarith only [vecNorm_cubeSlope_le hf, cubeExcess_le_oscillation x l f]

theorem cubeFit_add_le {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
    (hg : MemLp g 2 (volume.restrict (cube x l))) :
    cubeFit 1 x l (fun y ↦ f y + g y) ≤ cubeFit 1 x l f + cubeFit 1 x l g := by
  unfold cubeFit
  rw [cubeSlope_add hf hg]
  linarith only [cubeExcess_add_le hf hg,
    chain_vecNorm_add_le (cubeSlope x l f) (cubeSlope x l g)]

/-- The oscillation is at most the excess plus the slope. -/
theorem oscillation_le_cubeFit {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l f ≤ cubeFit 1 x l f := by
  obtain ⟨c, hc⟩ := cubeSlope_minimizer hf
  have h := (two_pyth (isBox_cube x l) hf hc).2
  rw [← vecNorm_sq_eq_vecNormSq] at h
  refine le_of_sq_le_sq (h.trans ?_) (cubeFit_nonneg zero_le_one x l f)
  unfold cubeFit
  change cubeExcess x l f ^ 2 + _ ≤ _
  nlinarith only [mul_nonneg (vecNorm_nonneg (cubeSlope x l f)) (cubeExcess_nonneg x l f),
    sq_nonneg (vecNorm (cubeSlope x l f))]

theorem oscillation_nonneg (Q : Set (Vec d)) (l : ℤ) (f : Vec d → ℝ) :
    0 ≤ cubeOscillation Q l f :=
  mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)

theorem oscillation_add_le {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube x l)))
    (hg : MemLp g 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l (fun y ↦ f y + g y) ≤
      cubeOscillation (cube x l) l f + cubeOscillation (cube x l) l g := by
  have hneg : cubeOscillation (cube x l) l (fun y ↦ -g y) = cubeOscillation (cube x l) l g := by
    unfold cubeOscillation
    refine congrArg _ (Eq.trans (congrArg _ (funext fun y ↦ ?_)) (normalizedL2On_neg _ _))
    simp only [volumeAverage, integral_neg]
    ring
  have h := FirstOrder.osa_cubeOscillation_sub_le x l hf hg.neg
  simp only [Pi.neg_apply, sub_neg_eq_add] at h
  exact h.trans_eq (congrArg _ hneg)

/-- The volume factor from `x + □_{v+n}` to `x + □_v`. -/
theorem volumeFactor_le (x : Vec d) (v : ℤ) (n : ℕ) :
    (3 : ℝ) ^ (v + n - v) * Real.sqrt ((volume (cube x (v + n))).toReal /
      (volume (cube x v)).toReal) ≤ ((3 : ℝ) ^ (d + 1)) ^ n := by
  rw [three_zpow_mul_sqrt_volume_cube, ← pow_mul, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) n)]

theorem memLp_child {f : Vec d → ℝ} {v : ℤ} (hvl : v ≤ l)
    (hf : MemLp f 2 (volume.restrict (cube x l))) : MemLp f 2 (volume.restrict (cube x v)) :=
  hf.mono_measure (Measure.restrict_mono (compare_cube_mono x hvl) le_rfl)

theorem oscillation_child_le {f : Vec d → ℝ} {v : ℤ} {n : ℕ} (hl : l = v + n)
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x v) v f ≤ ((3 : ℝ) ^ (d + 1)) ^ n * cubeOscillation (cube x l) l f := by
  subst hl
  exact (cubeOscillation_le_of_subset_box (isBox_cube x _) (isBox_cube x v)
    (compare_cube_mono x (by omega)) hf).trans
      (mul_le_mul_of_nonneg_right (volumeFactor_le x v n) (oscillation_nonneg _ _ _))

theorem cubeExcess_child_le {f : Vec d → ℝ} {v : ℤ} {n : ℕ} (hl : l = v + n)
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeExcess x v f ≤ ((3 : ℝ) ^ (d + 1)) ^ n * cubeExcess x l f := by
  subst hl
  exact (excess_le_of_subset_box (isBox_cube x _) (isBox_cube x v)
    (compare_cube_mono x (by omega)) hf).trans
      (mul_le_mul_of_nonneg_right (volumeFactor_le x v n) (cubeExcess_nonneg _ _ _))

theorem cubeSlope_child_le {f : Vec d → ℝ} {v : ℤ} {n : ℕ} (hl : l = v + n)
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    vecNorm (cubeSlope x v f - cubeSlope x l f) ≤
      14 * (((3 : ℝ) ^ (d + 1)) ^ n * cubeExcess x l f) := by
  subst hl
  obtain ⟨_, hc⟩ := cubeSlope_minimizer hf
  obtain ⟨_, hc'⟩ := cubeSlope_minimizer (memLp_child (v := v) (by omega) hf)
  exact (vecNorm_slope_sub_le_of_subset_box (isBox_cube x _) (isBox_cube x v)
    (compare_cube_mono x (by omega)) hf hc hc').trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (volumeFactor_le x v n) (cubeExcess_nonneg _ _ _)) (by norm_num))

/-- The readout on a smaller concentric cube: the volume comparison in the
fallback bound of `sections/12-order.tex:184`. -/
theorem cubeFit_child_le {K : ℝ} (hK : 1 ≤ K) {f : Vec d → ℝ} {v : ℤ} {n : ℕ} (hl : l = v + n)
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    cubeFit K x v f ≤ (15 * ((3 : ℝ) ^ (d + 1)) ^ n) * cubeFit K x l f := by
  have h₁ := cubeSlope_child_le hl hf
  have h₂ := cubeExcess_child_le hl hf
  have h₃ := chain_vecNorm_add_le (cubeSlope x v f - cubeSlope x l f) (cubeSlope x l f)
  rw [sub_add_cancel] at h₃
  have hD : 1 ≤ ((3 : ℝ) ^ (d + 1)) ^ n := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hE := cubeExcess_nonneg x l f
  have hξ := vecNorm_nonneg (cubeSlope x l f)
  unfold cubeFit
  set D := ((3 : ℝ) ^ (d + 1)) ^ n
  have hDE : 0 ≤ D * cubeExcess x l f := mul_nonneg (zero_le_one.trans hD) hE
  have h₄ := mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hK)
  have h₅ := mul_le_mul_of_nonneg_right hK hDE
  have h₆ := mul_le_mul_of_nonneg_right hD hξ
  linarith only [h₁, h₃, h₄, h₅, h₆, hξ]

end QuenchedIntermittency.OrderBlock
