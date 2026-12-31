module

public import ScalarMultifractal.Levels.LOne.Projections
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Genealogy.Descent.Startup

/-!
# Means over neighbouring triadic cubes (Lemma 7.4(b))

The difference of the means of a `C¹` function over two adjacent cubes of scale `k` is the integral
of the normal derivative against a tent function. Up to its mean the tent is `± (x_a - c_a)` on
each cube, and the moment `⨍_Q (x_a - c_a) g_a` is computed from the means of `g` over the triadic
subcubes, scale by scale.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- The `L̲¹` norm of the coordinates of a field. -/
@[expose] noncomputable def coordNorm (c : Vec d) (k : ℤ) (g : Vec d → Vec d) : ℝ :=
  ∑ a, volumeAverage (cube c k) fun p ↦ |g p a|

/-- The bound for one cube: `N + 1` scales of the projections and a remainder. -/
@[expose] noncomputable def scaleSum (c : Vec d) (k : ℤ) (g : Vec d → Vec d) (N : ℕ) : ℝ :=
  3 * ∑ l ∈ Finset.range (N + 1), (3 : ℝ) ^ (k - l) * projNorm c k g l +
    (3 : ℝ) ^ (k - N) * coordNorm c k g

theorem coordNorm_nonneg (c : Vec d) (k : ℤ) (g : Vec d → Vec d) : 0 ≤ coordNorm c k g :=
  Finset.sum_nonneg fun _ _ ↦ compare_average_nonneg fun _ ↦ abs_nonneg _

theorem scaleSum_nonneg (c : Vec d) (k : ℤ) (g : Vec d → Vec d) (N : ℕ) : 0 ≤ scaleSum c k g N :=
  add_nonneg (mul_nonneg zero_le_three (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (zpow_nonneg three_pos.le _) (projNorm_nonneg ..)))
    (mul_nonneg (zpow_nonneg three_pos.le _) (coordNorm_nonneg ..))

/-- `‖g‖_{L̲¹}` of a cube is the average over its subcubes. -/
theorem cellAvg_coordNorm (c : Vec d) (k : ℤ) (m : ℕ) {g : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube c k)) :
    (cellAvg (cellIndex d (k - m) k) fun v ↦ coordNorm (c + latticePt (k - m) v.1) (k - m) g) =
      coordNorm c k g := by
  have h1 := dpair_cellAvg_finset_sum (finite_cellIndex d (k - m) k) Finset.univ
    (fun a y ↦ volumeAverage (cube (c + latticePt (k - m) y.1) (k - m)) fun p ↦ |g p a|) 1
  simp only [div_one] at h1
  unfold coordNorm
  rw [h1]
  exact Finset.sum_congr rfl fun a _ ↦ (volumeAverage_eq_cellAvg (by lia) c (hg a).abs).symm

theorem abs_latticePt_le {n k : ℤ} {v : Fin d → ℤ} (hv : v ∈ cellIndex d n k) (a : Fin d) :
    |latticePt n v a| ≤ (3 : ℝ) ^ k := by
  have h : latticePt n v ∈ cube (0 : Vec d) k := by
    rw [← TwoLevel.two_window_grid_centre_mem_iff (z := 0), zero_add] at hv
    exact hv
  rw [mem_cube_iff_norm_sub_lt, sub_zero] at h
  have h1 := norm_le_pi_norm (latticePt n v) a
  rw [Real.norm_eq_abs] at h1
  linarith [zpow_pos (three_pos : (0 : ℝ) < 3) k]

theorem abs_sub_centre_le {c p : Vec d} {k : ℤ} (hp : p ∈ cube c k) (a : Fin d) :
    |p a - c a| ≤ (3 : ℝ) ^ k := by
  rw [mem_cube_iff_norm_sub_lt] at hp
  have h1 := norm_le_pi_norm (p - c) a
  rw [Real.norm_eq_abs, Pi.sub_apply] at h1
  linarith [zpow_pos (three_pos : (0 : ℝ) < 3) k]

theorem integrableOn_moment {c c' : Vec d} {k : ℤ} {h : Vec d → ℝ} (hh : IntegrableOn h (cube c k))
    (a : Fin d) : IntegrableOn (fun p ↦ (p a - c' a) * h p) (cube c k) := by
  refine Integrable.bdd_mul (c := (3 : ℝ) ^ k + |c a - c' a|) hh
    ((continuous_apply a).sub continuous_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_cube c k)] with p hp
  rw [Real.norm_eq_abs, show p a - c' a = (p a - c a) + (c a - c' a) by ring]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_sub_centre_le hp a) _)

/-- **The moment of a field.** `|⨍_Q (x_a - c_a) g_a|` is bounded by the means of `g` over the
triadic subcubes. -/
theorem abs_moment_le {g : Vec d → Vec d} (a : Fin d) (N : ℕ) : ∀ (c : Vec d) (k : ℤ),
    (∀ b, IntegrableOn (fun p ↦ g p b) (cube c k)) →
    |volumeAverage (cube c k) fun p ↦ (p a - c a) * g p a| ≤
      ∑ l ∈ Finset.range N, (3 : ℝ) ^ (k - l) * projNorm c k g (l + 1) +
        (3 : ℝ) ^ (k - N) * coordNorm c k g := by
  induction N with
  | zero =>
    intro c k hg
    refine (abs_volumeAverage_le_abs _ _).trans ?_
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero]
    calc volumeAverage (cube c k) (fun p ↦ |(p a - c a) * g p a|)
        ≤ volumeAverage (cube c k) (fun p ↦ (3 : ℝ) ^ k * |g p a|) := by
          refine volumeAverage_mono_of_le (measurableSet_cube c k) (integrableOn_moment (hg a) a).abs
            ((hg a).abs.const_mul _) fun p hp ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_sub_centre_le hp a) (abs_nonneg _)
      _ = (3 : ℝ) ^ k * volumeAverage (cube c k) (fun p ↦ |g p a|) := Homogenization.volumeAverage_smul ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun b ↦ volumeAverage (cube c k) fun p ↦ |g p b|)
          (fun b _ ↦ compare_average_nonneg fun _ ↦ abs_nonneg _) (Finset.mem_univ a))
          (zpow_nonneg three_pos.le _)
  | succ N ih =>
    intro c k hg
    have hfin := finite_cellIndex d (k - (1 : ℕ)) k
    rw [volumeAverage_eq_cellAvg (by lia : k - ((1 : ℕ) : ℤ) ≤ k) c (integrableOn_moment (hg a) a)]
    have hstep (v : cellIndex d (k - (1 : ℕ)) k) :
        |volumeAverage (cube (c + latticePt (k - (1 : ℕ)) v.1) (k - (1 : ℕ)))
            fun p ↦ (p a - c a) * g p a| ≤
          (3 : ℝ) ^ k * projNorm (c + latticePt (k - (1 : ℕ)) v.1) (k - (1 : ℕ)) g 0 +
          1 * (∑ l ∈ Finset.range N, (3 : ℝ) ^ (k - (1 : ℕ) - l) *
            projNorm (c + latticePt (k - (1 : ℕ)) v.1) (k - (1 : ℕ)) g (l + 1)) +
          (3 : ℝ) ^ (k - (1 : ℕ) - N) *
            coordNorm (c + latticePt (k - (1 : ℕ)) v.1) (k - (1 : ℕ)) g := by
      set c' := c + latticePt (k - (1 : ℕ)) v.1 with hc'
      have hsub := cell_subset (by lia : k - ((1 : ℕ) : ℤ) ≤ k) c v.2
      have hg' : ∀ b, IntegrableOn (fun p ↦ g p b) (cube c' (k - (1 : ℕ))) :=
        fun b ↦ (hg b).mono_set hsub
      have hsplit : (volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ (p a - c a) * g p a) =
          (volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ (p a - c' a) * g p a) +
            latticePt (k - (1 : ℕ)) v.1 a *
              volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ g p a := by
        rw [← Homogenization.volumeAverage_smul,
          ← Homogenization.volumeAverage_add (integrableOn_moment (hg' a) a) (Integrable.smul _ (hg' a))]
        refine congrArg _ (funext fun p ↦ ?_)
        simp only [hc', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have h0 : |latticePt (k - (1 : ℕ)) v.1 a *
          volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ g p a| ≤
          (3 : ℝ) ^ k * projNorm c' (k - (1 : ℕ)) g 0 := by
        rw [abs_mul]
        refine mul_le_mul (abs_latticePt_le v.2 a) ?_ (abs_nonneg _) (zpow_nonneg three_pos.le _)
        have h1 := compare_abs_le_vecNorm (volumeAverageVec (cube c' (k - (1 : ℕ))) g) a
        exact h1.trans_eq (projNorm_zero ..).symm
      rw [hsplit]
      have h2 := ih c' (k - (1 : ℕ)) hg'
      have h3 := abs_add_le (volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ (p a - c' a) * g p a)
        (latticePt (k - (1 : ℕ)) v.1 a * volumeAverage (cube c' (k - (1 : ℕ))) fun p ↦ g p a)
      linarith
    refine (dpair_cellAvg_abs_le hfin hstep).trans (le_of_eq ?_)
    rw [cellAvg_projNorm, cellAvg_coordNorm c k 1 hg, one_mul]
    have h1 := dpair_cellAvg_finset_sum hfin (Finset.range N) (fun l v ↦ (3 : ℝ) ^ (k - (1 : ℕ) - l) *
      projNorm (c + latticePt (k - (1 : ℕ)) v.1) (k - (1 : ℕ)) g (l + 1)) 1
    simp only [div_one] at h1
    rw [h1, Finset.sum_range_succ', add_comm ((3 : ℝ) ^ k * _)]
    congr 2
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [dpair_cellAvg_const_mul hfin, cellAvg_projNorm]
      congr 2
      push_cast
      ring
    · simp
    · congr 1
      push_cast
      ring

/-- The coordinate field of the derivatives of a function. -/
@[expose] noncomputable def coordGrad (f : Vec d → ℝ) : Vec d → Vec d :=
  fun p a ↦ fderiv ℝ f p (Pi.single a 1)

theorem integrableOn_coordGrad {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ)
    (a : Fin d) : IntegrableOn (fun p ↦ coordGrad f p a) (cube c k) :=
  integrableOn_cube ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- The mean of `f + (x_a - s) ∂_a f` over a cube is the difference of the face averages of
`(x_a - s) f`, divided by the side. -/
private theorem average_ibp {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ) (a : Fin d)
    (s : ℝ) :
    (volumeAverage (cube c k) fun p ↦ f p + (p a - s) * coordGrad f p a) =
      ((3 : ℝ) ^ k)⁻¹ * ((c a + (3 : ℝ) ^ k / 2 - s) * cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f -
        (c a - (3 : ℝ) ^ k / 2 - s) * cubeFaceAvg c k a (c a - (3 : ℝ) ^ k / 2) f) := by
  have hp : ContDiff ℝ 1 fun p : Vec d ↦ p a - s := (contDiff_apply ℝ ℝ a).sub contDiff_const
  have h := congrFun (cubeFaceGrad_eq_average_grad c k (hp.mul hf)) a
  have hd (p : Vec d) : fderiv ℝ (fun p ↦ (p a - s) * f p) p (Pi.single a 1) =
      f p + (p a - s) * coordGrad f p a := by
    have h0 : HasFDerivAt (fun p : Vec d ↦ p a) (ContinuousLinearMap.proj a : Vec d →L[ℝ] ℝ) p :=
      hasFDerivAt_apply a p
    have h2 := (h0.sub_const s).mul (hf.differentiable one_ne_zero p).hasFDerivAt
    refine (congrArg (fun A ↦ A (Pi.single a 1)) h2.fderiv).trans ?_
    simp [coordGrad, add_comm]
  have hf' (t : ℝ) : cubeFaceAvg c k a t (fun p ↦ (p a - s) * f p) =
      (t - s) * cubeFaceAvg c k a t f := by
    simp only [cubeFaceAvg, Function.update_self]
    exact Homogenization.volumeAverage_smul _ _ _
  simp only [hd] at h
  rw [← h, cubeFaceGrad, hf', hf']

/-- **Adjacent cubes.** The means of a `C¹` function over two cubes of scale `k` with a common
face differ by at most the triadic sums of its gradient over the two cubes. -/
theorem abs_average_adjacent_le {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (c : Vec d) (k : ℤ)
    (a : Fin d) (N : ℕ) :
    |volumeAverage (cube (c + (3 : ℝ) ^ k • Pi.single a 1) k) f - volumeAverage (cube c k) f| ≤
      scaleSum c k (coordGrad f) N +
        scaleSum (c + (3 : ℝ) ^ k • Pi.single a 1) k (coordGrad f) N := by
  set c' : Vec d := c + (3 : ℝ) ^ k • Pi.single a 1 with hc'
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos k
  have hca : c' a = c a + (3 : ℝ) ^ k := by simp [hc']
  have hfi (z : Vec d) : IntegrableOn f (cube z k) := integrableOn_cube hf.continuous
  have hG (z : Vec d) := integrableOn_coordGrad hf z k
  -- the moment form of the two integrations by parts
  have hmom (z : Vec d) (s : ℝ) :
      (volumeAverage (cube z k) fun p ↦ f p + (p a - s) * coordGrad f p a) =
        volumeAverage (cube z k) f + (volumeAverage (cube z k) fun p ↦
          (p a - z a) * coordGrad f p a) +
          (z a - s) * volumeAverage (cube z k) fun p ↦ coordGrad f p a := by
    rw [← Homogenization.volumeAverage_smul,
      ← Homogenization.volumeAverage_add (hfi z) (integrableOn_moment (hG z a) a),
      ← Homogenization.volumeAverage_add ((hfi z).add (integrableOn_moment (hG z a) a))
        (Integrable.smul _ (hG z a))]
    refine congrArg _ (funext fun p ↦ ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := average_ibp hf c k a (c a - (3 : ℝ) ^ k / 2)
  have h2 := average_ibp hf c' k a (c' a + (3 : ℝ) ^ k / 2)
  have hface : cubeFaceAvg c' k a (c' a - (3 : ℝ) ^ k / 2) f =
      cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f := by
    rw [hc', cubeFaceAvg_shift, ← hc', hca]
    congr 1
    ring
  rw [hmom] at h1 h2
  rw [hface] at h2
  have e1 : ((3 : ℝ) ^ k)⁻¹ * ((c a + (3 : ℝ) ^ k / 2 - (c a - (3 : ℝ) ^ k / 2)) *
      cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f - (c a - (3 : ℝ) ^ k / 2 -
        (c a - (3 : ℝ) ^ k / 2)) * cubeFaceAvg c k a (c a - (3 : ℝ) ^ k / 2) f) =
      cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f := by
    field_simp
    ring
  have e2 : ((3 : ℝ) ^ k)⁻¹ * ((c' a + (3 : ℝ) ^ k / 2 - (c' a + (3 : ℝ) ^ k / 2)) *
      cubeFaceAvg c' k a (c' a + (3 : ℝ) ^ k / 2) f - (c' a - (3 : ℝ) ^ k / 2 -
        (c' a + (3 : ℝ) ^ k / 2)) * cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f) =
      cubeFaceAvg c k a (c a + (3 : ℝ) ^ k / 2) f := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  -- the bound of one cube
  have hone (z : Vec d) : |volumeAverage (cube z k) fun p ↦ (p a - z a) * coordGrad f p a| +
      (3 : ℝ) ^ k / 2 * |volumeAverage (cube z k) fun p ↦ coordGrad f p a| ≤
        scaleSum z k (coordGrad f) N := by
    have h4 := abs_moment_le a N z k (hG z)
    have h5 : |volumeAverage (cube z k) fun p ↦ coordGrad f p a| ≤
        projNorm z k (coordGrad f) 0 := by
      rw [projNorm_zero]
      exact compare_abs_le_vecNorm (volumeAverageVec (cube z k) (coordGrad f)) a
    have h6 : ∑ l ∈ Finset.range N, (3 : ℝ) ^ (k - l) * projNorm z k (coordGrad f) (l + 1) =
        3 * ∑ l ∈ Finset.range N, (3 : ℝ) ^ (k - ((l + 1 : ℕ) : ℤ)) *
          projNorm z k (coordGrad f) (l + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show k - ((l + 1 : ℕ) : ℤ) = k - l - 1 by push_cast; ring,
        zpow_sub_one₀ (three_ne_zero' ℝ)]
      ring
    have h7 := mul_le_mul_of_nonneg_left h5 h3.le
    have h8 := mul_nonneg h3.le (projNorm_nonneg z k (coordGrad f) 0)
    rw [scaleSum, Finset.sum_range_succ', mul_add, ← h6]
    simp only [Nat.cast_zero, sub_zero]
    linarith
  have h9 := hone c
  have h10 := hone c'
  set m := volumeAverage (cube c k) fun p ↦ (p a - c a) * coordGrad f p a
  set m' := volumeAverage (cube c' k) fun p ↦ (p a - c' a) * coordGrad f p a
  set g := volumeAverage (cube c k) fun p ↦ coordGrad f p a
  set g' := volumeAverage (cube c' k) fun p ↦ coordGrad f p a
  have e3 : volumeAverage (cube c' k) f - volumeAverage (cube c k) f =
      m - m' + (3 : ℝ) ^ k / 2 * g + (3 : ℝ) ^ k / 2 * g' := by linear_combination h2 - h1
  rw [e3]
  have t1 := abs_add_le (m - m' + (3 : ℝ) ^ k / 2 * g) ((3 : ℝ) ^ k / 2 * g')
  have t2 := abs_add_le (m - m') ((3 : ℝ) ^ k / 2 * g)
  have t3 := abs_sub m m'
  rw [abs_mul ((3 : ℝ) ^ k / 2) g, abs_of_pos (half_pos h3)] at t2
  rw [abs_mul ((3 : ℝ) ^ k / 2) g', abs_of_pos (half_pos h3)] at t1
  linarith

end ScalarMultifractal.Levels.LOne
