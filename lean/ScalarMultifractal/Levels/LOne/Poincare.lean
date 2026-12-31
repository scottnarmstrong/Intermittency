module

public import ScalarMultifractal.Levels.LOne.Projections
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.CompareNorms
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Solution
import ScalarMultifractal.Levels.LOne.Smooth

/-!
# The Poincaré inequality in `L¹` (Lemma 7.4(b))

Source: `sections/07-levels.tex:70, 81`. For `f ∈ H¹(R)`, `R` a cube of scale `i`,
`M₁(R; f) ≤ C ∑_j (j + 1) 3^{-j} ‖P_j ∇f‖_{L̲¹(R)}`. Smooth functions are dense in `H¹(R)` and both
sides are continuous in the norm of `W^{1,1}(R)`.
-/

public section

open MeasureTheory Homogenization Homogenization.H1Function Homogenization.Book.Ch02
open AnomalousScaling
open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Levels.LOne

variable {d : ℕ}

/-- Convergence in `L²` of a cube gives convergence of the means of the absolute values. -/
private theorem tendsto_average_abs {c : Vec d} {k : ℤ} {h : ℕ → Vec d → ℝ}
    (hm : ∀ n, MemLp (h n) 2 (volume.restrict (cube c k)))
    (hh : Tendsto (fun n ↦ eLpNorm (h n) 2 (volume.restrict (cube c k))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ volumeAverage (cube c k) fun p ↦ |h n p|) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (cube c k)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top c k).ne
  have hms (n : ℕ) : AEStronglyMeasurable (h n) (volume.restrict (cube c k)) :=
    MemLp.aestronglyMeasurable (hm n)
  set K : ℝ≥0∞ :=
    volume.restrict (cube c k) Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hK : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have h1 : Tendsto (fun n ↦ eLpNorm (h n) 1 (volume.restrict (cube c k))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ eLpNorm (h n) 2 (volume.restrict (cube c k)) * K) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hh (Or.inr hK)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ bot_le) fun n ↦
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hms n)
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have h3 := h2.const_mul (volume (cube c k)).toReal⁻¹
  rw [ENNReal.toReal_zero, mul_zero] at h3
  refine h3.congr fun n ↦ ?_
  rw [volumeAverage, Function.comp_apply, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm (hms n)]
  · rfl
  · exact hms n

/-- The deviations of two functions. -/
private theorem oscillationOne_le_add {c : Vec d} {k : ℤ} {f g : Vec d → ℝ}
    (hf : IntegrableOn f (cube c k)) (hg : IntegrableOn g (cube c k)) :
    oscillationOne (cube c k) k f ≤ oscillationOne (cube c k) k g +
      2 * ((3 : ℝ) ^ (-k) * volumeAverage (cube c k) fun p ↦ |g p - f p|) := by
  have hc (t : ℝ) : IntegrableOn (fun _ : Vec d ↦ t) (cube c k) :=
    integrableOn_const (volume_cube_lt_top c k).ne
  have hd : IntegrableOn (fun p ↦ |g p - f p|) (cube c k) := (hg.sub hf).abs
  set D := volumeAverage (cube c k) fun p ↦ |g p - f p| with hD
  have hm : |volumeAverage (cube c k) g - volumeAverage (cube c k) f| ≤ D := by
    have h1 := Homogenization.volumeAverage_add (hg.sub hf) hf
    simp only [sub_add_cancel] at h1
    rw [h1, add_sub_cancel_right]
    exact abs_volumeAverage_le_abs _ _
  have h1 : (volumeAverage (cube c k) fun p ↦ |f p - volumeAverage (cube c k) f|) ≤
      (volumeAverage (cube c k) fun p ↦ |g p - volumeAverage (cube c k) g|) + D + D := by
    have h2 := volumeAverage_mono_of_le (measurableSet_cube c k) (integrableOn_abs_sub hf _)
      (((integrableOn_abs_sub hg (volumeAverage (cube c k) g)).add hd).add (hc D)) fun p _ ↦ (by
        simp only [Pi.add_apply]
        have h3 := abs_add_le (g p - volumeAverage (cube c k) g - (g p - f p))
          (volumeAverage (cube c k) g - volumeAverage (cube c k) f)
        have h4 := abs_sub (g p - volumeAverage (cube c k) g) (g p - f p)
        rw [show g p - volumeAverage (cube c k) g - (g p - f p) +
          (volumeAverage (cube c k) g - volumeAverage (cube c k) f) =
            f p - volumeAverage (cube c k) f by ring] at h3
        linarith :
        |f p - volumeAverage (cube c k) f| ≤ (((fun q ↦ |g q - volumeAverage (cube c k) g|) +
          (fun q ↦ |g q - f q|) + (fun _ ↦ D) : Vec d → ℝ) p))
    refine h2.trans_eq ?_
    refine (Homogenization.volumeAverage_add ((integrableOn_abs_sub hg _).add hd) (hc D)).trans ?_
    rw [compare_average_const (volume_real_cube_ne_zero _ _)]
    exact congrArg (· + D) (Homogenization.volumeAverage_add (integrableOn_abs_sub hg _) hd)
  have h3 := mul_le_mul_of_nonneg_left h1 (zpow_nonneg three_pos.le (-k) : (0 : ℝ) ≤ 3 ^ (-k))
  unfold oscillationOne
  linarith

/-- Smooth functions are dense in `H¹` of a cube, in the norm of `W^{1,1}`. -/
private theorem exists_smooth_approx [NeZero d] (x : Vec d) (i : ℤ) (f : H1Function (cube x i)) :
    ∃ ψ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ 1 (ψ n)) ∧ (∀ n, IntegrableOn (ψ n) (cube x i)) ∧
      (∀ n a, IntegrableOn (fun p ↦ coordGrad (ψ n) p a) (cube x i)) ∧
      Tendsto (fun n ↦ volumeAverage (cube x i) fun p ↦ |ψ n p - f.toFun p|) atTop (𝓝 0) ∧
      ∀ a, Tendsto (fun n ↦ volumeAverage (cube x i) fun p ↦ |coordGrad (ψ n) p a - f.grad p a|)
        atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hU : IsOpenBoundedConvexDomain (cube x i) := by
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) x i
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos i
  have hr : (0 : ℝ) < (3 : ℝ) ^ i / 4 := by positivity
  have hball : Metric.closedBall x ((3 : ℝ) ^ i / 4) ⊆ cube x i := fun p hp ↦ by
    rw [mem_closedBall_iff_norm] at hp
    rw [mem_cube_iff_norm_sub_lt]
    linarith
  have e (n : ℕ) := convexApproxSmoothH1_toFun hU f x hr n
  have hg (n : ℕ) : (convexApproxSmoothH1 hU f x hr n).grad =
      coordGrad (convexApproxSmoothH1 hU f x hr n).toFun := by
    refine (convexApproxSmoothH1_grad hU f x hr n).trans ?_
    rw [← e n]
    rfl
  refine ⟨fun n ↦ (convexApproxSmoothH1 hU f x hr n).toFun, fun n ↦ ?_, fun n ↦
    (convexApproxSmoothH1 hU f x hr n).memL2.integrable one_le_two, fun n a ↦ ?_,
    tendsto_average_abs (fun n ↦ (convexApproxSmoothH1 hU f x hr n).memL2.sub f.memL2)
      (tendsto_eLpNorm_convexApproxSmoothH1 hU f hr hball), fun a ↦ ?_⟩
  · change ContDiff ℝ 1 (convexApproxSmoothH1 hU f x hr n).toFun
    rw [show (convexApproxSmoothH1 hU f x hr n).toFun = _ from e n]
    exact (contDiff_convexApproxSmoothRepresentative hU.isOpen.measurableSet
      isConvexApproxKernel_unitConvexApproxKernel (by norm_num : (1 : ℝ≥0∞) ≤ 2) f.memL2 hr
      (unitConvexApproxScale_pos_meanZero n)).of_le (by simp)
  · rw [← hg n]
    exact ((convexApproxSmoothH1 hU f x hr n).gradMemL2 a).integrable one_le_two
  · simp only [← hg]
    exact tendsto_average_abs
      (fun n ↦ ((convexApproxSmoothH1 hU f x hr n).gradMemL2 a).sub (f.gradMemL2 a))
      (tendsto_eLpNorm_grad_convexApproxSmoothH1 hU f hr hball a)

private theorem summable_weight :
    Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) := by
  have h13 : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  refine ((hasSum_coe_mul_geometric_of_norm_lt_one h13).summable.add
    (summable_geometric_of_norm_lt_one h13)).congr fun j ↦ ?_
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  ring

/-- The weighted sum of the averages of two fields. -/
private theorem tsum_projNorm_le_add {x : Vec d} {i : ℤ} {g h : Vec d → Vec d}
    (hg : ∀ a, IntegrableOn (fun p ↦ g p a) (cube x i))
    (hh : ∀ a, IntegrableOn (fun p ↦ h p a) (cube x i)) :
    ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm x i g j ≤
      ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm x i h j +
        (∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))) *
          ∑ a, volumeAverage (cube x i) fun p ↦ |g p a - h p a| := by
  set D := ∑ a, volumeAverage (cube x i) fun p ↦ |g p a - h p a|
  rw [← tsum_mul_right, ← (summable_projNorm hh).tsum_add (summable_weight.mul_right D)]
  refine (summable_projNorm hg).tsum_le_tsum (fun j ↦ ?_)
    ((summable_projNorm hh).add (summable_weight.mul_right D))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (projNorm_le_add hg hh j) (by positivity)

/-- **Lemma 7.4(b)**: the Poincaré inequality in `L¹` in terms of the triadic averages of the
gradient. The series converges. -/
theorem oscillationOne_le_tsum_projNorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (f : H1Function (cube x i)),
      (Summable fun j : ℕ ↦ ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm x i f.grad j) ∧
      oscillationOne (cube x i) i f.toFun ≤
        C * ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm x i f.grad j := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨6 * d * 3 ^ d, by positivity, fun x i f ↦ ?_⟩
  have : IsFiniteMeasure (volume.restrict (cube x i)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x i).ne
  have hG (a : Fin d) : IntegrableOn (fun p ↦ f.grad p a) (cube x i) :=
    (f.gradMemL2 a).integrable one_le_two
  have hf : IntegrableOn f.toFun (cube x i) := f.memL2.integrable one_le_two
  refine ⟨summable_projNorm hG, ?_⟩
  obtain ⟨ψ, hs, hψf, hψG, t0, t⟩ := exists_smooth_approx x i f
  have t1 : Tendsto (fun n ↦ ∑ a, volumeAverage (cube x i) fun p ↦
      |coordGrad (ψ n) p a - f.grad p a|) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun a _ ↦ t a
  set S := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ)) * projNorm x i f.grad j
  set w := ∑' j : ℕ, ((j : ℝ) + 1) * (3 : ℝ) ^ (-(j : ℤ))
  have key (n : ℕ) : oscillationOne (cube x i) i f.toFun ≤
      6 * d * 3 ^ d * (S + w * ∑ a, volumeAverage (cube x i) fun p ↦
        |coordGrad (ψ n) p a - f.grad p a|) +
      2 * ((3 : ℝ) ^ (-i) * volumeAverage (cube x i) fun p ↦ |ψ n p - f.toFun p|) := by
    have k1 := oscillationOne_le_add hf (hψf n)
    have k2 := oscillationOne_le_of_contDiff (hs n) x i
    have k3 := mul_le_mul_of_nonneg_left (tsum_projNorm_le_add (hψG n) hG)
      (by positivity : (0 : ℝ) ≤ 6 * d * 3 ^ d)
    exact k1.trans (add_le_add (k2.trans k3) le_rfl)
  have t2 := (((t1.const_mul w).const_add S).const_mul (6 * d * 3 ^ d : ℝ)).add
    ((t0.const_mul ((3 : ℝ) ^ (-i))).const_mul 2)
  refine (ge_of_tendsto' t2 key).trans_eq ?_
  ring

end ScalarMultifractal.Levels.LOne
