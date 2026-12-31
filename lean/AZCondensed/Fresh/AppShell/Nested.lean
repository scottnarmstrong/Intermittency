module

public import AZCondensed.Fresh.AppShell.Distribution
public import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicWeak
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMollifyWeyl
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-! Harmonicity of the difference of the one-shell responses on nested cubes. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed

variable {d : ℕ}

private theorem shell_euclideanNorm_eq (x : Vec d) :
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm x = Book.Ch02.vecNorm x := by
  apply (sq_eq_sq₀ (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.euclideanNorm_nonneg x)
    (Book.Ch02.vecNorm_nonneg x)).1
  rw [sq_euclideanNorm, Book.Ch02.vecNorm_sq_eq_vecNormSq]

/-- A ball of radius strictly less than the Euclidean boundary distance is contained
in the open cube. -/
theorem shellInterior_closedBall_subset (z : Vec d) (m : ℤ) (x : cube z m)
    (hx : ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < (3 : ℝ) ^ m / 4) :
    euclideanClosedBall x.1 r ⊆ cube z m := by
  let Q := cube z m
  let B := euclideanClosedBall x.1 r
  have hQ : IsOpen Q := (Model.cube_isDomain z m).1
  have hcov : B ⊆ Q ∪ (closure Q)ᶜ := by
    intro a ha
    by_contra hn
    have hfr : a ∈ frontier Q := by
      rw [frontier, hQ.interior_eq]
      exact ⟨of_not_not (fun h ↦ hn (Or.inr h)), fun h ↦ hn (Or.inl h)⟩
    have hb := (mem_euclideanClosedBall_iff_euclideanNorm_le hr).1 ha
    rw [shell_euclideanNorm_eq, show Book.Ch02.vecNorm (a - x.1) = Book.Ch02.vecNorm (x.1 - a) by
      change ‖WithLp.toLp 2 (a - x.1)‖ = ‖WithLp.toLp 2 (x.1 - a)‖
      exact norm_sub_rev (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 x.1)] at hb
    exact (not_le_of_gt hr') ((hx a hfr).trans hb)
  have hd : Disjoint Q (closure Q)ᶜ := Set.disjoint_left.2 fun _ ha hb ↦ hb (subset_closure ha)
  rcases (convex_euclideanClosedBall x.1 r).isPreconnected.subset_or_subset hQ
      isClosed_closure.isOpen_compl hd hcov with h | h
  · exact h
  · exfalso
    have hc : x.1 ∈ B := by
      change euclideanSqDist x.1 x.1 ≤ r ^ 2
      rw [euclideanSqDist_self]
      positivity
    exact (h hc) (subset_closure x.property)

/-- Lemma 4.2 (nested harmonic). The difference of the nested shell gradients is distributionally
harmonic on the smaller cube and has smooth harmonic representatives locally there. The specified
interior ball lies in the cube. -/
theorem one_shell_tensor_nested_harmonic [NeZero d] (z : Vec d) (m M : ℤ)
    (hQ : cube z m ⊆ cube (0 : Vec d) M) (j : ShellField d)
    (x : cube z m) (hx : ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) :
    euclideanBall x.1 ((3 : ℝ) ^ m / 8) ⊆ cube z m ∧
    ∀ (e : Vec d) (i : Fin d),
      let p := fun y ↦ (matVecMul (oneShellTensor 0 M j y) e i - matVecMul (oneShellTensor z m j y) e i)
      IsWeaklyHarmonicOn (cube z m) p ∧
        ∀ y ∈ cube z m, ∃ r > 0, euclideanBall y r ⊆ cube z m ∧
          ∃ G : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
            (G =ᵐ[volume.restrict (euclideanBall y r)] p) ∧
            ∀ t ∈ euclideanBall y r, euclideanCoordLaplacian G t = 0 := by
  refine ⟨(euclideanBall_subset_euclideanClosedBall_abs _ _).trans ?_, ?_⟩
  · rw [abs_of_pos (by positivity : 0 < (3 : ℝ) ^ m / 8)]
    exact shellInterior_closedBall_subset z m x hx (by positivity) (by linarith [zpow_pos (by norm_num : (0 : ℝ) < 3) m])
  intro e i p
  let Q := cube z m
  let Q' := cube (0 : Vec d) M
  have ho : IsOpen Q := (Model.cube_isDomain z m).1
  have hvol : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (Model.cube_isDomain z m).2.1.measure_lt_top.ne
  have hmem (w : Vec d) (l : ℤ) : MemLp (fun y ↦ matVecMul (oneShellTensor w l j y) e i) 2
      (volume.restrict (cube w l)) := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp_memLp'
      (Lp.memLp (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (oneShellSolution w l j e))))
    exact h.ae_eq ((oneShellTensor_mulVec_ae w l j e).mono fun y hy ↦ congrFun hy.symm i)
  have hp : MemLp p 2 (volume.restrict Q) :=
    ((hmem 0 M).mono_measure (Measure.restrict_mono hQ le_rfl)).sub (hmem z m)
  have hw : IsWeaklyHarmonicOn Q p := by
    intro φ hφ hc hs
    have hL : MemLp (euclideanCoordLaplacian φ) 2 (volume.restrict Q) :=
      ((contDiff_euclideanCoordLaplacian hφ).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_euclideanCoordLaplacian hc)).restrict Q
    have hi₁ := ((hmem 0 M).mono_measure (Measure.restrict_mono hQ le_rfl)).integrable_mul hL
    have hi₂ := (hmem z m).integrable_mul hL
    have h₁ := one_shell_tensor_distributional_laplacian 0 M j e i φ hφ hc (hs.trans hQ)
    have h₂ := one_shell_tensor_distributional_laplacian z m j e i φ hφ hc hs
    rw [setIntegral_mul_euclideanCoordLaplacian_eq_integral _ (hs.trans hQ),
      ← setIntegral_mul_euclideanCoordLaplacian_eq_integral _ hs] at h₁
    have he : (∫ y in Q', (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun t ↦ matVecMul (j t) e k) y) * φ y) =
        ∫ y in Q, (∑ k : Fin d, euclideanCoordSecondDeriv k i
        (fun t ↦ matVecMul (j t) e k) y) * φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q') (fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hQ (hs h))), mul_zero]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Q) (fun y hy ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h)), mul_zero])]
    change (∫ y in Q, (matVecMul (oneShellTensor 0 M j y) e i -
      matVecMul (oneShellTensor z m j y) e i) * euclideanCoordLaplacian φ y) = 0
    simp_rw [sub_mul]
    exact (integral_sub hi₁ hi₂).trans
      (sub_eq_zero.2 (h₁.trans ((congrArg Neg.neg he).trans h₂.symm)))
  refine ⟨hw, fun y hy ↦ ?_⟩
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.isOpen_iff.1 ho y hy
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hball : euclideanBall y r ⊆ Q :=
    (euclideanBall_subset_metricBall hr).trans ((Metric.ball_subset_ball (half_le_self hρ.le)).trans hρQ)
  let f := Q.indicator p
  have hf : LocallyIntegrable f volume :=
    (integrable_indicator_iff ho.measurableSet |>.2 (hp.integrable one_le_two)).locallyIntegrable
  have hfw : IsWeaklyHarmonicOn Q f := by
    intro φ hφ hc hs
    exact (setIntegral_congr_fun ho.measurableSet (fun t ht ↦
      congrArg (· * euclideanCoordLaplacian φ t) (Set.indicator_of_mem ht p))).trans
      (hw φ hφ hc hs)
  have hs : ∀ t ∈ euclideanBall y r, euclideanClosedBall t r ⊆ Q := by
    intro t ht a ha
    apply hρQ
    have ht' := Metric.mem_ball.1 (euclideanBall_subset_metricBall hr ht)
    have ha' := Metric.mem_closedBall.1 (euclideanClosedBall_subset_metricClosedBall hr.le ha)
    exact Metric.mem_ball.2 ((dist_triangle a t y).trans_lt (by dsimp [r] at *; linarith))
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, d = l + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨G, hG, hGe, hGlap⟩ := exists_contDiff_ae_eq_of_isWeaklyHarmonicOn
    (isOpen_euclideanBall y r) hr hs hf hfw
  refine ⟨r, hr, hball, G, hG, ?_, hGlap⟩
  filter_upwards [ae_restrict_of_ae hGe, ae_restrict_mem (isOpen_euclideanBall y r).measurableSet] with t ht htB
  exact (ht htB).trans (Set.indicator_of_mem (hball htB) p)

end AZCondensed
