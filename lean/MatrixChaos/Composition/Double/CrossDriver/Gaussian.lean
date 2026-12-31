module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Gaussian increments with covariance depending on the earlier time -/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos

variable {Ω T I : Type*} [MeasurableSpace Ω] [LinearOrder T] {P : Measure Ω}
variable {X : T × I → Ω → ℝ}

/-- Collect a finite family of scalar evaluations of the same Gaussian process. -/
theorem crossGaussian_collect {S F : Type*} [Fintype F] {v : S → F → T × I}
    (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fun s ω p => X (v s p) ω) P := by
  classical
  refine hX.of_isGaussianProcess fun s => ?_
  let J := Finset.univ.image (v s)
  let L : (J → ℝ) →L[ℝ] (F → ℝ) :=
    { toFun := fun f p => f ⟨v s p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨J, L, fun _ => rfl⟩

/-- Scalar two-time differences taken from a common Gaussian process are jointly Gaussian. -/
private theorem crossGaussian_diff {S : Type*} {a b : S → T × I}
    (hX : IsGaussianProcess X P) :
    IsGaussianProcess (fun s ω => X (b s) ω - X (a s) ω) P := by
  classical
  refine hX.of_isGaussianProcess fun s => ?_
  let J : Finset (T × I) := {b s, a s}
  let L : (J → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj ⟨b s, by simp [J]⟩ -
      ContinuousLinearMap.proj ⟨a s, by simp [J]⟩
  exact ⟨J, L, fun _ => rfl⟩

/-- A centred scalar-coordinate Gaussian process whose level covariance depends on the minimum
of the two times has independent vectors of increments on nonoverlapping intervals. -/
theorem crossGaussian_indep {N : ℕ} (hX : IsGaussianProcess X P)
    (hcen : ∀ t p, ∫ ω, X (t, p) ω ∂P = 0)
    {C : I → I → T → ℝ}
    (hcov : ∀ t u p q, ∫ ω, X (t,p) ω * X (u,q) ω ∂P = C p q (min t u))
    {a b : Fin N → T} (hab : ∀ j, a j ≤ b j) (hsep : ∀ j k, j < k → b j ≤ a k) :
    iIndepFun (fun (j : Fin N) ω p => X (b j,p) ω - X (a j,p) ω) P := by
  have := hX.isProbabilityMeasure
  have hL (t : T) (p : I) := (hX.hasGaussianLaw_eval (t, p)).memLp_two
  have hC (t u : T) (p q : I) : cov[X (t,p), X (u,q); P] = C p q (min t u) := by
    rw [covariance_eq_sub (hL t p) (hL u q), hcen, zero_mul, sub_zero]
    exact hcov t u p q
  have hzero (j k : Fin N) (hjk : j < k) (p q : I) :
      cov[fun ω => X (b j,p) ω - X (a j,p) ω, fun ω => X (b k,q) ω - X (a k,q) ω; P] = 0 := by
    rw [covariance_fun_sub_fun_sub (hL (b j) p) (hL (a j) p) (hL (b k) q) (hL (a k) q)]
    simp only [hC, min_eq_left (hsep j k hjk), min_eq_left ((hsep j k hjk).trans (hab k)),
      min_eq_left ((hab j).trans (hsep j k hjk)),
      min_eq_left ((hab j).trans ((hsep j k hjk).trans (hab k)))]
    ring
  exact IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (crossGaussian_diff (a := fun (z : ((_ : Fin N) × I)) => (a z.1,z.2))
      (b := fun z => (b z.1,z.2)) hX)
    (fun j p => ((hL (b j) p).sub (hL (a j) p)).aemeasurable)
    (fun j k hjk p q => (lt_or_gt_of_ne hjk).elim (fun h => hzero j k h p q)
      (fun h => (covariance_comm _ _).trans (hzero k j h q p)))

end MatrixChaos
