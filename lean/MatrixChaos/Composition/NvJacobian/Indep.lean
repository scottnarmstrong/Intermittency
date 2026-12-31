module

public import MatrixChaos.Composition.NvJacobian.Gaussian
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Independent increments of the transposed Jacobians

The covariance `(u ∧ u') c` of `IsCompNoise.integral_nvJac_mul` makes increments over disjoint
intervals uncorrelated; they are jointly Gaussian, hence independent.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The transposed Jacobians have independent increments. -/
theorem IsCompNoise.hasIndepIncrements_nvJac (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (x : EuclideanSpace ℝ (Fin d)) : HasIndepIncrements (fun u ω => nvJac W x u ω) P := by
  classical
  intro n u hu
  obtain ⟨hZ, hZm⟩ := hW.gaussian_nvJac_entries x
  have := hW.gaussian.isProbabilityMeasure
  let S := Fin d × Fin d
  let V (a : Fin n) (p : S) (ω : Ω) :=
    nvJac W x (u a.succ) ω p.1 p.2 - nvJac W x (u a.castSucc) ω p.1 p.2
  have hV : IsGaussianProcess (fun p : (a : Fin n) × S => V p.1 p.2) P := by
    refine hZ.of_isGaussianProcess fun p => ?_
    exact ⟨{(u p.1.succ, p.2), (u p.1.castSucc, p.2)},
      (ContinuousLinearMap.proj ⟨(u p.1.succ, p.2), by simp⟩ -
        ContinuousLinearMap.proj ⟨(u p.1.castSucc, p.2), by simp⟩), fun ω => rfl⟩
  have hmem (a : Fin n) (p : S) : MemLp (V a p) 2 P :=
    (hW.memLp_nvJac x _ _ _).sub (hW.memLp_nvJac x _ _ _)
  have hmean (a : Fin n) (p : S) : ∫ ω, V a p ω ∂P = 0 := by
    rw [integral_sub ((hW.memLp_nvJac x _ _ _).integrable one_le_two)
      ((hW.memLp_nvJac x _ _ _).integrable one_le_two)]
    simp only [hZm (_, p), sub_zero]
  have hc (a b : Fin n) (hab : a < b) (p q : S) : cov[V a p, V b q; P] = 0 := by
    have h : u a.succ ≤ u b.castSucc := hu (by exact_mod_cast (show a.val + 1 ≤ b.val from hab))
    have ha : u a.castSucc ≤ u a.succ := hu (Fin.castSucc_le_succ a)
    have hb : u b.castSucc ≤ u b.succ := hu (Fin.castSucc_le_succ b)
    rw [covariance_eq_sub (hmem a p) (hmem b q), hmean, zero_mul, sub_zero]
    obtain ⟨A, hA⟩ : ∃ A : ℝ≥0 → ℝ≥0 → Ω → ℝ, ∀ s t ω,
        A s t ω = nvJac W x s ω p.1 p.2 * nvJac W x t ω q.1 q.2 := ⟨_, fun _ _ _ => rfl⟩
    have hi (s t : ℝ≥0) : Integrable (A s t) P := by
      rw [show A s t = fun ω => nvJac W x s ω p.1 p.2 * nvJac W x t ω q.1 q.2 from funext (hA s t)]
      exact (hW.memLp_nvJac x _ _ _).integrable_mul (hW.memLp_nvJac x _ _ _)
    have hi2 (s t s' t' : ℝ≥0) : Integrable (fun ω => A s t ω - A s' t' ω) P :=
      (hi s t).sub (hi s' t')
    have e (s t : ℝ≥0) : ∫ ω, A s t ω ∂P = ((min s t : ℝ≥0) : ℝ) * nvCov Q p.1 p.2 q.1 q.2 := by
      rw [show A s t = fun ω => nvJac W x s ω p.1 p.2 * nvJac W x t ω q.1 q.2 from funext (hA s t)]
      exact hW.integral_nvJac_mul hQ x s t p.1 p.2 q.1 q.2
    have hexp : ∀ ω, V a p ω * V b q ω =
        A (u a.succ) (u b.succ) ω - A (u a.castSucc) (u b.succ) ω -
          (A (u a.succ) (u b.castSucc) ω - A (u a.castSucc) (u b.castSucc) ω) := fun ω => by
      simp only [hA, V]
      ring
    rw [show (V a p * V b q) = _ from funext hexp, integral_sub (hi2 _ _ _ _) (hi2 _ _ _ _), integral_sub (hi _ _) (hi _ _),
      integral_sub (hi _ _) (hi _ _), e, e, e, e, min_eq_left (h.trans hb), min_eq_left h,
      min_eq_left (ha.trans (h.trans hb)), min_eq_left (ha.trans h)]
    ring
  have hind := hV.iIndepFun_of_covariance_eq_zero (fun a p => (hmem a p).aemeasurable)
    (fun a b hab p q => (lt_or_gt_of_ne hab).elim (fun h => hc a b h p q)
      (fun h => (covariance_comm _ _).trans (hc b a h q p)))
  exact hind.comp (fun _ f => Matrix.of fun i j => f (i, j))
    (fun _ => Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i, j))

end MatrixChaos
