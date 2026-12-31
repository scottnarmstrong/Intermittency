module

public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MatrixChaos.Composition.Instance.GaussianSpatial
import MatrixChaos.Composition.Instance.Independence
import MatrixChaos.Composition.Instance.Kernel
import MatrixChaos.Composition.Instance.KernelIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! Covariances of the spatial jets of the composition noise (`01-statements.tex:217–220` and 07:1).
One factor of the spatial rescaling appears for each derivative, with a sign for each derivative in
the second argument. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compGaussian_coordinate {I : Type*} {V : I → Space d → Ω → Space d}
    (hg : IsGaussianProcess (fun p : I × Space d => V p.1 p.2) P) :
    IsGaussianProcess (fun p : (I × Fin d) × Space d => fun ω => V p.1.1 p.2 ω p.1.2) P :=
  (hg.comp_right (fun p : (I × Fin d) × Space d => (p.1.1, p.2))).comp_left
    (fun p : (I × Fin d) × Space d => PiLp.proj 2 (fun _ : Fin d => ℝ) p.1.2)

private theorem compGaussian_coordinate_mean {V : Ω → Space d}
    (hg : HasGaussianLaw V P) (hm : ∫ ω, V ω ∂P = 0) (i : Fin d) :
    ∫ ω, V ω i ∂P = 0 := by
  let L : Space d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  change ∫ ω, L (V ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hg.integrable, hm, map_zero]

private theorem compGaussian_iterated_cov {I : Type*} {X : I → Space d → Ω → ℝ}
    [IsProbabilityMeasure P]
    (hg : IsGaussianProcess (fun p : I × Space d => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω))
    {g : Space d → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) g) (i k : I) (a b : ℝ)
    (hcov : ∀ x y, ∫ ω, X i x ω * X k y ω ∂P =
      ∫ r in a..b, Real.exp (-2 * r) * g (Real.exp r • (x - y)))
    (n m : ℕ) (x y : Space d) (v : Fin n → Space d) (w : Fin m → Space d) :
    ∫ ω, iteratedFDeriv ℝ n (fun z => X i z ω) x v *
      iteratedFDeriv ℝ m (fun z => X k z ω) y w ∂P =
    ∫ r in a..b, Real.exp (-2 * r) * Real.exp r ^ n * (-Real.exp r) ^ m *
      iteratedFDeriv ℝ m (fun z => iteratedFDeriv ℝ n g z v) (Real.exp r • (x - y)) w := by
  let L (ω : Ω) := iteratedFDeriv ℝ n (fun z => X i z ω) x v
  have hL : MemLp L 2 P :=
    ((compGaussian_iteratedFDeriv hg hm hs n).1.hasGaussianLaw_eval ((i, v), x)).memLp_two
  let G (z : Space d) := iteratedFDeriv ℝ n g z v
  let evalₗ : ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun L => L v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eval := evalₗ.mkContinuous (∏ j, ‖v j‖) fun L => by
    change ‖L v‖ ≤ _
    exact (L.le_opNorm v).trans_eq (mul_comm _ _)
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G := eval.contDiff.comp (hG.iteratedFDeriv_right (by simp))
  have he : Continuous (fun r : ℝ => Real.exp (-2 * r)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hleft (y' : Space d) : ∫ ω, X k y' ω * L ω ∂P =
      ∫ r in a..b, Real.exp (-2 * r) * Real.exp r ^ n * G (Real.exp r • (x - y')) := by
    calc
      _ = ∫ ω, L ω * X k y' ω ∂P := by simp only [mul_comm]
      _ = iteratedFDeriv ℝ n (fun x' => ∫ ω, X i x' ω * X k y' ω ∂P) x v :=
        (compGaussian_iteratedFDeriv_integral_mul hg hm hs i
          (hg.hasGaussianLaw_eval (k, y')).memLp_two n x v).symm
      _ = _ := by
        simp_rw [hcov, sub_eq_add_neg]
        exact compKernel_iteratedFDeriv_interval he Real.continuous_exp hG n x (-y') v
  calc
    _ = ∫ ω, iteratedFDeriv ℝ m (fun z => X k z ω) y w * L ω ∂P := by simp only [L, mul_comm]
    _ = iteratedFDeriv ℝ m (fun z => ∫ ω, X k z ω * L ω ∂P) y w :=
      (compGaussian_iteratedFDeriv_integral_mul hg hm hs k hL m y w).symm
    _ = _ := by
      have hscl (r : ℝ) (z : Space d) : Real.exp r • (x - z) = (-Real.exp r) • (z + -x) := by
        rw [neg_smul, ← smul_neg]
        congr 1
        abel
      simp_rw [hleft, hscl]
      exact compKernel_iteratedFDeriv_interval (he.mul (Real.continuous_exp.pow n))
        Real.continuous_exp.neg hGc m y (-x) w

/-- All mixed spatial covariances of the noise follow by differentiating its covariance integral. -/
theorem IsCompNoise.integral_iteratedFDeriv_mul (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) (u u' : ℝ≥0) (n m : ℕ) (i k : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, iteratedFDeriv ℝ n (fun z => W u ω z i) x v *
      iteratedFDeriv ℝ m (fun z => W u' ω z k) y w ∂P =
    ∫ r in (0 : ℝ)..(min u u' : ℝ≥0), Real.exp (-2 * r) * Real.exp r ^ n * (-Real.exp r) ^ m *
      iteratedFDeriv ℝ m (fun z => iteratedFDeriv ℝ n (fun z' => Q z' i k) z v)
        (Real.exp r • (x - y)) w := by
  let := hW.gaussian.isProbabilityMeasure
  exact compGaussian_iterated_cov (compGaussian_coordinate (V := fun t z ω => W t ω z) hW.gaussian)
    (fun p x => compGaussian_coordinate_mean (hW.gaussian.hasGaussianLaw_eval (p.1, x))
      (hW.centred p.1 x) p.2)
    (fun p ω => (contDiff_piLp 2).mp (hW.smooth p.1 ω) p.2)
    (contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k)
    (u, i) (u', k) 0 (min u u' : ℝ≥0) (fun x y => hW.cov u u' x y i k) n m x y v w

/-- Every temporal increment is centered. -/
theorem IsCompNoise.integral_increment (hW : IsCompNoise P W Q) (u u' : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (W u' ω x - W u ω x) ∂P = 0 := by
  rw [integral_sub (hW.gaussian.hasGaussianLaw_eval (u', x)).integrable
      (hW.gaussian.hasGaussianLaw_eval (u, x)).integrable, hW.centred, hW.centred, sub_self]

private theorem compNoise_increment_cov (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (x y : Space d) (i k : Fin d) :
    ∫ ω, (W u' ω x i - W u ω x i) * (W u' ω y k - W u ω y k) ∂P =
      ∫ r in (u : ℝ)..(u' : ℝ), Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k := by
  let F (a b : ℝ≥0) (ω : Ω) := W a ω x i * W b ω y k
  have hi (a b : ℝ≥0) : Integrable (F a b) P :=
    ((compGaussian_coordinate (V := fun t z ω => W t ω z) hW.gaussian).hasGaussianLaw_eval ((a, i), x)).memLp_two.integrable_mul
      ((compGaussian_coordinate (V := fun t z ω => W t ω z) hW.gaussian).hasGaussianLaw_eval ((b, k), y)).memLp_two
  calc
    _ = ∫ ω, (F u' u' - F u' u - (F u u' - F u u)) ω ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω => by simp only [Pi.sub_apply, F]; ring
    _ = _ := integral_sub ((hi u' u').sub (hi u' u)) ((hi u u').sub (hi u u))
    _ = _ := by
      rw [show (∫ ω, (F u' u' - F u' u) ω ∂P) = _ from integral_sub (hi u' u') (hi u' u),
        show (∫ ω, (F u u' - F u u) ω ∂P) = _ from integral_sub (hi u u') (hi u u)]
      simp only [F, hW.cov, min_self, min_eq_left hu, min_eq_right hu, sub_self, sub_zero]
      have h : Continuous (fun r : ℝ => Real.exp (-2 * r) * Q (Real.exp r • (x - y)) i k) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k).continuous.comp
            (Real.continuous_exp.smul continuous_const))
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (h.intervalIntegrable (μ := volume) (0 : ℝ) (u : ℝ)) (h.intervalIntegrable (u : ℝ) (u' : ℝ))]

private theorem compNoise_gaussian_increment_coordinate (hW : IsCompNoise P W Q) :
    IsGaussianProcess (fun p : ((ℝ≥0 × ℝ≥0) × Fin d) × Space d =>
      fun ω => (W p.1.1.2 ω p.2 - W p.1.1.1 ω p.2) p.1.2) P :=
  compGaussian_coordinate (V := fun (t : ℝ≥0 × ℝ≥0) z ω => W t.2 ω z - W t.1 ω z)
    (hW.gaussian_increment.comp_right fun p : (ℝ≥0 × ℝ≥0) × Space d => (p.1.1, p.1.2, p.2))

private theorem compNoise_increment_smooth (hW : IsCompNoise P W Q)
    (u u' : ℝ≥0) (ω : Ω) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (W u' ω x - W u ω x) i) :=
  (contDiff_piLp 2).mp ((hW.smooth u' ω).sub (hW.smooth u ω)) i

private theorem compNoise_increment_mean (hW : IsCompNoise P W Q)
    (u u' : ℝ≥0) (x : Space d) (i : Fin d) :
    ∫ ω, (W u' ω x - W u ω x) i ∂P = 0 :=
  compGaussian_coordinate_mean (hW.gaussian_increment.hasGaussianLaw_eval (u, u', x))
    (hW.integral_increment u u' x) i

/-- Evaluated coordinate jets of a temporal increment are centered Gaussian variables. -/
theorem IsCompNoise.gaussian_iteratedFDeriv_increment (hW : IsCompNoise P W Q)
    (u u' : ℝ≥0) (n : ℕ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    HasGaussianLaw (fun ω => iteratedFDeriv ℝ n (fun z => (W u' ω z - W u ω z) i) x v) P ∧
      ∫ ω, iteratedFDeriv ℝ n (fun z => (W u' ω z - W u ω z) i) x v ∂P = 0 := by
  let := hW.gaussian.isProbabilityMeasure
  have h := compGaussian_iteratedFDeriv (compNoise_gaussian_increment_coordinate hW)
    (fun p : (ℝ≥0 × ℝ≥0) × Fin d => fun x => compNoise_increment_mean hW p.1.1 p.1.2 x p.2)
    (fun p : (ℝ≥0 × ℝ≥0) × Fin d => fun ω => compNoise_increment_smooth hW p.1.1 p.1.2 ω p.2) n
  exact ⟨h.1.hasGaussianLaw_eval ((((u, u'), i), v), x), h.2 ((u, u'), i) x v⟩

/-- Mixed spatial covariances for a single temporal increment. -/
theorem IsCompNoise.integral_iteratedFDeriv_increment_mul (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {u u' : ℝ≥0} (hu : u ≤ u') (n m : ℕ) (i k : Fin d)
    (x y : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, iteratedFDeriv ℝ n (fun z => (W u' ω z - W u ω z) i) x v *
      iteratedFDeriv ℝ m (fun z => (W u' ω z - W u ω z) k) y w ∂P =
    ∫ r in (u : ℝ)..(u' : ℝ), Real.exp (-2 * r) * Real.exp r ^ n * (-Real.exp r) ^ m *
      iteratedFDeriv ℝ m (fun z => iteratedFDeriv ℝ n (fun z' => Q z' i k) z v)
        (Real.exp r • (x - y)) w := by
  let := hW.gaussian.isProbabilityMeasure
  exact compGaussian_iterated_cov (compNoise_gaussian_increment_coordinate hW)
    (fun p : (ℝ≥0 × ℝ≥0) × Fin d => fun x => compNoise_increment_mean hW p.1.1 p.1.2 x p.2)
    (fun p : (ℝ≥0 × ℝ≥0) × Fin d => fun ω => compNoise_increment_smooth hW p.1.1 p.1.2 ω p.2)
    (contDiff_pi.mp (contDiff_pi.mp hQ.contDiff i) k)
    ((u, u'), i) ((u, u'), k) u u' (fun x y => compNoise_increment_cov hW hQ hu x y i k) n m x y v w

end MatrixChaos
