module

public import MatrixChaos.Common.Euler.Defs.Driver
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import MatrixChaos.Tree.Limit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

/-! # Finite samples of joint Gaussian drivers and their Euler products -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped NNReal

namespace MatrixChaos.Tree

variable {d m : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {Λ : ℝ≥0}

omit [IsProbabilityMeasure P] in
private theorem integral_gaussian_eval_mul_of_le
    {X : Set.Iic Λ → Ω → Fin m → Fin d → Fin d → ℝ}
    (hg : IsGaussianProcess X P) (hi : HasIndepIncrements X P)
    (h0 : ∀ᵐ ω ∂P, X ⟨0, Set.mem_Iic.mpr zero_le⟩ ω = 0)
    (hz : ∀ t i a b, ∫ ω, X t ω i a b ∂P = 0)
    {s t : Set.Iic Λ} (hst : s ≤ t) (i j : Fin m) (a b c e : Fin d) :
    (∫ ω, X s ω i a b * X t ω j c e ∂P) =
      ∫ ω, X s ω i a b * X s ω j c e ∂P := by
  let f (ω : Ω) := X s ω i a b
  let g (ω : Ω) := X s ω j c e
  let k (ω : Ω) := X t ω j c e
  have hf : MemLp f 2 P := ((((hg.hasGaussianLaw_eval s).eval i).eval a).eval b).memLp_two
  have hg' : MemLp g 2 P := ((((hg.hasGaussianLaw_eval s).eval j).eval c).eval e).memLp_two
  have hk : MemLp k 2 P := ((((hg.hasGaussianLaw_eval t).eval j).eval c).eval e).memLp_two
  have hind : IndepFun f (fun ω => k ω - g ω) P :=
    (hi.indepFun_eval_sub (r := ⟨0, Set.mem_Iic.mpr zero_le⟩)
      (show (0 : ℝ≥0) ≤ s.1 from zero_le) hst h0).comp
      (φ := fun M : Fin m → Fin d → Fin d → ℝ => M i a b)
      (ψ := fun M : Fin m → Fin d → Fin d → ℝ => M j c e)
      (by fun_prop) (by fun_prop)
  have hzero := hind.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    (hk.sub hg').aestronglyMeasurable
  change (∫ ω, f ω * (k ω - g ω) ∂P) = _ at hzero
  simp only [mul_sub] at hzero
  rw [integral_sub (f := fun ω => f ω * k ω) (g := fun ω => f ω * g ω)
    (hf.integrable_mul hk) (hf.integrable_mul hg')] at hzero
  rw [show (∫ ω, f ω ∂P) = 0 from hz s i a b, zero_mul] at hzero
  exact sub_eq_zero.mp hzero

omit [IsProbabilityMeasure P] in
/-- Independence of later increments makes two-time covariance equal to the covariance at the
earlier time, even when the coordinates differ. -/
theorem integral_gaussian_eval_mul_eq_min
    {X : Set.Iic Λ → Ω → Fin m → Fin d → Fin d → ℝ}
    (hg : IsGaussianProcess X P) (hi : HasIndepIncrements X P)
    (h0 : ∀ᵐ ω ∂P, X ⟨0, Set.mem_Iic.mpr zero_le⟩ ω = 0)
    (hz : ∀ t i a b, ∫ ω, X t ω i a b ∂P = 0)
    (s t : Set.Iic Λ) (i j : Fin m) (a b c e : Fin d) :
    (∫ ω, X s ω i a b * X t ω j c e ∂P) =
      ∫ ω, X (min s t) ω i a b * X (min s t) ω j c e ∂P := by
  rcases le_total s t with h | h
  · rw [min_eq_left h]
    exact integral_gaussian_eval_mul_of_le hg hi h0 hz h i j a b c e
  · rw [min_eq_right h]
    simpa only [mul_comm] using integral_gaussian_eval_mul_of_le hg hi h0 hz h j i c e a b

omit [IsProbabilityMeasure P] in
private theorem finite_samples_gaussian {I : Type*} [Fintype I] (u : I → Set.Iic Λ)
    (v : I → Fin m) (a b : I → Fin d)
    {X : Set.Iic Λ → Ω → Fin m → Fin d → Fin d → ℝ} (h : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω => WithLp.toLp 2 (fun p => X (u p) ω (v p) (a p) (b p)) :
      Ω → EuclideanSpace ℝ I) P := by
  let S : Finset I := Finset.univ
  let π (p : I) : S := ⟨p, Finset.mem_univ _⟩
  let L : (S → Fin m → Fin d → Fin d → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun p =>
      (ContinuousLinearMap.proj (φ := fun _ : Fin d => ℝ) (b p)).comp
        ((ContinuousLinearMap.proj (φ := fun _ : Fin d => Fin d → ℝ) (a p)).comp
          ((ContinuousLinearMap.proj (φ := fun _ : Fin m => Fin d → Fin d → ℝ) (v p)).comp
            (ContinuousLinearMap.proj (φ := fun _ : S => Fin m → Fin d → Fin d → ℝ) (π p))))
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm
  exact ((h.comp_right u).hasGaussianLaw Finset.univ).map (e.toContinuousLinearMap.comp L)

/-- Convergence of all centred covariance entries implies convergence of the Euler products at a
fixed partition. The products are continuous polynomials in the finitely many sampled levels. -/
theorem tendstoInDistribution_eulerProd
    {X : ℕ → Set.Iic Λ → Ω → Fin m → Fin d → Fin d → ℝ}
    {Y : Set.Iic Λ → Ω' → Fin m → Fin d → Fin d → ℝ}
    (hX : ∀ n, IsGaussianProcess (X n) P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ n t i a b, ∫ ω, X n t ω i a b ∂P = 0)
    (hYm : ∀ t i a b, ∫ ω, Y t ω i a b ∂Q = 0)
    (hc : ∀ s t i j a b c e, Tendsto (fun n => ∫ ω, X n s ω i a b * X n t ω j c e ∂P)
      atTop (𝓝 (∫ ω, Y s ω i a b * Y t ω j c e ∂Q)))
    {B : ℕ → ℝ≥0 → Ω → Fin m → Matrix (Fin d) (Fin d) ℝ}
    {D : ℝ≥0 → Ω' → Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ n (t : Set.Iic Λ), B n t = X n t) (hD : ∀ t : Set.Iic Λ, D t = Y t)
    {π : List ℝ≥0} (hπ : IsPartition Λ π) :
    TendstoInDistribution (E := Fin m → Fin d → Fin d → ℝ)
      (fun n ω i => eulerProd (fun t ω' => B n t ω' i) π ω) atTop
      (fun ω i => eulerProd (fun t ω' => D t ω' i) π ω) (fun _ => P) Q := by
  let ps := (π.zip π.tail).reverse
  let I := Fin ps.length × (Bool × (Fin m × (Fin d × Fin d)))
  have ht (p : Fin ps.length) : (ps.get p).1 ≤ Λ ∧ (ps.get p).2 ≤ Λ := by
    have h := List.of_mem_zip (List.mem_reverse.mp (List.get_mem ps p))
    exact ⟨hπ.le_of_mem h.1, hπ.le_of_mem (List.mem_of_mem_tail h.2)⟩
  let u (p : I) : Set.Iic Λ := if p.2.1 then ⟨(ps.get p.1).2, (ht p.1).2⟩
    else ⟨(ps.get p.1).1, (ht p.1).1⟩
  let v (p : I) := p.2.2.1
  let a (p : I) := p.2.2.2.1
  let b (p : I) := p.2.2.2.2
  have hw := Gaussian.tendstoInDistribution_of_cov
    (fun n => finite_samples_gaussian u v a b (hX n)) (finite_samples_gaussian u v a b hY)
    (fun n p => hXm n (u p) (v p) (a p) (b p)) (fun p => hYm (u p) (v p) (a p) (b p))
    (fun p q => hc (u p) (u q) (v p) (v q) (a p) (b p) (a q) (b q))
  let Mat := Matrix (Fin d) (Fin d) ℝ
  let F (z : EuclideanSpace ℝ I) (i : Fin m) :=
    (List.ofFn fun p : Fin ps.length =>
      (1 : Mat) + Matrix.of fun k l => z (p, true, i, k, l) - z (p, false, i, k, l)).prod
  have hF : Continuous (F : EuclideanSpace ℝ I → Fin m → Fin d → Fin d → ℝ) := by
    apply continuous_pi
    intro i
    let factor (p : Fin ps.length) (z : EuclideanSpace ℝ I) :=
      (1 : Mat) + Matrix.of fun k l => z (p, true, i, k, l) - z (p, false, i, k, l)
    have h := continuous_list_prod (f := factor) (List.ofFn id) (fun p _ =>
      continuous_const.add (continuous_matrix fun k l =>
        (EuclideanSpace.proj (p, true, i, k, l)).continuous.sub
          (EuclideanSpace.proj (p, false, i, k, l)).continuous))
    simpa only [F, factor, List.map_ofFn, Function.comp_def, id_eq] using h
  have eval (M : ℝ≥0 → Fin m → Mat) (i : Fin m) :
      F (WithLp.toLp 2 (fun p => M (u p) (v p) (a p) (b p))) i =
        eulerProd (fun t (_ : Unit) => M t i) π () := by
    simp only [F, u, v, a, b, Bool.false_eq_true, ite_false, ite_true, List.get_eq_getElem]
    unfold eulerProd
    apply congrArg List.prod
    rw [← List.ofFn_getElem_eq_map ps]
    rfl
  have h₁ : (fun n ω i => F (WithLp.toLp 2 (fun p => X n (u p) ω (v p) (a p) (b p))) i) =
      fun n ω i => eulerProd (fun t ω' => B n t ω' i) π ω := by
    funext n ω i
    calc
      _ = eulerProd (fun t (_ : Unit) => B n t ω i) π () := by
        simpa only [hB] using eval (fun t => B n t ω) i
      _ = _ := eulerProd_congr _ (fun _ _ => rfl)
  have h₂ : (fun ω i => F (WithLp.toLp 2 (fun p => Y (u p) ω (v p) (a p) (b p))) i) =
      fun ω i => eulerProd (fun t ω' => D t ω' i) π ω := by
    funext ω i
    calc
      _ = eulerProd (fun t (_ : Unit) => D t ω i) π () := by
        simpa only [hD] using eval (fun t => D t ω) i
      _ = _ := eulerProd_congr _ (fun _ _ => rfl)
  rw [← h₁, ← h₂]
  exact hw.continuous_comp (F := Fin m → Fin d → Fin d → ℝ) hF

end MatrixChaos.Tree
