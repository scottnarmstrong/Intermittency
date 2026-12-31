module

public import MatrixChaos.Separable.Smooth.Drivers.Block
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Separable.Smooth.Drivers.Increments
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.Moments.Mean
import MatrixChaos.Common.Law.Convergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Joint laws and passage of moment bounds to the limit -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Smooth

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A finite family of derivative-field drivers has a joint Gaussian law as a process
and joint independent increments. -/
theorem gaussian_indepIncrements_derivDrivers
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    {ι : Type*} [Fintype ι]
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : ι → Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d))
    (x : ι → Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d))) :
    IsGaussianProcess (E := ι → Fin n → Fin n → ℝ)
      (fun t ω a => derivDriver Xd c (μ a) k l (x a) t ω) P ∧
    HasIndepIncrements (fun t ω a => derivDriver Xd c (μ a) k l (x a) t ω) P := by
  classical
  let I := (Fin d → ℕ) × EuclideanSpace ℝ (Fin d)
  let L : (I → Matrix (Fin d) (Fin d) ℝ) →+ (ι → Matrix (Fin n) (Fin n) ℝ) :=
    { toFun := fun f a => Matrix.of fun i j => c i j * f (μ a i j, x a i j) (k i j) (l i j)
      map_zero' := by ext a i j; simp
      map_add' := fun f g => by ext a i j; simp [mul_add] }
  have hentry (p : I) (i j : Fin d) : Measurable fun f : I → Matrix (Fin d) (Fin d) ℝ =>
      f p i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply p))
  have hL : Measurable L := Measurable.of_eval fun a => Measurable.of_eval fun i =>
    Measurable.of_eval fun j => (hentry (μ a i j, x a i j) (k i j) (l i j)).const_mul _
  refine ⟨?_, (hasIndepIncrements_derivFields hg hcen hcov).map' (f := L) hL⟩
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        fun ω => Xd p.1 p.2.1 ω p.2.2) P := hg
  refine g.of_isGaussianProcess fun t => ?_
  let J := Finset.univ.image fun p : ι × Fin n × Fin n =>
    (μ p.1 p.2.1 p.2.2, t, x p.1 p.2.1 p.2.2)
  have hJ (a i j) : (μ a i j, t, x a i j) ∈ J :=
    Finset.mem_image.2 ⟨(a, i, j), Finset.mem_univ _, rfl⟩
  exact ⟨J, ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => c i j •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (l i j)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) (k i j)).comp
          (ContinuousLinearMap.proj ⟨_, hJ a i j⟩)), fun ω => rfl⟩

/-- A continuous map of finitely many entrywise dyadic limits inherits a uniform moment
bound on the corresponding finite approximants. -/
theorem integral_frobNorm_rpow_of_eulerLimits {ι : Type*} [Fintype ι]
    {m : ℕ} {A : ι → ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    {L : ι → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hL : ∀ i, TendstoInL2 P (A i) atTop (L i))
    {F : (ι → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hF : Continuous F) {q C : ℝ} (hq : 0 ≤ q)
    (hi : ∀ j, Integrable (fun ω => frobNorm (F (fun i => A i j ω)) ^ q) P)
    (hb : ∀ j, (∫ ω, frobNorm (F (fun i => A i j ω)) ^ q ∂P) ≤ C) :
    Integrable (fun ω => frobNorm (F (fun i => L i ω)) ^ q) P ∧
      (∫ ω, frobNorm (F (fun i => L i ω)) ^ q ∂P) ≤ C := by
  have hconv := tendstoInMeasure_pi fun i => (hL i).tendstoInMeasure
  obtain ⟨ψ, _, hψ⟩ := hconv.exists_seq_tendsto_ae
  have : OpensMeasurableSpace (ι → Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (OpensMeasurableSpace (ι → Fin n → Fin n → ℝ))
  have hc := (continuous_frobNorm_rpow (d := m) hq).comp hF
  exact integrable_integral_le_of_ae_tendsto (fun j => hi (ψ j))
    (fun _ => .of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hc.measurable.aestronglyMeasurable.comp_aemeasurable
      (.of_eval fun i => (hL i).aemeasurable))
    (.of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hψ.mono fun _ hw => hc.continuousAt.tendsto.comp hw) (fun j => hb (ψ j)) tendsto_const_nhds

end MatrixChaos.Smooth
