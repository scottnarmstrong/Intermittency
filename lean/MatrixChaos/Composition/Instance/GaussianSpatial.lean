module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Separable.Smooth.Version.Coordinate
import MatrixChaos.Separable.Smooth.Version.DerivativeNorm
import MatrixChaos.Tensor.Gradient.GaussianLimit
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Spatial differentiation of smooth Gaussian fields

Centered Gaussian difference quotients converge in square mean by their pathwise convergence.
Pairing with a square-integrable variable therefore commutes with spatial differentiation. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {I J : Type*}

private theorem compGaussian_scaled_sub {X : I → Ω → ℝ} (hg : IsGaussianProcess X P)
    (a b : J → I) (c : J → ℝ) :
    IsGaussianProcess (fun j ω => c j * (X (a j) ω - X (b j) ω)) P := by
  classical
  refine hg.of_isGaussianProcess fun j => ?_
  let K : Finset I := {a j, b j}
  let L : (K → ℝ) →L[ℝ] ℝ :=
    c j • (ContinuousLinearMap.proj ⟨a j, by simp [K]⟩ -
      ContinuousLinearMap.proj ⟨b j, by simp [K]⟩)
  exact ⟨K, L, fun _ => rfl⟩

private theorem compGaussian_scaled_sub_mean {X : I → Ω → ℝ} (hg : IsGaussianProcess X P)
    (hm : ∀ i, ∫ ω, X i ω ∂P = 0) (a b : I) (c : ℝ) :
    ∫ ω, c * (X a ω - X b ω) ∂P = 0 := by
  rw [integral_const_mul, integral_sub (hg.hasGaussianLaw_eval a).integrable
    (hg.hasGaussianLaw_eval b).integrable, hm, hm, sub_self, mul_zero]

variable [IsProbabilityMeasure P]

private theorem compGaussian_tendsto_pair {X : ℕ → Ω → ℝ} {Y Z : Ω → ℝ}
    (hg : IsGaussianProcess X P) (hm : ∀ n, ∫ ω, X n ω ∂P = 0)
    (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (hz : MemLp Z 2 P) :
    Tendsto (fun n => ∫ ω, X n ω * Z ω ∂P) atTop (𝓝 (∫ ω, Y ω * Z ω ∂P)) := by
  obtain ⟨hy, hlim⟩ := Tensor.gaussian_seq_memLp_tendsto_of_ae hg hm (.of_forall ht)
  let hx (n : ℕ) := (hg.hasGaussianLaw_eval n).memLp_two
  exact Tensor.tendsto_integral_mul_of_tendsto_toLp hx (fun _ => hz) hy hz
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hx _ hy).mpr hlim) tendsto_const_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : I → E → Ω → ℝ}

private theorem compGaussian_line_deriv (f : E → ℝ) {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem compGaussian_fderiv (hg : IsGaussianProcess (fun p : I × E => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω x, DifferentiableAt ℝ (fun y => X i y ω) x) :
    IsGaussianProcess
      (fun p : (I × E) × E => fun ω => fderiv ℝ (fun y => X p.1.1 y ω) p.2 p.1.2) P ∧
    ∀ i x v, ∫ ω, fderiv ℝ (fun y => X i y ω) x v ∂P = 0 := by
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      .of_forall fun n => inv_ne_zero (by positivity)⟩
  let A (p : ℕ × ((I × E) × E)) := (p.2.1.1, p.2.2 + δ p.1 • p.2.1.2)
  let B (p : ℕ × ((I × E) × E)) := (p.2.1.1, p.2.2)
  let c (p : ℕ × ((I × E) × E)) := (δ p.1)⁻¹
  let U (p : ℕ × ((I × E) × E)) (ω : Ω) :=
    c p * (X (A p).1 (A p).2 ω - X (B p).1 (B p).2 ω)
  let D (p : (I × E) × E) (ω : Ω) := fderiv ℝ (fun y => X p.1.1 y ω) p.2 p.1.2
  have hU : IsGaussianProcess U P := compGaussian_scaled_sub hg A B c
  have hM (p : ℕ × ((I × E) × E)) : ∫ ω, U p ω ∂P = 0 :=
    compGaussian_scaled_sub_mean hg (fun p => hm p.1 p.2) (A p) (B p) (c p)
  have ht (p : (I × E) × E) (ω : Ω) :
      Tendsto (fun n => U (n, p) ω) atTop (𝓝 (D p ω)) := by
    simpa only [U, c, A, B, smul_eq_mul, zero_smul, add_zero, zero_add, Function.comp_def] using
      ((compGaussian_line_deriv _ (hs p.1.1 ω p.2) p.1.2).tendsto_slope_zero.comp hδ)
  have hL (p : (I × E) × E) := Tensor.gaussian_seq_memLp_tendsto_of_ae
    (hU.comp_right fun n => (n, p)) (fun n => hM (n, p)) (.of_forall (ht p))
  refine ⟨isGaussianProcess_of_tendstoInL2 (fun n => hU.comp_right fun p => (n, p))
    (fun p => (hL p).1) (fun p => (hL p).2), ?_⟩
  intro i x v
  let p := ((i, v), x)
  have h := compGaussian_tendsto_pair (hU.comp_right fun n => (n, p)) (fun n => hM (n, p))
    (ht p) (memLp_const (μ := P) (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 P)
  simp only [Function.comp_apply, mul_one, hM] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

omit [NormedSpace ℝ E] in
private theorem compGaussian_continuous_pair
    (hg : IsGaussianProcess (fun p : I × E => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, Continuous (fun x => X i x ω)) (i : I) {Z : Ω → ℝ} (hz : MemLp Z 2 P) :
    Continuous (fun x => ∫ ω, X i x ω * Z ω ∂P) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro z hzlim
  exact compGaussian_tendsto_pair (hg.comp_right fun n => (i, z n)) (fun n => hm i (z n))
    (fun ω => (hs i ω).continuousAt.tendsto.comp hzlim) hz

private theorem compGaussian_hasDerivAt_pair
    (hg : IsGaussianProcess (fun p : I × E => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω x, DifferentiableAt ℝ (fun y => X i y ω) x)
    (i : I) (x v : E) {Z : Ω → ℝ} (hz : MemLp Z 2 P) :
    HasDerivAt (fun t : ℝ => ∫ ω, X i (x + t • v) ω * Z ω ∂P)
      (∫ ω, fderiv ℝ (fun y => X i y ω) x v * Z ω ∂P) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro t ht
  let a (n : ℕ) := (i, x + t n • v)
  let b (_ : ℕ) := (i, x)
  let c (n : ℕ) := (t n)⁻¹
  let U (n : ℕ) (ω : Ω) := c n * (X (a n).1 (a n).2 ω - X (b n).1 (b n).2 ω)
  have hgU : IsGaussianProcess U P := compGaussian_scaled_sub hg a b c
  have hmU (n : ℕ) : ∫ ω, U n ω ∂P = 0 :=
    compGaussian_scaled_sub_mean hg (fun p => hm p.1 p.2) (a n) (b n) (c n)
  have h := compGaussian_tendsto_pair hgU hmU (fun ω => by
    simpa only [U, a, b, c, Function.comp_def, smul_eq_mul, zero_smul, add_zero, zero_add] using
      (compGaussian_line_deriv _ (hs i ω x) v).tendsto_slope_zero.comp ht) hz
  refine h.congr fun n => ?_
  have hInt (y : E) : Integrable (fun ω => X i y ω * Z ω) P :=
    (hg.hasGaussianLaw_eval (i, y)).memLp_two.integrable_mul hz
  simp only [U, a, b, c, Function.comp_apply, smul_eq_mul, zero_smul, add_zero, sub_mul, mul_assoc]
  rw [integral_const_mul, integral_sub (hInt _) (hInt _), zero_add]

variable {d : ℕ}

private theorem compGaussian_hasFDerivAt_pair
    {X : I → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hg : IsGaussianProcess (fun p : I × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω))
    (i : I) {Z : Ω → ℝ} (hz : MemLp Z 2 P) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y => ∫ ω, X i y ω * Z ω ∂P)
      (Smooth.spatialCoordinateDerivative fun j =>
        ∫ ω, fderiv ℝ (fun y => X i y ω) x (EuclideanSpace.single j 1) * Z ω ∂P) x := by
  let D (y w : EuclideanSpace ℝ (Fin d)) (ω : Ω) := fderiv ℝ (fun z => X i z ω) y w
  have hdiff a ω x := (hs a ω).differentiable (by simp) x
  obtain ⟨hg', hm'⟩ := compGaussian_fderiv hg hm hdiff
  have hcont (w : EuclideanSpace ℝ (Fin d)) : Continuous fun y => ∫ ω, D y w ω * Z ω ∂P :=
    compGaussian_continuous_pair hg' (fun p y => hm' p.1 y p.2)
      (fun p ω => ((hs p.1 ω).continuous_fderiv (by simp)).clm_apply continuous_const) (i, w) hz
  refine Smooth.hasFDerivAt_of_coordinateLines
    (a := fun y j => ∫ ω, D y (EuclideanSpace.single j 1) ω * Z ω ∂P)
    (fun j => hcont _) ?_ x
  intro y j r
  let w : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have h := compGaussian_hasDerivAt_pair hg hm hdiff i (y + r • w) w hz
  have hshift : HasDerivAt (fun s : ℝ => s - r) 1 r := (hasDerivAt_id' r).sub_const r
  convert h.scomp_of_eq r hshift (sub_self r).symm using 1
  · ext s
    simp only [Function.comp_apply, add_assoc, ← add_smul]
    rw [show r + (s - r) = s by abel]
  · simp only [one_smul]
    rfl

/-- The first derivative of the pairing is the pairing with the pathwise first derivative. -/
theorem compGaussian_fderiv_integral_mul
    {X : I → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hg : IsGaussianProcess (fun p : I × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω))
    (i : I) {Z : Ω → ℝ} (hz : MemLp Z 2 P) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => ∫ ω, X i y ω * Z ω ∂P) x v =
      ∫ ω, fderiv ℝ (fun y => X i y ω) x v * Z ω ∂P := by
  have hf := (compGaussian_hasFDerivAt_pair hg hm hs i hz x).differentiableAt
  have hdiff a ω x := (hs a ω).differentiable (by simp) x
  exact ((compGaussian_hasDerivAt_pair hg hm hdiff i x v hz).unique
    (compGaussian_line_deriv _ hf v)).symm

/-- Pairing a smooth Gaussian field with a square-integrable variable gives a smooth function. -/
theorem compGaussian_contDiff_integral_mul
    {X : I → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hg : IsGaussianProcess (fun p : I × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω))
    (i : I) {Z : Ω → ℝ} (hz : MemLp Z 2 P) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∫ ω, X i y ω * Z ω ∂P) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing I X with
  | zero =>
    exact contDiff_zero.mpr (compGaussian_continuous_pair hg hm (fun j ω => (hs j ω).continuous) i hz)
  | succ n ih =>
    have hdiff a ω x := (hs a ω).differentiable (by simp) x
    obtain ⟨hg', hm'⟩ := compGaussian_fderiv hg hm hdiff
    have hf : Differentiable ℝ (fun y => ∫ ω, X i y ω * Z ω ∂P) :=
      fun x => (compGaussian_hasFDerivAt_pair hg hm hs i hz x).differentiableAt
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨hf, by simp, fun v => ?_⟩
    simp_rw [compGaussian_fderiv_integral_mul hg hm hs i hz]
    exact ih hg' (fun p y => hm' p.1 y p.2)
      (fun p ω => ((hs p.1 ω).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
      (i, v)


/-- Spatial derivatives of fixed order, evaluated on directions, are centered and jointly
Gaussian across the field labels, points and directions. -/
theorem compGaussian_iteratedFDeriv
    {X : I → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hg : IsGaussianProcess (fun p : I × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω)) (n : ℕ) :
    IsGaussianProcess (fun p : (I × (Fin n → EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) =>
      fun ω => iteratedFDeriv ℝ n (fun x => X p.1.1 x ω) p.2 p.1.2) P ∧
    ∀ i x v, ∫ ω, iteratedFDeriv ℝ n (fun y => X i y ω) x v ∂P = 0 := by
  induction n generalizing I X with
  | zero =>
    exact ⟨by simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      hg.comp_right (fun p : (I × _) × _ => (p.1.1, p.2)),
      fun i x v => by simpa only [iteratedFDeriv_zero_apply] using hm i x⟩
  | succ n ih =>
    obtain ⟨hg', hm'⟩ := compGaussian_fderiv hg hm (fun i ω x => (hs i ω).differentiable (by simp) x)
    obtain ⟨hgn, hmn⟩ := ih (I := I × EuclideanSpace ℝ (Fin d)) hg' (fun p y => hm' p.1 y p.2)
      (fun p ω => ((hs p.1 ω).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
    refine ⟨(hgn.comp_right (fun p : (I × (Fin (n + 1) → EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) =>
      (((p.1.1, p.1.2 (Fin.last n)), Fin.init p.1.2), p.2))).congr
      (fun p => .of_forall fun ω => ?_), fun i x v => ?_⟩
    · exact (Smooth.iteratedFDeriv_spatial_succ (hs p.1.1 ω) p.2 p.1.2).symm
    · simpa only [Smooth.iteratedFDeriv_spatial_succ (hs i _) x v] using
        hmn (i, v (Fin.last n)) x (Fin.init v)

/-- All spatial derivatives of the pairing are the pairings with the pathwise derivatives. -/
theorem compGaussian_iteratedFDeriv_integral_mul
    {X : I → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hg : IsGaussianProcess (fun p : I × EuclideanSpace ℝ (Fin d) => X p.1 p.2) P)
    (hm : ∀ i x, ∫ ω, X i x ω ∂P = 0)
    (hs : ∀ i ω, ContDiff ℝ (⊤ : ℕ∞) (fun x => X i x ω))
    (i : I) {Z : Ω → ℝ} (hz : MemLp Z 2 P) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun y => ∫ ω, X i y ω * Z ω ∂P) x v =
      ∫ ω, iteratedFDeriv ℝ n (fun y => X i y ω) x v * Z ω ∂P := by
  induction n generalizing I X with
  | zero => simp only [iteratedFDeriv_zero_apply]
  | succ n ih =>
    obtain ⟨hg', hm'⟩ := compGaussian_fderiv hg hm (fun i ω x => (hs i ω).differentiable (by simp) x)
    rw [Smooth.iteratedFDeriv_spatial_succ (compGaussian_contDiff_integral_mul hg hm hs i hz)]
    simp_rw [compGaussian_fderiv_integral_mul hg hm hs i hz,
      Smooth.iteratedFDeriv_spatial_succ (hs i _) x v]
    exact ih hg' (fun p y => hm' p.1 y p.2)
      (fun p ω => ((hs p.1 ω).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const)
      (i, v (Fin.last n)) (Fin.init v)

end MatrixChaos
