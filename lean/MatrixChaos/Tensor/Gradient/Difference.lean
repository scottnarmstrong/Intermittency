module

public import MatrixChaos.Frozen.Defs.jacobian
public import MatrixChaos.Frozen.Defs.IsCentredL2
public import MatrixChaos.Frozen.Defs.IsStationaryField
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Tensor.Gradient.GaussianLimit
import MatrixChaos.Common.Isonormal.Basic
import MatrixChaos.Common.Law.Distribution
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic.Ring

/-! Symmetric differences approximate the Jacobian of a differentiable Gaussian field.
Stationarity allows the two difference directions in its covariance to be exchanged. -/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}

private noncomputable def gradStep (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private noncomputable def gradQuot (n : ℕ) (f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    let v := gradStep n • EuclideanSpace.single j (1 : ℝ)
    (2 * gradStep n)⁻¹ * (f v i - f (-v) i)

private theorem tendsto_gradStep : Tendsto gradStep atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private theorem gradStep_ne_zero (n : ℕ) : gradStep n ≠ 0 :=
  inv_ne_zero (by positivity)

private theorem tendsto_gradQuot_entry
    {f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ} (hf : DifferentiableAt ℝ f 0)
    (i j : Fin d) :
    Tendsto (fun n => gradQuot n f i j) atTop (𝓝 (jacobian f 0 i j)) := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  let g (t : ℝ) := f (t • v) i
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 :=
    by simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hg : HasDerivAt g (jacobian f 0 i j) 0 := by
    have h := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ v).symm)
    exact (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have hpos : Tendsto gradStep atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_gradStep, Eventually.of_forall gradStep_ne_zero⟩
  have hneg : Tendsto (fun n => -gradStep n) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using tendsto_gradStep.neg,
        Eventually.of_forall fun n => neg_ne_zero.mpr (gradStep_ne_zero n)⟩
  have h := ((hg.tendsto_slope_zero.comp hpos).add
      (hg.tendsto_slope_zero.comp hneg)).const_mul (2 : ℝ)⁻¹
  have hval : (2 : ℝ)⁻¹ * (jacobian f 0 i j + jacobian f 0 i j) = jacobian f 0 i j := by ring
  rw [hval] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, gradQuot, of_apply, g, v, ← neg_smul, zero_add, smul_eq_mul, inv_neg,
    _root_.mul_inv_rev]
  ring

private theorem isGaussianProcess_gradQuot
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) :
    IsGaussianProcess (fun p : ℕ × (Fin d × Fin d) => fun ω =>
      gradQuot p.1 (ψ ω) p.2.1 p.2.2) P := by
  classical
  apply hgauss.of_isGaussianProcess
  rintro ⟨n, i, j⟩
  let v := gradStep n • EuclideanSpace.single j (1 : ℝ)
  let I : Finset (EuclideanSpace ℝ (Fin d)) := {v, -v}
  let eval (x : I) := (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj x : (I → Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
  let L : (I → Fin d → ℝ) →L[ℝ] ℝ :=
    (2 * gradStep n)⁻¹ • (eval ⟨v, by simp [I]⟩ - eval ⟨-v, by simp [I]⟩)
  exact ⟨I, L, fun _ => rfl⟩

private theorem field_entry_memLp (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : MemLp (fun ω => ψ ω x i) 2 P :=
  ((hgauss.hasGaussianLaw_eval x).map (ContinuousLinearMap.proj i)).memLp_two

variable [IsProbabilityMeasure P]

private theorem gradQuot_expectation (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0) (n : ℕ) (i j : Fin d) :
    ∫ ω, gradQuot n (ψ ω) i j ∂P = 0 := by
  have he (x : EuclideanSpace ℝ (Fin d)) : ∫ ω, ψ ω x i ∂P = 0 := by
    change ∫ ω, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ) (ψ ω x) ∂P = 0
    rw [ContinuousLinearMap.integral_comp_comm _ (hgauss.hasGaussianLaw_eval x).integrable, hcent]
    exact map_zero _
  let v := gradStep n • EuclideanSpace.single j (1 : ℝ)
  change ∫ ω, (2 * gradStep n)⁻¹ * (ψ ω v i - ψ ω (-v) i) ∂P = 0
  rw [integral_const_mul, integral_sub ((field_entry_memLp hgauss v i).integrable one_le_two)
    ((field_entry_memLp hgauss (-v) i).integrable one_le_two)]
  rw [he, he, sub_zero, mul_zero]

private theorem gradQuot_to_jacobian
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0) (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0)
    (i j : Fin d) :
    MemLp (fun ω => jacobian (ψ ω) 0 i j) 2 P ∧
      Tendsto (fun n => eLpNorm
        (fun ω => gradQuot n (ψ ω) i j - jacobian (ψ ω) 0 i j) 2 P) atTop (𝓝 0) :=
  gaussian_seq_memLp_tendsto_of_ae
    ((isGaussianProcess_gradQuot hgauss).comp_right fun n => (n, i, j))
    (fun n => gradQuot_expectation hgauss hcent n i j)
    (Eventually.of_forall fun ω => tendsto_gradQuot_entry (hψ ω) i j)

omit [IsProbabilityMeasure P] in
private theorem gradQuot_memLp (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (n : ℕ) (i j : Fin d) : MemLp (fun ω => gradQuot n (ψ ω) i j) 2 P :=
  ((isGaussianProcess_gradQuot hgauss).hasGaussianLaw_eval (n, i, j)).memLp_two

/-- At the origin, the Jacobian is jointly Gaussian with centered square-integrable entries. -/
theorem jacobian_zero_gaussian_centered (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0) (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0) :
    HasGaussianLaw (fun ω => jacobian (ψ ω) 0) P ∧
      IsCentredL2 P (fun ω => jacobian (ψ ω) 0) := by
  classical
  have hL := gradQuot_to_jacobian hgauss hcent hψ
  constructor
  · have hJ : IsGaussianProcess (fun p : Fin d × Fin d => fun ω =>
        jacobian (ψ ω) 0 p.1 p.2) P :=
      isGaussianProcess_of_tendstoInL2
        (fun n => (isGaussianProcess_gradQuot hgauss).comp_right fun p => (n, p))
        (fun p => (hL p.1 p.2).1) (fun p => (hL p.1 p.2).2)
    let J : Finset (Fin d × Fin d) := Finset.univ
    let L : (J → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) :=
      { toFun := fun x i j => x ⟨(i, j), Finset.mem_univ _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := continuous_pi fun _ => continuous_pi fun _ => continuous_apply _ }
    exact (hJ.hasGaussianLaw Finset.univ).map L
  · intro i j
    refine ⟨(hL i j).1, ?_⟩
    let hQ := fun n => gradQuot_memLp hgauss n i j
    have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hQ _ (hL i j).1).mpr (hL i j).2
    have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
    have h := tendsto_integral_mul_of_tendsto_toLp hQ (fun _ => h1) (hL i j).1 h1
      hlim tendsto_const_nhds
    simp only [mul_one, gradQuot_expectation hgauss hcent] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

/-- Equal field laws give equal laws for Jacobians at the origin on differentiable paths. -/
theorem identDistrib_jacobian_zero
    {φ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (h : IdentDistrib φ ψ P P)
    (hφ : ∀ ω, DifferentiableAt ℝ (φ ω) 0) (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0) :
    IdentDistrib (fun ω => jacobian (φ ω) 0) (fun ω => jacobian (ψ ω) 0) P P := by
  have hQ (n : ℕ) : IdentDistrib (γ := Fin d → Fin d → ℝ) (fun ω => gradQuot n (φ ω))
      (fun ω => gradQuot n (ψ ω)) P P := by
    refine h.comp (u := gradQuot n) (Measurable.of_eval fun i => Measurable.of_eval fun j => ?_)
    change Measurable (fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ =>
      (2 * gradStep n)⁻¹ *
        (f (gradStep n • EuclideanSpace.single j 1) i -
          f (-(gradStep n • EuclideanSpace.single j 1)) i))
    fun_prop
  have hlim {f : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
      (hf : ∀ ω, DifferentiableAt ℝ (f ω) 0) :
      ∀ ω, Tendsto (fun n => (gradQuot n (f ω) : Fin d → Fin d → ℝ))
        atTop (𝓝 (jacobian (f ω) 0 : Fin d → Fin d → ℝ)) :=
    fun ω => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_gradQuot_entry (hf ω) i j
  have hma (n : ℕ) := (hQ n).aemeasurable_fst.aestronglyMeasurable
  have hmb (n : ℕ) := (hQ n).aemeasurable_snd.aestronglyMeasurable
  have ha := Eventually.of_forall (f := ae P) (hlim hφ)
  have hb := Eventually.of_forall (f := ae P) (hlim hψ)
  exact IdentDistrib.of_tendstoInMeasure (E := Fin d → Fin d → ℝ) hQ
    (tendstoInMeasure_of_tendsto_ae hma ha) (tendstoInMeasure_of_tendsto_ae hmb hb)
    (aestronglyMeasurable_of_tendsto_ae atTop hma ha).aemeasurable
    (aestronglyMeasurable_of_tendsto_ae atTop hmb hb).aemeasurable

omit [IsProbabilityMeasure P] in
private theorem stationary_entry_pair (hstat : IsStationaryField P ψ)
    (x y : EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    (∫ ω, ψ ω x i * ψ ω y k ∂P) = ∫ ω, ψ ω 0 i * ψ ω (y - x) k ∂P := by
  have h := (hstat x).comp (u := fun f => f 0 i * f (y - x) k) (by fun_prop)
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using h.integral_eq

omit [IsProbabilityMeasure P] in
private theorem stationary_integral_gradQuot_mul
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P) (hstat : IsStationaryField P ψ)
    (n : ℕ) (i j k l : Fin d) :
    (∫ ω, gradQuot n (ψ ω) i j * gradQuot n (ψ ω) k l ∂P) =
      ∫ ω, gradQuot n (ψ ω) i l * gradQuot n (ψ ω) k j ∂P := by
  let c := (2 * gradStep n)⁻¹
  let C (z : EuclideanSpace ℝ (Fin d)) := ∫ ω, ψ ω 0 i * ψ ω z k ∂P
  have hInt (x y : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => ψ ω x i * ψ ω y k) P :=
    (field_entry_memLp hgauss x i).integrable_mul (field_entry_memLp hgauss y k)
  have hexpand (x y : EuclideanSpace ℝ (Fin d)) :
      (∫ ω, (c * (ψ ω x i - ψ ω (-x) i)) * (c * (ψ ω y k - ψ ω (-y) k)) ∂P) =
      c ^ 2 * (C (y - x) - C (-y - x) - (C (y + x) - C (-y + x))) := by
    calc
      _ = ∫ ω, c ^ 2 * (ψ ω x i * ψ ω y k - ψ ω x i * ψ ω (-y) k -
            (ψ ω (-x) i * ψ ω y k - ψ ω (-x) i * ψ ω (-y) k)) ∂P :=
        integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ = _ := by
        have hx (z : EuclideanSpace ℝ (Fin d)) :
            Integrable (fun ω => ψ ω z i * ψ ω y k - ψ ω z i * ψ ω (-y) k) P :=
          (hInt z y).sub (hInt z (-y))
        rw [integral_const_mul, integral_sub (hx x) (hx (-x)),
          integral_sub (hInt x y) (hInt x (-y)),
          integral_sub (hInt (-x) y) (hInt (-x) (-y))]
        rw [stationary_entry_pair hstat x y i k, stationary_entry_pair hstat x (-y) i k,
          stationary_entry_pair hstat (-x) y i k, stationary_entry_pair hstat (-x) (-y) i k,
          sub_neg_eq_add, sub_neg_eq_add]
  let a := gradStep n • EuclideanSpace.single j (1 : ℝ)
  let b := gradStep n • EuclideanSpace.single l (1 : ℝ)
  change (∫ ω, (c * (ψ ω a i - ψ ω (-a) i)) * (c * (ψ ω b k - ψ ω (-b) k)) ∂P) =
    ∫ ω, (c * (ψ ω b i - ψ ω (-b) i)) * (c * (ψ ω a k - ψ ω (-a) k)) ∂P
  rw [hexpand, hexpand, show -b - a = -a - b by abel,
    show b + a = a + b by abel, show -b + a = a - b by abel, show -a + b = b - a by abel]
  ring

/-- A stationary differentiable centered Gaussian field with zero divergence has
zero expected Jacobian square. -/
theorem matrixIntegral_jacobian_zero_mul_self
    (hgauss : IsGaussianProcess (fun x ω => ψ ω x) P)
    (hcent : ∀ x, ∫ ω, ψ ω x ∂P = 0) (hstat : IsStationaryField P ψ)
    (hψ : ∀ ω, DifferentiableAt ℝ (ψ ω) 0)
    (hdiv : ∀ ω, (jacobian (ψ ω) 0).trace = 0) :
    matrixIntegral P (fun ω => jacobian (ψ ω) 0 * jacobian (ψ ω) 0) = 0 := by
  let J (ω : Ω) := jacobian (ψ ω) 0
  have hL := gradQuot_to_jacobian hgauss hcent hψ
  have hv (i j : Fin d) := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _
    (fun n => gradQuot_memLp hgauss n i j) _ (hL i j).1).mpr (hL i j).2
  have hp (i j k l : Fin d) := tendsto_integral_mul_of_tendsto_toLp
    (fun n => gradQuot_memLp hgauss n i j) (fun n => gradQuot_memLp hgauss n k l)
    (hL i j).1 (hL k l).1 (hv i j) (hv k l)
  have hswap (i j k l : Fin d) :
      (∫ ω, J ω i j * J ω k l ∂P) = ∫ ω, J ω i l * J ω k j ∂P :=
    tendsto_nhds_unique_of_forall (hp i j k l) (hp i l k j)
      (fun n => stationary_integral_gradQuot_mul hgauss hstat n i j k l)
  ext i l
  change (∫ ω, ∑ j : Fin d, J ω i j * J ω j l ∂P) = 0
  rw [integral_finsetSum (f := fun j ω => J ω i j * J ω j l) Finset.univ
    (fun j _ => (hL i j).1.integrable_mul (hL j l).1)]
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => hswap i j j l)]
  rw [← integral_finsetSum (f := fun j ω => J ω i l * J ω j j) Finset.univ
    (fun j _ => (hL i l).1.integrable_mul (hL j j).1)]
  have he (ω : Ω) : (∑ j : Fin d, J ω i l * J ω j j) = 0 := by
    rw [← Finset.mul_sum]
    change J ω i l * (jacobian (ψ ω) 0).trace = 0
    rw [hdiv ω, mul_zero]
  simp only [he, integral_zero]

end MatrixChaos.Tensor
