module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.sepM
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.Moments.Limit
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Separable.Mart.Fubini
import MatrixChaos.Separable.Mart.Moments
import MatrixChaos.Separable.Version.Martingale
import Mathlib.MeasureTheory.Integral.Prod

/-! Proof of `MatrixChaos.martingale_sepM`: Proposition 4.3(ii): `(M_t(f))_t` is a matrix martingale with mean
`(∫ f) Id`, by integrating the pointwise martingales `E_t(x)` over `x`. -/

/-! `M_t(f)` is a martingale: integrate the pointwise martingales `E_t(x)` over `x`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- `E[E_t(x)] = Id`: the dyadic Euler products have mean `Id`. -/
private theorem sepMart_mean_sepChaos (hX : IsSepNoise P X σS2 σΩ2 k₀) (hk₀1 : k₀ 0 = 1)
    (β : ℝ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (sepChaos hX β t x) = 1 := by
  have driver := (hX.isSlBrownian_apply hk₀1 x).isEulerDriver β t
  have hsort (N : ℕ) : (uniformPartition t N).Pairwise (· ≤ ·) :=
    List.pairwise_le_range.map _ fun a b hab => by gcongr
  have hle (N : ℕ) : ∀ s ∈ uniformPartition t N, s ≤ t := by
    intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    refine div_le_of_le_mul₀ zero_le zero_le ?_
    rw [mul_comm t]
    gcongr
    exact Nat.le_of_lt_succ (List.mem_range.1 hj)
  have hL : TendstoInL2 P
      (fun n => eulerProd (fun s ω => β • X s ω x) (uniformPartition t (2 ^ n))) atTop
      (sepChaos hX β t x) := by
    simpa only [eulerProduct_eq_eulerProd] using (sepChaos_spec hX β t x).1
  refine tendsto_nhds_unique (hL.tendsto_matrixIntegral <| .of_forall fun n i j =>
    driver.memLp_eulerProd (hle _) i j ENNReal.ofNat_ne_top) ?_
  exact tendsto_const_nhds.congr fun n => (driver.integrable_eulerProd (hsort _) (hle _)).2.symm

/-- Proposition 4.3(ii): for every bounded Borel function `f` with bounded support,
`(M_t(f))_{t ≥ 0}` is a martingale (entrywise) with respect to `(𝓕_t)`,
`𝓕_t = σ(X_s(x) : s ≤ t, x ∈ ℝ^d)` augmented by the `P`-null sets, and
`E[M_t(f)] = (∫ f) Id`; for every jointly measurable version `E'`. -/
theorem martingale_sepM (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hE' : IsJointVersion hX β E') {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hfs : Bornology.IsBounded (Function.support f)) :
    (∀ i j, Martingale (fun t ω => sepM E' t f ω i j)
      (augmentedFiltration P X fun t => measurable_pi_iff.2 (hX.measurable t)) P) ∧
    ∀ t, matrixIntegral P (sepM E' t f) = (∫ x, f x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hf := Separable.sepMart_integrable_test hfm hfb hfs
  have hYm (t : ℝ≥0) (i j : Fin d) :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => f p.1 * E' t p.2 p.1 i j :=
    (hfm.comp measurable_fst).mul (Separable.sepMart_measurable_entry hE' t i j)
  have hYi (t : ℝ≥0) (i j : Fin d) :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × Ω => f p.1 * E' t p.2 p.1 i j)
        (volume.prod P) := by
    let C : ℝ := 1 + d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * t)
    have hmem := fun x => Separable.sepMart_memLp_entry hE' t x i j
    refine (integrable_prod_iff (hYm t i j).aestronglyMeasurable).2
      ⟨.of_forall fun x => ((hmem x).integrable one_le_two).const_mul (f x), ?_⟩
    refine (hf.norm.mul_const C).mono'
      (hYm t i j).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [norm_mul, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (integral_mono ((hmem x).integrable one_le_two).norm
      ((integrable_const 1).add (hmem x).integrable_sq) fun ω => ?_).trans ?_
    · rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_abs (E' t ω x i j), sq_nonneg (|E' t ω x i j| - 1),
        abs_nonneg (E' t ω x i j)]
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const 1) (hmem x).integrable_sq, integral_const,
        probReal_univ, one_smul]
      exact add_le_add_right
        (Separable.sepMart_integral_sq_le hd hS hΩ hne hk₀ hk₀1 hE' t x i j) 1
  refine ⟨fun i j => ?_, fun t => ?_⟩
  · refine Separable.sepMart_martingale_integral (μ := volume)
      (Y := fun x t ω => f x * E' t ω x i j) _ (fun _ => le_sup_right) (fun t => hYm t i j)
      (fun t => hYi t i j) (.of_forall fun x => ?_)
    exact (Separable.sepChaos_entry_martingale hX hk₀1 β x (Y := fun t ω => E' t ω x)
      (fun t => (hE'.1 t).comp measurable_prodMk_right) (fun t => hE'.2 t x) i j).smul (f x)
  · ext i j
    have hmean (x : EuclideanSpace ℝ (Fin d)) :
        ∫ ω, E' t ω x i j ∂P = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
      rw [← sepMart_mean_sepChaos hX hk₀1 β t x]
      exact integral_congr_ae ((hE'.2 t x).mono fun ω hω => by simp only [hω])
    change ∫ ω, (∫ x, f x * E' t ω x i j) ∂P = (∫ x, f x) * (1 : Matrix (Fin d) (Fin d) ℝ) i j
    rw [← integral_integral_swap (f := fun x ω => f x * E' t ω x i j) (hYi t i j)]
    simp only [integral_const_mul, hmean, integral_mul_const]

end MatrixChaos.Provider
