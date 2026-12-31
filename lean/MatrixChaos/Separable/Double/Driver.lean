module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.chat
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import MatrixChaos.Brownian.Api.Separable
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The driver of the double limit

For points `y_i`, stopping times `t_i` and a time scale `c`, the driver of the proof of
Theorem 4.7 (`sections/08-pf-separable.tex:51`) is
`B_i(τ) = β X_{(τ/c) ∧ t_i}(y_i)`. When `β² = c` it is a continuous centred Gaussian process
with independent increments and covariance density
`Σ_ij(ρ) = 1{ρ < c (t_i ∧ t_j)} k₀(e^{ρ/c} (y_i - y_j)) 𝖢`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Separable

variable {d m : ℕ} {Ω : Type*}

/-- The time-changed and stopped noise `B_i(τ) = β X_{(τ/c) ∧ t_i}(y_i)`. -/
@[expose] noncomputable def doubleDriver
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (β : ℝ) (c : ℝ≥0)
    (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) (τ : ℝ≥0) (ω : Ω) (i : Fin m) :
    Matrix (Fin d) (Fin d) ℝ :=
  β • X (min (τ / c) (t i)) ω (y i)

/-- The covariance density `1{ρ < c (t_i ∧ t_j)} k₀(e^{ρ/c} (y_i - y_j)) 𝖢`. -/
@[expose] noncomputable def doubleSig (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σS2 σΩ2 : ℝ)
    (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin m) (ρ : ℝ)
    (k l k' l' : Fin d) : ℝ :=
  if ρ < (c : ℝ) * (min (t i) (t j) : ℝ≥0) then
    k₀ (Real.exp (ρ / c) • (y i - y j)) * isoTensor d σS2 σΩ2 k l k' l'
  else 0

/-- Time change `s = ρ/c` in the integrated kernel. -/
private theorem double_integral_ite {f : ℝ → ℝ} {c τ M : ℝ≥0} (hc : 0 < c) :
    ∫ ρ in (0 : ℝ)..τ, (if ρ < (c : ℝ) * M then f (ρ / c) else 0) =
      c * ∫ s in (0 : ℝ)..(min (τ / c) M : ℝ≥0), f s := by
  have hc' : (0 : ℝ) < c := hc
  have h0 : (0 : ℝ) ≤ min (τ : ℝ) (c * M) :=
    le_min τ.coe_nonneg (mul_nonneg c.coe_nonneg M.coe_nonneg)
  have hae : ∀ᵐ ρ ∂volume.restrict (Set.Ioc (0 : ℝ) τ),
      (if ρ < (c : ℝ) * M then f (ρ / c) else 0) =
        (Set.Iic ((c : ℝ) * M)).indicator (fun ρ => f (ρ / c)) ρ := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume ((c : ℝ) * M))] with ρ hρ
    simp only [Set.indicator_apply, Set.mem_Iic, le_iff_lt_or_eq, hρ, or_false]
  have hmin : min (τ : ℝ) (c * M) / c = (min (τ / c) M : ℝ≥0) := by
    have hm : Monotone fun s : ℝ => s / c := fun _ _ h => by
      dsimp only; gcongr
    rw [hm.map_min, mul_div_cancel_left₀ _ hc'.ne', NNReal.coe_min, NNReal.coe_div]
  rw [intervalIntegral.integral_of_le τ.coe_nonneg, integral_congr_ae hae,
    setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic,
    ← intervalIntegral.integral_of_le h0,
    intervalIntegral.integral_comp_div _ hc'.ne', zero_div, hmin, smul_eq_mul]

variable [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

variable (β : ℝ) (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d))

theorem measurable_doubleDriver (hX : IsSepNoise P X σS2 σΩ2 k₀) (τ : ℝ≥0) :
    Measurable (doubleDriver X β c t y τ) :=
  .of_eval fun i => (hX.measurable _ (y i)).const_smul β

theorem continuous_doubleDriver (hX : IsSepNoise P X σS2 σΩ2 k₀) (ω : Ω) :
    Continuous fun τ => doubleDriver X β c t y τ ω :=
  continuous_pi fun i => ((hX.continuous ω (y i)).comp
    ((continuous_id.div_const c).min continuous_const)).const_smul β

theorem doubleDriver_zero (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    ∀ᵐ ω ∂P, doubleDriver X β c t y 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun i => hX.zero_apply (y i)] with ω hω
  funext i
  simp [doubleDriver, hω]

theorem integral_doubleDriver (hX : IsSepNoise P X σS2 σΩ2 k₀) (τ : ℝ≥0) (i : Fin m)
    (k l : Fin d) : ∫ ω, doubleDriver X β c t y τ ω i k l ∂P = 0 := by
  simp only [doubleDriver, Matrix.smul_apply, smul_eq_mul, integral_const_mul, hX.centred,
    mul_zero]

theorem isGaussianProcess_doubleDriver (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    IsGaussianProcess (doubleDriver X β c t y) P := by
  classical
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X p.1 ω p.2) P := hX.gaussian
  change IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ) (doubleDriver X β c t y) P
  refine g.of_isGaussianProcess fun τ => ?_
  let I : Finset (ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
    Finset.univ.image fun i => (min (τ / c) (t i), y i)
  have hI (i : Fin m) : (min (τ / c) (t i), y i) ∈ I :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact ⟨I, ContinuousLinearMap.pi fun i => β • ContinuousLinearMap.proj ⟨_, hI i⟩,
    fun ω => rfl⟩

private theorem double_memLp (hX : IsSepNoise P X σS2 σΩ2 k₀) (τ : ℝ≥0) (i : Fin m)
    (k l : Fin d) : MemLp (fun ω => doubleDriver X β c t y τ ω i k l) 2 P := by
  have g : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun τ ω i => Matrix.of.symm (doubleDriver X β c t y τ ω i)) P :=
    isGaussianProcess_doubleDriver β c t y hX
  exact ((((g.hasGaussianLaw_eval τ).eval i).eval k).eval l).memLp_two

private theorem double_moment (hX : IsSepNoise P X σS2 σΩ2 k₀) (τ τ' : ℝ≥0) (i j : Fin m)
    (k l k' l' : Fin d) :
    ∫ ω, doubleDriver X β c t y τ ω i k l * doubleDriver X β c t y τ' ω j k' l' ∂P =
      β ^ 2 * (isoTensor d σS2 σΩ2 k l k' l' *
        kernelK k₀ (min (min τ τ' / c) (min (t i) (t j))) (y i) (y j)) := by
  have hdiv : min τ τ' / c = min (τ / c) (τ' / c) :=
    (show Monotone fun s : ℝ≥0 => s / c from fun _ _ h => by
      dsimp only; gcongr).map_min
  simp only [doubleDriver, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β,
    integral_const_mul, hX.cov, hdiv, min_min_min_comm, sq]

theorem integral_doubleDriver_mul (hX : IsSepNoise P X σS2 σΩ2 k₀) (hc : 0 < c)
    (hβ : β ^ 2 = c) (τ : ℝ≥0) (i j : Fin m) (k l k' l' : Fin d) :
    ∫ ω, doubleDriver X β c t y τ ω i k l * doubleDriver X β c t y τ ω j k' l' ∂P =
      ∫ ρ in (0 : ℝ)..τ, doubleSig k₀ σS2 σΩ2 c t y i j ρ k l k' l' := by
  rw [double_moment β c t y hX, min_self, hβ]
  unfold doubleSig kernelK
  rw [double_integral_ite (f := fun s =>
      k₀ (Real.exp s • (y i - y j)) * isoTensor d σS2 σΩ2 k l k' l') hc,
    intervalIntegral.integral_mul_const]
  ring

private theorem double_gaussian_increments (hX : IsSepNoise P X σS2 σΩ2 k₀) {n : ℕ}
    (u : Fin (n + 1) → ℝ≥0) :
    IsGaussianProcess (fun (q : (_ : Fin n) × (Fin m × Fin d × Fin d)) ω =>
      doubleDriver X β c t y (u q.1.succ) ω q.2.1 q.2.2.1 q.2.2.2 -
        doubleDriver X β c t y (u q.1.castSucc) ω q.2.1 q.2.2.1 q.2.2.2) P := by
  classical
  have g : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun τ ω i => Matrix.of.symm (doubleDriver X β c t y τ ω i)) P :=
    isGaussianProcess_doubleDriver β c t y hX
  refine g.of_isGaussianProcess fun q => ?_
  obtain ⟨a, i, k, l⟩ := q
  let I : Finset ℝ≥0 := {u a.succ, u a.castSucc}
  have h₁ : u a.succ ∈ I := Finset.mem_insert_self _ _
  have h₂ : u a.castSucc ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let E : (Fin m → Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin d → Fin d → ℝ) i))
  let F : (I → Fin m → Fin d → Fin d → ℝ) →L[ℝ] (Fin m → Fin d → Fin d → ℝ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Fin m → Fin d → Fin d → ℝ) ⟨_, h₁⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Fin m → Fin d → Fin d → ℝ) ⟨_, h₂⟩
  exact ⟨I, E.comp F, fun ω => rfl⟩

private theorem double_covariance_increments (hX : IsSepNoise P X σS2 σΩ2 k₀)
    {a b e f : ℝ≥0} (hab : a ≤ b) (hbe : b ≤ e) (hef : e ≤ f) (i j : Fin m)
    (k l k' l' : Fin d) :
    cov[fun ω => doubleDriver X β c t y b ω i k l - doubleDriver X β c t y a ω i k l,
      fun ω => doubleDriver X β c t y f ω j k' l' - doubleDriver X β c t y e ω j k' l'; P] =
        0 := by
  have := hX.gaussian.isProbabilityMeasure
  have hcov (τ τ' : ℝ≥0) :
      cov[fun ω => doubleDriver X β c t y τ ω i k l,
        fun ω => doubleDriver X β c t y τ' ω j k' l'; P] =
      β ^ 2 * (isoTensor d σS2 σΩ2 k l k' l' *
        kernelK k₀ (min (min τ τ' / c) (min (t i) (t j))) (y i) (y j)) := by
    rw [covariance_eq_sub (double_memLp β c t y hX τ i k l) (double_memLp β c t y hX τ' j k' l'),
      integral_doubleDriver β c t y hX, zero_mul, sub_zero]
    exact double_moment β c t y hX τ τ' _ _ _ _ _ _
  rw [covariance_fun_sub_fun_sub (double_memLp β c t y hX b i k l)
    (double_memLp β c t y hX a i k l) (double_memLp β c t y hX f j k' l')
    (double_memLp β c t y hX e j k' l')]
  simp only [hcov, min_eq_left (hbe.trans hef), min_eq_left hbe,
    min_eq_left (hab.trans (hbe.trans hef)), min_eq_left (hab.trans hbe)]
  ring

theorem hasIndepIncrements_doubleDriver (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    HasIndepIncrements (doubleDriver X β c t y) P := by
  intro n u hu
  have hc (a b : Fin n) (hab : a < b) (p q : Fin m × Fin d × Fin d) :=
    double_covariance_increments β c t y hX (hu (Fin.castSucc_le_succ a))
      (hu (show a.succ ≤ b.castSucc by exact_mod_cast (show a.val + 1 ≤ b.val from hab)))
      (hu (Fin.castSucc_le_succ b)) p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
  have hind := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (S := fun _ : Fin n => Fin m × Fin d × Fin d)
    (X := fun a p ω => doubleDriver X β c t y (u a.succ) ω p.1 p.2.1 p.2.2 -
      doubleDriver X β c t y (u a.castSucc) ω p.1 p.2.1 p.2.2)
    (double_gaussian_increments β c t y hX u)
    (fun a p => ((double_memLp β c t y hX (u a.succ) p.1 p.2.1 p.2.2).sub
      (double_memLp β c t y hX (u a.castSucc) p.1 p.2.1 p.2.2)).aemeasurable)
    (fun a b hab p q => (lt_or_gt_of_ne hab).elim (fun h => hc a b h p q)
      (fun h => (covariance_comm _ _).trans (hc b a h q p)))
  have key := hind.comp
    (fun _ (f : Fin m × Fin d × Fin d → ℝ) (i : Fin m) => Matrix.of fun k l => f (i, k, l))
    (fun _ => Measurable.of_eval fun i => Measurable.of_eval fun k =>
      Measurable.of_eval fun l => measurable_pi_apply (i, k, l))
  refine key.congr fun a => .of_forall fun ω => ?_
  funext i
  exact Matrix.ext fun k l => rfl

theorem measurable_doubleSig (hk : Continuous k₀) (i j : Fin m) (k l k' l' : Fin d) :
    Measurable fun ρ => doubleSig k₀ σS2 σΩ2 c t y i j ρ k l k' l' := by
  refine Measurable.ite measurableSet_Iio (Continuous.measurable ?_) measurable_const
  exact (hk.comp ((Real.continuous_exp.comp (continuous_id.div_const _)).smul
    continuous_const)).mul continuous_const

theorem exists_abs_doubleSig_le (hk : ∃ C, ∀ z, |k₀ z| ≤ C) (σS2 σΩ2 : ℝ) :
    ∃ C₀ : ℝ, ∀ (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) i j ρ
      k l k' l', |doubleSig k₀ σS2 σΩ2 c t y i j ρ k l k' l'| ≤ C₀ := by
  obtain ⟨C, hC⟩ := hk
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : Fin d × Fin d × Fin d × Fin d =>
    |isoTensor d σS2 σΩ2 p.1 p.2.1 p.2.2.1 p.2.2.2|).bddAbove
  refine ⟨max (C * K) 0, fun c t y i j ρ k l k' l' => ?_⟩
  unfold doubleSig
  split_ifs
  · rw [abs_mul]
    exact (mul_le_mul (hC _) (hK ⟨(k, l, k', l'), rfl⟩) (abs_nonneg _)
      ((abs_nonneg _).trans (hC 0))).trans (le_max_left _ _)
  · rw [abs_zero]
    exact le_max_right _ _

end MatrixChaos.Separable
