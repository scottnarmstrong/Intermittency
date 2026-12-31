module

public import MatrixChaos.Composition.Double.Limit.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import MatrixChaos.Composition.Double.Limit.Gaussian
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The driver of the double limit for the composition noise

For points `y_i`, stopping times `t_i` and a time scale `c = β²`, the driver of the proof of
Theorem 3.6(ii) (`sections/07-pf-composition.tex:71`) is `B_i(τ) = β (D W_{(τ/c) ∧ t_i}(y_i))ᵗ`. It
is a centred Gaussian process with independent increments and covariance density
`Σ_ij(ρ) = 1{ρ < c (t_i ∧ t_j)} K(e^{ρ/c} (y_i - y_j))`. Adapted from
`MatrixChaos/Separable/Double/Driver.lean`,.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*}

/-- The time-changed and stopped driver `B_i(τ) = β (D W_{(τ/c) ∧ t_i}(y_i))ᵗ`. -/
@[expose] noncomputable def nvDriver
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (β : ℝ) (c : ℝ≥0)
    (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) (τ : ℝ≥0) (ω : Ω) (i : Fin m) :
    Matrix (Fin d) (Fin d) ℝ :=
  β • nvJac W (y i) (min (τ / c) (t i)) ω

/-- The covariance density `1{ρ < c (t_i ∧ t_j)} K(e^{ρ/c} (y_i - y_j))`. -/
@[expose] noncomputable def nvSig (Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) (i j : Fin m) (ρ : ℝ)
    (k l k' l' : Fin d) : ℝ :=
  if ρ < (c : ℝ) * (min (t i) (t j) : ℝ≥0) then
    nvKer Q k l k' l' (Real.exp (ρ / c) • (y i - y j))
  else 0

/-- Time change `s = ρ/c` in the integrated kernel. -/
private theorem nvDouble_integral_ite {f : ℝ → ℝ} {c τ M : ℝ≥0} (hc : 0 < c) :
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
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

variable (β : ℝ) (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d))


theorem integral_nvDriver (hW : IsCompNoise P W Q) (τ : ℝ≥0) (i : Fin m) (k l : Fin d) :
    ∫ ω, nvDriver W β c t y τ ω i k l ∂P = 0 := by
  simp only [nvDriver, Matrix.smul_apply, smul_eq_mul, integral_const_mul,
    (hW.gaussian_nvJac_entries (y i)).2 (_, k, l), mul_zero]

theorem isGaussianProcess_nvDriver (hW : IsCompNoise P W Q) :
    IsGaussianProcess (nvDriver W β c t y) P := by
  classical
  have g := hW.gaussian_nvJac_joint y
  change IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ) (nvDriver W β c t y) P
  refine g.of_isGaussianProcess fun τ => ?_
  let I : Finset (ℝ≥0 × Fin m × Fin d × Fin d) :=
    Finset.univ.image fun q : Fin m × Fin d × Fin d => (min (τ / c) (t q.1), q)
  have hI (q : Fin m × Fin d × Fin d) : (min (τ / c) (t q.1), q) ∈ I :=
    Finset.mem_image_of_mem _ (Finset.mem_univ q)
  let L : (I → ℝ) →ₗ[ℝ] (Fin m → Fin d → Fin d → ℝ) :=
    { toFun := fun v i k l => β * v ⟨_, hI (i, k, l)⟩
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp [mul_left_comm] }
  exact ⟨I, LinearMap.toContinuousLinearMap L, fun ω => rfl⟩

private theorem nvDouble_memLp (hW : IsCompNoise P W Q) (τ : ℝ≥0) (i : Fin m) (k l : Fin d) :
    MemLp (fun ω => nvDriver W β c t y τ ω i k l) 2 P := by
  have g : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun τ ω i => Matrix.of.symm (nvDriver W β c t y τ ω i)) P :=
    isGaussianProcess_nvDriver β c t y hW
  exact ((((g.hasGaussianLaw_eval τ).eval i).eval k).eval l).memLp_two

private theorem nvDouble_moment (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q)
    (τ τ' : ℝ≥0) (i j : Fin m) (k l k' l' : Fin d) :
    ∫ ω, nvDriver W β c t y τ ω i k l * nvDriver W β c t y τ' ω j k' l' ∂P =
      β ^ 2 * ∫ r in (0 : ℝ)..(min (min τ τ' / c) (min (t i) (t j)) : ℝ≥0),
        nvKer Q k l k' l' (Real.exp r • (y i - y j)) := by
  have hdiv : min τ τ' / c = min (τ / c) (τ' / c) :=
    (show Monotone fun s : ℝ≥0 => s / c from fun _ _ h => by
      dsimp only; gcongr).map_min
  simp only [nvDriver, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm β,
    integral_const_mul, hW.integral_nvJac_mul_cross hQ, hdiv, min_min_min_comm, sq]

theorem integral_nvDriver_mul (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q) (hc : 0 < c)
    (hβ : β ^ 2 = c) (τ : ℝ≥0) (i j : Fin m) (k l k' l' : Fin d) :
    ∫ ω, nvDriver W β c t y τ ω i k l * nvDriver W β c t y τ ω j k' l' ∂P =
      ∫ ρ in (0 : ℝ)..τ, nvSig Q c t y i j ρ k l k' l' := by
  rw [nvDouble_moment β c t y hW hQ, min_self, hβ]
  unfold nvSig
  rw [nvDouble_integral_ite (f := fun s => nvKer Q k l k' l' (Real.exp s • (y i - y j))) hc]

private theorem nvDouble_gaussian_increments (hW : IsCompNoise P W Q) {n : ℕ}
    (u : Fin (n + 1) → ℝ≥0) :
    IsGaussianProcess (fun (q : (_ : Fin n) × (Fin m × Fin d × Fin d)) ω =>
      nvDriver W β c t y (u q.1.succ) ω q.2.1 q.2.2.1 q.2.2.2 -
        nvDriver W β c t y (u q.1.castSucc) ω q.2.1 q.2.2.1 q.2.2.2) P := by
  classical
  have g : IsGaussianProcess (E := Fin m → Fin d → Fin d → ℝ)
      (fun τ ω i => Matrix.of.symm (nvDriver W β c t y τ ω i)) P :=
    isGaussianProcess_nvDriver β c t y hW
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

private theorem nvDouble_covariance_increments (hW : IsCompNoise P W Q)
    (hQ : IsIsotropicDivFreeCov Q) {a b e f : ℝ≥0} (hab : a ≤ b) (hbe : b ≤ e) (hef : e ≤ f)
    (i j : Fin m) (k l k' l' : Fin d) :
    cov[fun ω => nvDriver W β c t y b ω i k l - nvDriver W β c t y a ω i k l,
      fun ω => nvDriver W β c t y f ω j k' l' - nvDriver W β c t y e ω j k' l'; P] = 0 := by
  have := hW.gaussian.isProbabilityMeasure
  have hcov (τ τ' : ℝ≥0) :
      cov[fun ω => nvDriver W β c t y τ ω i k l,
        fun ω => nvDriver W β c t y τ' ω j k' l'; P] =
      β ^ 2 * ∫ r in (0 : ℝ)..(min (min τ τ' / c) (min (t i) (t j)) : ℝ≥0),
        nvKer Q k l k' l' (Real.exp r • (y i - y j)) := by
    rw [covariance_eq_sub (nvDouble_memLp β c t y hW τ i k l)
      (nvDouble_memLp β c t y hW τ' j k' l'), integral_nvDriver β c t y hW,
      zero_mul, sub_zero]
    exact nvDouble_moment β c t y hW hQ τ τ' _ _ _ _ _ _
  rw [covariance_fun_sub_fun_sub (nvDouble_memLp β c t y hW b i k l)
    (nvDouble_memLp β c t y hW a i k l) (nvDouble_memLp β c t y hW f j k' l')
    (nvDouble_memLp β c t y hW e j k' l')]
  simp only [hcov, min_eq_left (hbe.trans hef), min_eq_left hbe,
    min_eq_left (hab.trans (hbe.trans hef)), min_eq_left (hab.trans hbe)]
  ring

theorem hasIndepIncrements_nvDriver (hW : IsCompNoise P W Q) (hQ : IsIsotropicDivFreeCov Q) :
    HasIndepIncrements (nvDriver W β c t y) P := by
  intro n u hu
  have hc (a b : Fin n) (hab : a < b) (p q : Fin m × Fin d × Fin d) :=
    nvDouble_covariance_increments β c t y hW hQ (hu (Fin.castSucc_le_succ a))
      (hu (show a.succ ≤ b.castSucc by exact_mod_cast (show a.val + 1 ≤ b.val from hab)))
      (hu (Fin.castSucc_le_succ b)) p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2
  have hind := IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (S := fun _ : Fin n => Fin m × Fin d × Fin d)
    (X := fun a p ω => nvDriver W β c t y (u a.succ) ω p.1 p.2.1 p.2.2 -
      nvDriver W β c t y (u a.castSucc) ω p.1 p.2.1 p.2.2)
    (nvDouble_gaussian_increments β c t y hW u)
    (fun a p => ((nvDouble_memLp β c t y hW (u a.succ) p.1 p.2.1 p.2.2).sub
      (nvDouble_memLp β c t y hW (u a.castSucc) p.1 p.2.1 p.2.2)).aemeasurable)
    (fun a b hab p q => (lt_or_gt_of_ne hab).elim (fun h => hc a b h p q)
      (fun h => (covariance_comm _ _).trans (hc b a h q p)))
  have key := hind.comp
    (fun _ (f : Fin m × Fin d × Fin d → ℝ) (i : Fin m) => Matrix.of fun k l => f (i, k, l))
    (fun _ => Measurable.of_eval fun i => Measurable.of_eval fun k =>
      Measurable.of_eval fun l => measurable_pi_apply (i, k, l))
  refine key.congr fun a => .of_forall fun ω => ?_
  funext i
  exact Matrix.ext fun k l => rfl

theorem measurable_nvSig (hQ : IsIsotropicDivFreeCov Q) (i j : Fin m) (k l k' l' : Fin d) :
    Measurable fun ρ => nvSig Q c t y i j ρ k l k' l' := by
  refine Measurable.ite measurableSet_Iio (Continuous.measurable ?_) measurable_const
  exact (hQ.continuous_nvKer k l k' l').comp
    ((Real.continuous_exp.comp (continuous_id.div_const _)).smul continuous_const)

theorem exists_abs_nvSig_le (hQ : IsIsotropicDivFreeCov Q) :
    ∃ C₀ : ℝ, ∀ (c : ℝ≥0) (t : Fin m → ℝ≥0) (y : Fin m → EuclideanSpace ℝ (Fin d)) i j ρ
      k l k' l', |nvSig Q c t y i j ρ k l k' l'| ≤ C₀ := by
  choose C hC using fun k l k' l' => hQ.bound_nvKer k l k' l'
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : Fin d × Fin d × Fin d × Fin d =>
    C p.1 p.2.1 p.2.2.1 p.2.2.2).bddAbove
  refine ⟨max K 0, fun c t y i j ρ k l k' l' => ?_⟩
  unfold nvSig
  split_ifs
  · exact ((hC k l k' l' _).trans (hK ⟨(k, l, k', l'), rfl⟩)).trans (le_max_left _ _)
  · rw [abs_zero]
    exact le_max_right _ _

end MatrixChaos
