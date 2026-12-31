module

public import MatrixChaos.Triadic.Mart.Product
public import MatrixChaos.Frozen.Defs.matrixIntegral
import MatrixChaos.Triadic.Mart.Mean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Tactic.FieldSimp

/-! # Moments and martingale identities of the pointwise triadic products -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

private theorem measurable_entry (i j : Fin d) : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Joint measurability of each limiting-scale approximant. -/
theorem measurable_triadicE (hXm : ∀ k, Measurable (Function.uncurry (X k))) (n : ℕ) :
    Measurable (Function.uncurry (triadicE P X β n)) :=
  measurable_triadicE_from_factors Prod.fst Prod.snd n fun k _ => hXm k

/-- Each spatial section of the finite product has all finite moments. -/
theorem memLp_triadicE_section [IsProbabilityMeasure P] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hm : mBeta P X β ≠ 0) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω => triadicE P X β n ω x i j) p P :=
  memLp_triadicE_from_factors id (fun _ => x) hm
    (fun k a b _ hq => memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX k x) β a b hq)
    n i j hp

/-- Under any finite spatial measure, the finite product has joint finite moments. -/
theorem memLp_triadicE_joint [IsProbabilityMeasure P] {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hX : IsTriadicNoise P X σS2 σΩ2 k₀)
    (hXm : ∀ k, Measurable (Function.uncurry (X k))) (hm : mBeta P X β ≠ 0)
    (n : ℕ) (i j : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun a : Ω × EuclideanSpace ℝ (Fin d) => triadicE P X β n a.1 a.2 i j) p (P.prod μ) := by
  apply memLp_triadicE_from_factors Prod.fst Prod.snd hm _ n i j hp
  intro k a b q hq
  let g := fun M : Matrix (Fin d) (Fin d) ℝ => exp (β • M) a b
  have hg : Measurable g :=
    (measurable_entry a b).comp (continuous_matrixExp.measurable.comp (measurable_id.const_smul β))
  have hmf : Measurable (fun v : Ω × EuclideanSpace ℝ (Fin d) => g (X k v.1 v.2)) :=
    hg.comp (hXm k)
  by_cases hq0 : q = 0
  · subst q
    exact memLp_zero_iff_aestronglyMeasurable.2 hmf.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmf.aestronglyMeasurable hq0 hq).1
  let φ := fun M => ‖g M‖ ^ q.toReal
  have hφ : Measurable φ := hg.norm.pow_const _
  refine (integrable_prod_iff' (hφ.comp (hXm k)).aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      (memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX k x) β a b hq).integrable_norm_rpow hq0 hq
  · have he (x : EuclideanSpace ℝ (Fin d)) :
        (∫ ω, ‖φ (X k ω x)‖ ∂P) = ∫ ω, ‖φ (X 0 ω 0)‖ ∂P :=
      ((identDistrib_triadicNoise_eval hX k x).comp hφ.norm).integral_eq
    change Integrable (fun x => ∫ ω, ‖φ (X k ω x)‖ ∂P) μ
    simp_rw [he]
    exact integrable_const _

/-- The entries of the pointwise normalized triadic product are martingales. -/
theorem martingale_triadicE_section [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k))
    (hm : mBeta P X β ≠ 0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Martingale (fun n ω => triadicE P X β n ω x i j) (fieldFiltration P X hXm) P := by
  let F := fieldFiltration P X hXm
  have had (n : ℕ) (a b : Fin d) :
      StronglyMeasurable[F n] (fun ω => triadicE P X β n ω x a b) := by
    have hle : (⨆ k ≤ n, MeasurableSpace.comap (X k) inferInstance) ≤ F n := le_sup_left
    exact ((measurable_entry a b).comp
      ((measurable_triadicE_past (P := P) (X := X) (β := β) n x).mono hle le_rfl)).stronglyMeasurable
  refine martingale_nat (fun n => had n i j) (fun n =>
    (memLp_triadicE_section hX hm n x i j ENNReal.one_ne_top).integrable le_rfl) fun n => ?_
  symm
  let g (k : Fin d) := fun ω => exp (β • X (n + 1) ω x) i k
  let u (k : Fin d) := fun ω => triadicE P X β n ω x k j
  have hL (k : Fin d) : MemLp (g k) 2 P :=
    memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX (n + 1) x) β i k (by norm_num)
  have hc : ∀ k, Integrable (g k * u k) P := fun k =>
    (hL k).integrable_mul (memLp_triadicE_section hX hm n x k j (p := 2) (by norm_num))
  have hmean (k : Fin d) : (∫ ω, g k ω ∂P) =
      mBeta P X β * (1 : Matrix (Fin d) (Fin d) ℝ) i k :=
    congrFun (congrFun (matrixIntegral_triadicNoise_exp hd hX β (n + 1) x) i) k
  have hterm (k : Fin d) : P[g k * u k | F n] =ᵐ[P]
      fun ω => mBeta P X β * (1 : Matrix (Fin d) (Fin d) ℝ) i k * u k ω := by
    let m := MeasurableSpace.comap (X (n + 1)) inferInstance
    have hg : StronglyMeasurable[m] (g k) :=
      ((measurable_entry i k).comp (continuous_matrixExp.measurable.comp
        (((measurable_pi_apply x).comp (comap_measurable (X (n + 1)))).const_smul β))).stronglyMeasurable
    have he := condExp_indep_eq (μ := P) ((hXm (n + 1)).comap_le) (F.le n) hg
      (indep_next_fieldFiltration hX hXm n)
    exact (condExp_mul_of_stronglyMeasurable_right (had n k j) (hc k)
      ((hL k).integrable one_le_two)).trans <|
        he.mono fun ω hω => by simp only [Pi.mul_apply, hω, hmean, u]
  have hsucc : (fun ω => triadicE P X β (n + 1) ω x i j) =
      (mBeta P X β)⁻¹ • (∑ k, g k * u k) := by
    funext ω
    simp only [triadicE_succ hm, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, g, u]
  rw [hsucc]
  refine (condExp_smul _ _ (F n)).trans ?_
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun k _ => hc k) (F n), ae_all_iff.2 hterm] with ω hs ht
  simp only [Pi.smul_apply, smul_eq_mul, hs, Finset.sum_apply, ht, mul_assoc, ← Finset.mul_sum,
    inv_mul_cancel_left₀ hm]
  change ((1 : Matrix (Fin d) (Fin d) ℝ) * triadicE P X β n ω x) i j = _
  rw [one_mul]

/-- At every scale the pointwise triadic product has mean the identity. -/
theorem matrixIntegral_triadicE [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k))
    (hm : mBeta P X β ≠ 0) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (fun ω => triadicE P X β n ω x) = 1 := by
  ext i j
  have h := (martingale_triadicE_section hd hX hXm hm x i j).condExp_ae_eq (Nat.zero_le n)
  change (∫ ω, triadicE P X β n ω x i j ∂P) = _
  rw [← integral_condExp ((fieldFiltration P X hXm).le 0)]
  rw [integral_congr_ae h]
  simp only [triadicE_zero, Matrix.smul_apply, smul_eq_mul, integral_const_mul]
  have he := congrFun (congrFun (matrixIntegral_triadicNoise_exp hd hX β 0 x) i) j
  change (∫ ω, exp (β • X 0 ω x) i j ∂P) = mBeta P X β * (1 : Matrix (Fin d) (Fin d) ℝ) i j at he
  rw [he, inv_mul_cancel_left₀ hm]

end MatrixChaos.Triadic
