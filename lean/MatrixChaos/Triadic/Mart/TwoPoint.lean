module

public import MatrixChaos.Triadic.Mart.Field
public import MatrixChaos.Triadic.Mart.Correlation
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp

/-! # Two-point expectation of the finite triadic product -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

private theorem holderTriple_four : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩

private theorem matrixIntegral_sandwich [IsFiniteMeasure P] {A B C : Ω → Mat d} {b : ℝ}
    (hi : IndepFun (fun ω => (A ω, C ω)) B P)
    (hA : ∀ i j, MemLp (fun ω => A ω i j) 4 P)
    (hB : ∀ i j, MemLp (fun ω => B ω i j) 2 P)
    (hC : ∀ i j, MemLp (fun ω => C ω i j) 4 P)
    (hb : matrixIntegral P B = b • (1 : Mat d)) :
    matrixIntegral P (fun ω => A ω * B ω * (C ω)ᵀ) =
      b • matrixIntegral P (fun ω => A ω * (C ω)ᵀ) := by
  ext i j
  have := holderTriple_four
  let g (a e : Fin d) := fun ω => A ω i a * C ω j e
  have hL a e : MemLp (g a e) 2 P := (hA i a).fun_mul (hC j e)
  have hI a e : Integrable (fun ω => g a e ω * B ω a e) P :=
    (hL a e).integrable_mul (hB a e)
  have hE (a e : Fin d) : (∫ ω, g a e ω * B ω a e ∂P) =
      b * (1 : Mat d) a e * ∫ ω, g a e ω ∂P := by
    have hg : Measurable (fun p : Mat d × Mat d => p.1 i a * p.2 j e) :=
      (measurable_fst.eval_matrix (i := i) (j := a)).mul (measurable_snd.eval_matrix (i := j) (j := e))
    have h := (hi.comp hg (measurable_id.eval_matrix (i := a) (j := e))).integral_fun_mul_eq_mul_integral
      (hL a e).aestronglyMeasurable (hB a e).aestronglyMeasurable
    have he := congrFun (congrFun hb a) e
    change (∫ ω, B ω a e ∂P) = b * (1 : Mat d) a e at he
    change (∫ ω, g a e ω * B ω a e ∂P) = (∫ ω, g a e ω ∂P) * ∫ ω, B ω a e ∂P at h
    rw [h, he, mul_comm]
  change (∫ ω, (A ω * B ω * (C ω)ᵀ) i j ∂P) =
    b * ∫ ω, (A ω * (C ω)ᵀ) i j ∂P
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp_rw [show ∀ ω a e, A ω i a * B ω a e * C ω j e = g a e ω * B ω a e from fun ω a e => by
    dsimp only [g]; ring]
  rw [integral_finsetSum _ (fun e _ => integrable_finsetSum _ fun a _ => hI a e),
    integral_finsetSum _ (fun a _ => (hL a a).integrable one_le_two), Finset.mul_sum]
  have hsum (e : Fin d) : (∫ ω, ∑ a, g a e ω * B ω a e ∂P) = b * ∫ ω, g e e ω ∂P := by
    rw [integral_finsetSum _ (fun a _ => hI a e)]
    simp_rw [hE]
    rw [Finset.sum_eq_single e (fun a _ ha => by rw [Matrix.one_apply_ne ha, mul_zero, zero_mul])
      (fun he => (he (Finset.mem_univ _)).elim), Matrix.one_apply_eq, mul_one]
  simp_rw [hsum]

/-- At each finite depth the two-point expectation is the product of the correlation factors. -/
theorem matrixIntegral_triadicE_pair [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (fun ω => triadicE P X β n ω x * (triadicE P X β n ω y)ᵀ) =
      (∏ k ∈ Finset.range (n + 1), triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0)) •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have := holderTriple_four
  let m := mBeta P X β
  let t (k : ℕ) := triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • (x - y)) / k₀ 0)
  let A (k : ℕ) (ω : Ω) := exp (β • X k ω x)
  let C (k : ℕ) (ω : Ω) := exp (β • X k ω y)
  let B (k : ℕ) (ω : Ω) := triadicE P X β k ω x * (triadicE P X β k ω y)ᵀ
  let D (k : ℕ) (ω : Ω) := A k ω * (C k ω)ᵀ
  have hs (r : ℝ) (Z : Ω → Mat d) :
      matrixIntegral P (fun ω => r • Z ω) = r • matrixIntegral P Z := by
    ext i j
    exact integral_const_mul r _
  have hind (k : ℕ) : IndepFun (fun ω => (A (k + 1) ω, C (k + 1) ω)) (B k) P := by
    have : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have e : Measurable (fun M : Mat d => exp (β • M)) :=
      (continuous_matrixExp.comp (continuous_id.const_smul β)).measurable
    let F := fieldFiltration P X hXm
    have hpt (z : EuclideanSpace ℝ (Fin d)) :
        Measurable[F k] (fun ω => triadicE P X β k ω z) :=
      (measurable_triadicE_past k z).mono le_sup_left le_rfl
    have hB : Measurable[F k] (B k) :=
      (continuous_mul.measurable.comp ((hpt x).prodMk (continuous_id.matrix_transpose.measurable.comp (hpt y))))
    have hAC (z : EuclideanSpace ℝ (Fin d)) :
        Measurable[MeasurableSpace.comap (X (k + 1)) inferInstance] (fun ω => exp (β • X (k + 1) ω z)) :=
      e.comp ((measurable_pi_apply z).comp (comap_measurable (X (k + 1))))
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
      (indep_next_fieldFiltration hX hXm k) ((hAC x).prodMk (hAC y)).comap_le) hB.comap_le
  have hmean k : matrixIntegral P (D k) = (m ^ 2 * t k) • (1 : Mat d) :=
    matrixIntegral_triadicNoise_exp_pair hd hX ((measurable_pi_apply 0).comp (hXm 0)) hk hm k x y
  have hsc r : m⁻¹ * m⁻¹ * (m ^ 2 * r) = r := by
    have hm' : m ≠ 0 := hm
    field_simp
  change matrixIntegral P (B n) = (∏ k ∈ Finset.range (n + 1), t k) • (1 : Mat d)
  induction n with
  | zero =>
    simp_rw [B, triadicE_zero, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    change matrixIntegral P (fun ω => (m⁻¹ * m⁻¹) • D 0 ω) = _
    rw [hs, hmean, smul_smul, hsc, Finset.prod_range_one]
  | succ n ih =>
    have he (ω : Ω) : B (n + 1) ω = (m⁻¹ * m⁻¹) • (A (n + 1) ω * B n ω * (C (n + 1) ω)ᵀ) := by
      simp only [B, A, C, m, triadicE_succ hm, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [show B (n + 1) = _ from funext he, hs, matrixIntegral_sandwich (hind n)
      (fun i j => memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX (n + 1) x) β i j (by norm_num))
      (fun i j => by
        simp only [B, Matrix.mul_apply, Matrix.transpose_apply]
        exact memLp_finsetSum _ fun k _ =>
          (memLp_triadicE_section hX hm n x i k (p := 4) (by norm_num)).fun_mul
            (memLp_triadicE_section hX hm n y j k (p := 4) (by norm_num)))
      (fun i j => memLp_gaussianExp_entry (hasGaussianLaw_triadicNoise_eval hX (n + 1) y) β i j (by norm_num))
      ih]
    change (m⁻¹ * m⁻¹) • ((∏ k ∈ Finset.range (n + 1), t k) • matrixIntegral P (D (n + 1))) = _
    rw [hmean]
    simp only [smul_smul]
    congr 1
    conv_rhs => rw [Finset.prod_range_succ]
    field_simp [show m ≠ 0 from hm]

end MatrixChaos.Triadic
