module

public import MatrixChaos.Common.Euler.L2.Energy
public import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Independence.Integration

/-! # Orthogonal sandwiches `A D C` with an independent centred middle factor

The energy of a sum of martingale differences `Aₖᵗ Dₖ Aₖ` is the sum of the energies; used for the
product rule of the Gram matrix (`sections/06-pf-brownian.tex:47`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open MatrixChaos.EulerL2
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P]

private theorem gram_measurable_entry (i j : Fin d) :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem gram_measurable_frobNorm :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M := by
  have h : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ (1 : ℝ) :=
    continuous_frobNorm_rpow zero_le_one
  simpa only [Real.rpow_one] using h.measurable

omit [IsFiniteMeasure P] in
/-- Products of matrix-valued functions measurable for a σ-algebra `m` are measurable for `m`. -/
theorem gram_measurable_mul {m : MeasurableSpace Ω} {A B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : Measurable[m] A) (hB : Measurable[m] B) : Measurable[m] fun ω => A ω * B ω := by
  refine @measurable_pi_iff _ _ _ m _ _ |>.2 fun i => @measurable_pi_iff _ _ _ m _ _ |>.2 fun j => ?_
  simp only [mul_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (@Measurable.comp _ _ _ m _ _ _ _ (gram_measurable_entry i k) hA).mul
      (@Measurable.comp _ _ _ m _ _ _ _ (gram_measurable_entry k j) hB)

omit [IsFiniteMeasure P] in
/-- A measurable matrix with integrable squared Frobenius norm has entries in `L²`. -/
theorem gram_memLp_entries {X : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : Measurable X)
    (hi : Integrable (fun ω => frobNorm (X ω) ^ 2) P) (i j : Fin d) :
    MemLp (fun ω => X ω i j) 2 P := by
  refine (memLp_two_iff_integrable_sq (gram_measurable_entry i j |>.comp hX).aestronglyMeasurable).2 ?_
  refine hi.mono' ((gram_measurable_entry i j |>.comp hX).pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_frobNorm _ _ _) 2

omit [IsFiniteMeasure P] in
/-- Scalar multiples scale the energy by the square. -/
theorem gram_energy_smul (c : ℝ) (X : Ω → Matrix (Fin d) (Fin d) ℝ) :
    energy P (fun ω => c • X ω) = c ^ 2 * energy P X := by
  simp only [energy, frobNorm_smul_eq, mul_pow, sq_abs]
  exact integral_const_mul _ _

/-- A sum of updates, each orthogonal to the partial sum before it, has the sum of the energies. -/
theorem gram_energy_sum_orth {X : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {T : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {N : ℕ} (hX : ∀ n < N, ∀ i j, MemLp (fun ω => X n ω i j) 2 P)
    (hT0 : T 0 =ᵐ[P] fun _ => 0) (hT : ∀ n < N, T (n + 1) =ᵐ[P] fun ω => T n ω + X n ω)
    (horth : ∀ n < N, (∀ i j, MemLp (fun ω => T n ω i j) 2 P) →
      ∀ i j, ∫ ω, T n ω i j * X n ω i j ∂P = 0) :
    (∀ i j, MemLp (fun ω => T N ω i j) 2 P) ∧
      energy P (T N) = ∑ n ∈ Finset.range N, energy P (X n) := by
  suffices h : ∀ n ≤ N, (∀ i j, MemLp (fun ω => T n ω i j) 2 P) ∧
      energy P (T n) = ∑ k ∈ Finset.range n, energy P (X k) from h N le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    have h0 : ∀ i j, MemLp (fun ω => T 0 ω i j) 2 P := fun i j =>
      (memLp_congr_ae (hT0.mono fun ω (hω : T 0 ω = 0) =>
        (by rw [hω]; rfl : T 0 ω i j = (fun _ => (0 : ℝ)) ω))).2 (memLp_const (0 : ℝ))
    refine ⟨h0, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, energy]
    have h00 : (fun ω => frobNorm (T 0 ω) ^ 2) =ᵐ[P] fun _ => (0 : ℝ) :=
      hT0.mono fun ω (hω : T 0 ω = 0) => by simp [hω, frobNorm, frob]
    rw [integral_congr_ae h00]
    simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (n.le_succ.trans hn)
    have hXn := hX n (Nat.lt_of_succ_le hn)
    have hmem : ∀ i j, MemLp (fun ω => T (n + 1) ω i j) 2 P := fun i j =>
      (memLp_congr_ae ((hT n (Nat.lt_of_succ_le hn)).mono
        fun ω (hω : T (n + 1) ω = T n ω + X n ω) =>
          (by rw [hω]; rfl : T (n + 1) ω i j = (fun ω => T n ω i j + X n ω i j) ω))).2
        ((h1 i j).add (hXn i j))
    refine ⟨hmem, ?_⟩
    have he : energy P (T (n + 1)) = energy P (fun ω => T n ω + X n ω) := by
      simp only [energy]
      exact integral_congr_ae ((hT n (Nat.lt_of_succ_le hn)).mono
        fun ω (hω : T (n + 1) ω = T n ω + X n ω) => by simp only [hω])
    rw [he, energy_add_of_orthogonal h1 hXn (horth n (Nat.lt_of_succ_le hn) h1), h2,
      Finset.sum_range_succ]


section Sandwich

variable {A C D : Ω → Matrix (Fin d) (Fin d) ℝ}

omit [IsFiniteMeasure P] in
private theorem gram_integrable_prod_sq (h𝒢 : 𝒢 ≤ mΩ) (hA : Measurable[𝒢] A) (hC : Measurable[𝒢] C)
    (hA4 : Integrable (fun ω => frobNorm (A ω) ^ 4) P) (hC4 : Integrable (fun ω => frobNorm (C ω) ^ 4) P) :
    Integrable (fun ω => frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2) P := by
  refine ((hA4.add hC4).div_const 2).mono'
    ((((gram_measurable_frobNorm.comp (hA.mono h𝒢 le_rfl)).pow_const 2).mul
      ((gram_measurable_frobNorm.comp (hC.mono h𝒢 le_rfl)).pow_const 2)).aestronglyMeasurable)
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (frobNorm (A ω) ^ 2 - frobNorm (C ω) ^ 2)]

omit [IsFiniteMeasure P] in
/-- Energy of a sandwich `A D C` with `D` independent of `(A, C)`. -/
theorem gram_sandwich_energy_le [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) (hA : Measurable[𝒢] A)
    (hC : Measurable[𝒢] C) (hD : Measurable D) (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 P)
    (hA4 : Integrable (fun ω => frobNorm (A ω) ^ 4) P) (hC4 : Integrable (fun ω => frobNorm (C ω) ^ 4) P)
    (hD2 : Integrable (fun ω => frobNorm (D ω) ^ 2) P) :
    Integrable (fun ω => frobNorm (A ω * D ω * C ω) ^ 2) P ∧
      ∫ ω, frobNorm (A ω * D ω * C ω) ^ 2 ∂P ≤
        ((∫ ω, frobNorm (A ω) ^ 4 ∂P + ∫ ω, frobNorm (C ω) ^ 4 ∂P) / 2) *
          ∫ ω, frobNorm (D ω) ^ 2 ∂P := by
  have hAC := gram_integrable_prod_sq h𝒢 hA hC hA4 hC4
  have hf : Measurable[𝒢] fun ω => frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2 :=
    ((gram_measurable_frobNorm.comp hA).pow_const 2).mul ((gram_measurable_frobNorm.comp hC).pow_const 2)
  have hg : Measurable fun ω => frobNorm (D ω) ^ 2 := (gram_measurable_frobNorm.comp hD).pow_const 2
  have hi : IndepFun (fun ω => frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2)
      (fun ω => frobNorm (D ω) ^ 2) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind.symm hf.comap_le)
      (((gram_measurable_frobNorm.pow_const 2).comp (comap_measurable D)).comap_le)
  have hprod := hi.integrable_mul hAC hD2
  have hle (ω : Ω) : frobNorm (A ω * D ω * C ω) ^ 2 ≤
      (frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2) * frobNorm (D ω) ^ 2 := by
    have h1 := frobNorm_mul_le (A ω * D ω) (C ω)
    have h2 := frobNorm_mul_le (A ω) (D ω)
    have h3 : frobNorm (A ω * D ω * C ω) ≤ frobNorm (A ω) * frobNorm (D ω) * frobNorm (C ω) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg _))
    calc _ ≤ (frobNorm (A ω) * frobNorm (D ω) * frobNorm (C ω)) ^ 2 :=
          pow_le_pow_left₀ (frobNorm_nonneg _) h3 2
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun ω => frobNorm (A ω * D ω * C ω) ^ 2) P := by
    have hA' := hA.mono h𝒢 le_rfl
    have hC' := hC.mono h𝒢 le_rfl
    have : Measurable fun ω => A ω * D ω * C ω :=
      gram_measurable_mul (gram_measurable_mul hA' hD) hC'
    exact ((gram_measurable_frobNorm.comp this).pow_const 2).aestronglyMeasurable
  refine ⟨hprod.mono' hmeas (.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle ω
  · calc _ ≤ ∫ ω, (frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2) * frobNorm (D ω) ^ 2 ∂P :=
          integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) hprod (.of_forall hle)
      _ = (∫ ω, frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2 ∂P) * ∫ ω, frobNorm (D ω) ^ 2 ∂P :=
          hi.integral_fun_mul_eq_mul_integral hAC.aestronglyMeasurable hD2.aestronglyMeasurable
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun ω => sq_nonneg _)
          have := integral_mono hAC ((hA4.add hC4).div_const 2) fun ω => by
            simp only [Pi.add_apply]
            nlinarith [sq_nonneg (frobNorm (A ω) ^ 2 - frobNorm (C ω) ^ 2)]
          refine this.trans_eq ?_
          rw [integral_div, integral_add' hA4 hC4]

/-- An independent centred middle factor makes the sandwich orthogonal to the past. -/
theorem gram_sandwich_orth [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {Z : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hZ : Measurable[𝒢] Z) (hA : Measurable[𝒢] A) (hC : Measurable[𝒢] C)
    (hind : Indep (MeasurableSpace.comap D inferInstance) 𝒢 P)
    (hA4 : Integrable (fun ω => frobNorm (A ω) ^ 4) P) (hC4 : Integrable (fun ω => frobNorm (C ω) ^ 4) P)
    (hZ2 : ∀ i j, MemLp (fun ω => Z ω i j) 2 P) (hD2 : ∀ i j, MemLp (fun ω => D ω i j) 2 P)
    (hD0 : ∀ i j, ∫ ω, D ω i j ∂P = 0) (i j : Fin d) :
    ∫ ω, Z ω i j * (A ω * D ω * C ω) i j ∂P = 0 := by
  have hAC := gram_integrable_prod_sq h𝒢 hA hC hA4 hC4
  let f (p : Fin d × Fin d) (ω : Ω) : ℝ := Z ω i j * A ω i p.1 * C ω p.2 j
  have hfm (p : Fin d × Fin d) : Measurable[𝒢] (f p) :=
    (((gram_measurable_entry i j).comp hZ).mul ((gram_measurable_entry i p.1).comp hA)).mul
      ((gram_measurable_entry p.2 j).comp hC)
  have hfi (p : Fin d × Fin d) : Integrable (f p) P := by
    refine (((hZ2 i j).integrable_sq).add hAC).mono'
      ((hfm p).mono h𝒢 le_rfl).aestronglyMeasurable (.of_forall fun ω => ?_)
    have hAa := abs_apply_le_frobNorm (A ω) i p.1
    have hCc := abs_apply_le_frobNorm (C ω) p.2 j
    have h1 : (A ω i p.1 * C ω p.2 j) ^ 2 ≤ frobNorm (A ω) ^ 2 * frobNorm (C ω) ^ 2 := by
      rw [mul_pow, ← sq_abs (A ω i p.1), ← sq_abs (C ω p.2 j)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hAa 2) (pow_le_pow_left₀ (abs_nonneg _) hCc 2)
        (sq_nonneg _) (sq_nonneg _)
    simp only [f, Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (Z ω i j - A ω i p.1 * C ω p.2 j), sq_abs (Z ω i j * A ω i p.1 * C ω p.2 j),
      abs_mul_abs_self (Z ω i j * A ω i p.1 * C ω p.2 j)]
  have hind' (p : Fin d × Fin d) : IndepFun (fun ω => D ω p.1 p.2) (f p) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hind
      (((gram_measurable_entry p.1 p.2).comp (comap_measurable D)).comap_le)) (hfm p).comap_le
  have heq (ω : Ω) : Z ω i j * (A ω * D ω * C ω) i j = ∑ p : Fin d × Fin d, D ω p.1 p.2 * f p ω := by
    simp only [mul_apply, f, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [heq]
  rw [integral_finsetSum (f := fun p ω => D ω p.1 p.2 * f p ω) Finset.univ
    fun p _ => (hind' p).integrable_mul ((hD2 p.1 p.2).integrable one_le_two) (hfi p)]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [(hind' p).integral_fun_mul_eq_mul_integral (hD2 p.1 p.2).aestronglyMeasurable
    (hfi p).aestronglyMeasurable, hD0, zero_mul]

end Sandwich

end MatrixChaos
