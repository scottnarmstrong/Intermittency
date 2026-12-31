module

public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
import QuenchedIntermittency.Ext.UpdB.OrderTilt.Entropy
import QuenchedIntermittency.Ext.UpdB.OrderTilt.LogMGF
import Mathlib.Probability.Moments.MGFAnalytic

/-! # The likelihood of the tilted law

Section 11, Step 6f (`12-order.tex:357–363`). Under the tilted law `P_K` the summands
`K X_k - Λ_r(K)` of the logarithm of the density are independent with mean `K Λ_r'(K) - Λ_r(K)`, and
the exponential moment of `τ` times a centred summand is at most `exp (C τ²)`. By Markov's
inequality the logarithm of the density exceeds its mean by `δ #I` with probability at most
`exp (-τ δ #I/2)`, `τ = min {1, δ/(2C)}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian
open QuenchedIntermittency.OrderTilt

namespace QuenchedIntermittency.OrderLowerBlock

/-- The exponential moments of a centred variable under its own exponential tilt. -/
theorem integral_exp_sub_mean_tilted_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {b : ℝ} (hs : IdentDistrib X (fun ω ↦ -X ω) μ μ)
    (hb : 0 < b) (h : psi2Norm X μ ≤ ENNReal.ofReal b) {K t : ℝ} (ht : 0 ≤ t) :
    let ν := μ.tilted fun ω ↦ K * X ω
    let a := ∫ ω, X ω ∂ν
    Integrable (fun ω ↦ Real.exp (t * (X ω - a))) ν ∧
      ∫ ω, Real.exp (t * (X ω - a)) ∂ν ≤ Real.exp (b ^ 2 * (1 + 4 * b ^ 2 * (|K| + t) ^ 2) * t ^ 2) := by
  intro ν a
  have hX := hs.aemeasurable_fst
  have hi (s : ℝ) := integrable_exp_mul_of_psi2Norm hX hb.le h s
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_tilted (hi K)
  have hac : ν ≪ μ := tilted_absolutelyContinuous _ _
  have hXν : AEMeasurable X ν := hX.mono_ac hac
  have hXi : Integrable X ν :=
    (integral_sq_tilted_le hs hb h hX hb h K).1.integrable one_le_two
  let Z (ω : Ω) := X ω - a
  have hZi (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * Z ω)) ν := by
    have h1 : Integrable (fun ω ↦ Real.exp (s * X ω)) ν := by
      refine (integrable_tilted_iff (hi K) (fun ω ↦ Real.exp (s * X ω))).2 ?_
      refine (hi (K + s)).congr (.of_forall fun ω ↦ ?_)
      simp only [smul_eq_mul]
      rw [← Real.exp_add]
      ring_nf
    refine (h1.mul_const (Real.exp (-(s * a)))).congr (.of_forall fun ω ↦ ?_)
    simp only [Z]
    rw [← Real.exp_add]
    ring_nf
  have hset : integrableExpSet Z ν = Set.univ := Set.eq_univ_of_forall hZi
  refine ⟨hZi t, ?_⟩
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  have hZ0 : ∫ ω, Z ω ∂ν = 0 := by
    simp only [Z]
    rw [integral_sub hXi (integrable_const a), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨u, hu, hcgf⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul (X := Z) (μ := ν) ht0 hZ0
    (by rw [hset, interior_univ]; exact Set.subset_univ _)
  have hvar : iteratedDeriv 2 (cgf Z ν) u ≤ b ^ 2 * (1 + 4 * b ^ 2 * (|K| + t) ^ 2) := by
    rw [← variance_tilted_mul (by rw [hset, interior_univ]; trivial)]
    have hZu : ν.tilted (fun ω ↦ u * Z ω) = μ.tilted fun ω ↦ (K + u) * X ω := by
      have h2 : ν.tilted (fun ω ↦ u * Z ω) = ν.tilted fun ω ↦ u * X ω := by
        have h3 : (fun ω ↦ u * Z ω) = fun ω ↦ u * X ω + -(u * a) := by
          funext ω; simp only [Z]; ring
        rw [h3]
        unfold Measure.tilted
        congr 1
        funext ω
        simp only [Real.exp_add, integral_mul_const]
        rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
      rw [h2, tilted_tilted (hi K)]
      congr 1
      funext ω
      simp only [Pi.add_apply]
      ring
    rw [hZu]
    obtain ⟨h4, h5⟩ := integral_sq_tilted_le hs hb h hX hb h (K + u)
    have : IsProbabilityMeasure (μ.tilted fun ω ↦ (K + u) * X ω) := isProbabilityMeasure_tilted (hi _)
    have h6 : Var[Z; μ.tilted fun ω ↦ (K + u) * X ω] ≤ ∫ ω, X ω ^ 2 ∂μ.tilted fun ω ↦ (K + u) * X ω := by
      rw [show Z = fun ω ↦ X ω - a from rfl, variance_sub_const h4.aestronglyMeasurable]
      exact variance_le_expectation_sq h4.aestronglyMeasurable
    refine h6.trans (h5.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)))
    have h7 : (K + u) ^ 2 ≤ (|K| + t) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
      rw [abs_of_pos hu.1]
      linarith only [hu.2]
    have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * b ^ 2 by positivity)
    linarith only [this]
  refine (Real.log_le_iff_le_exp (mgf_pos (hZi t))).1 (hcgf.le.trans ?_)
  have h8 := mul_le_mul_of_nonneg_right hvar (sq_nonneg t)
  have h9 : 0 ≤ b ^ 2 * (1 + 4 * b ^ 2 * (|K| + t) ^ 2) * t ^ 2 := by positivity
  linarith only [h8, h9]

/-- **The likelihood of the tilted law.** `Y_k = K X_k - Λ_r(K)` are the summands of the logarithm
of the density of `P_K` (`shellTilt_eq_withDensity`). The constant depends only on `d`, `c*` and the
bound `K₁` for `K`. -/
theorem exists_tilt_likelihood (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (K₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ), ∀ K ∈ Set.Icc 0 K₁,
      let Q := shellTilt M cstar r x₀ I K
      let L := cgf (truncatedStrain (d := d) cstar r) (ShellField.zeroShellLaw M.P).toMeasure
      let Y (k : ℤ) (ω : ℤ → ShellField d) := K * shellStrain cstar M.gamma r x₀ k (ω k) - L K
      let a := K * deriv L K - L K
      iIndepFun Y Q ∧
      (∀ k ∈ I, Integrable (Y k) Q ∧ ∫ ω, Y k ω ∂Q = a ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        Integrable (fun ω ↦ Real.exp (τ * (Y k ω - a))) Q ∧
          ∫ ω, Real.exp (τ * (Y k ω - a)) ∂Q ≤ Real.exp (C * τ ^ 2)) ∧
      ∀ δ : ℝ, 0 < δ → Q.real {ω | (a + δ) * I.card < ∑ k ∈ I, Y k ω} ≤
        Real.exp (-(min 1 (δ / (2 * C)) * δ / 2 * I.card)) := by
  obtain ⟨b, hb, hlaw⟩ := exists_shellStrain_law d cstar hcstar
  let C := b ^ 2 * (1 + 4 * b ^ 2 * (2 * |K₁|) ^ 2) * K₁ ^ 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro M γ hM r x₀ I K hK Q L Y a
  obtain ⟨hprob, hind, hmarg, -⟩ := shellTilt_spec cstar hcstar M hM r x₀ I K
  have hK₁ : K ≤ |K₁| := hK.2.trans (le_abs_self _)
  have hp (k : ℤ) : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hX (k : ℤ) := measurable_shellStrain (d := d) cstar M.gamma r x₀ k
  have hYm (k : ℤ) : Measurable (Y k) := (((hX k).comp (hp k)).const_mul K).sub_const _
  have hYind : iIndepFun Y Q :=
    hind.comp (fun k j ↦ K * shellStrain cstar M.gamma r x₀ k j - L K)
      fun k ↦ ((hX k).const_mul K).sub_const _
  have hone (k : ℤ) (hk : k ∈ I) : Integrable (Y k) Q ∧ ∫ ω, Y k ω ∂Q = a ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) 1, Integrable (fun ω ↦ Real.exp (τ * (Y k ω - a))) Q ∧
        ∫ ω, Real.exp (τ * (Y k ω - a)) ∂Q ≤ Real.exp (C * τ ^ 2) := by
    obtain ⟨hpsi, hsym, hcgf⟩ := hlaw M γ hM r x₀ k
    set X := shellStrain cstar M.gamma r x₀ k
    set P := M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k with hP
    have hPp : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff (hp k).aemeasurable).2 inferInstance
    have hQk : Q.map (fun ω ↦ ω k) = P.tilted fun j ↦ K * X j := hmarg k hk
    have hL : cgf X P = L := funext hcgf
    have hmean : ∫ j, X j ∂P.tilted (fun j ↦ K * X j) = deriv L K := by
      rw [integral_tilted_mul_self (mem_interior_integrableExpSet (hX k).aemeasurable hb.le hpsi K),
        hL]
    have hXi : Integrable X (Q.map fun ω ↦ ω k) := by
      rw [hQk]
      exact (integral_sq_tilted_le hsym hb hpsi (hX k).aemeasurable hb hpsi K).1.integrable
        one_le_two
    have hXQ : Integrable (fun ω : ℤ → ShellField d ↦ X (ω k)) Q :=
      hXi.comp_measurable (hp k)
    have hXm : ∫ ω, X (ω k) ∂Q = deriv L K := by
      rw [← integral_map (hp k).aemeasurable (hX k).aestronglyMeasurable, hQk, hmean]
    refine ⟨(hXQ.const_mul K).sub (integrable_const _), ?_, fun τ hτ ↦ ?_⟩
    · change ∫ ω, (K * X (ω k) - L K) ∂Q = _
      rw [integral_sub (hXQ.const_mul K) (integrable_const _), integral_const_mul, hXm,
        integral_const, probReal_univ, one_smul]
    · obtain ⟨h₁, h₂⟩ := integral_exp_sub_mean_tilted_le hsym hb hpsi (K := K) (t := τ * K)
        (mul_nonneg hτ.1 hK.1)
      rw [hmean, ← hQk] at h₁ h₂
      have he (ω : ℤ → ShellField d) : Real.exp (τ * (Y k ω - a)) =
          Real.exp (τ * K * (X (ω k) - deriv L K)) := by
        congr 1
        change τ * (K * X (ω k) - L K - (K * deriv L K - L K)) = _
        ring
      have hm : Measurable fun j ↦ Real.exp (τ * K * (X j - deriv L K)) :=
        (((hX k).sub_const _).const_mul _).exp
      simp only [he]
      refine ⟨h₁.comp_measurable (hp k), ?_⟩
      rw [integral_map (hp k).aemeasurable hm.aestronglyMeasurable] at h₂
      refine h₂.trans (Real.exp_le_exp.2 ?_)
      have h₃ : τ * K ≤ |K₁| := (mul_le_of_le_one_left hK.1 hτ.2).trans hK₁
      have h₄ : (|K| + τ * K) ^ 2 ≤ (2 * |K₁|) ^ 2 := by
        refine pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (mul_nonneg hτ.1 hK.1)) ?_ 2
        rw [abs_of_nonneg hK.1]
        linarith only [h₃, hK₁]
      have h₅ : K ^ 2 ≤ K₁ ^ 2 := pow_le_pow_left₀ hK.1 hK.2 2
      calc b ^ 2 * (1 + 4 * b ^ 2 * (|K| + τ * K) ^ 2) * (τ * K) ^ 2
          = b ^ 2 * (1 + 4 * b ^ 2 * (|K| + τ * K) ^ 2) * K ^ 2 * τ ^ 2 := by ring
        _ ≤ b ^ 2 * (1 + 4 * b ^ 2 * (2 * |K₁|) ^ 2) * K₁ ^ 2 * τ ^ 2 := by gcongr
        _ ≤ C * τ ^ 2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (sq_nonneg τ)
  refine ⟨hYind, hone, fun δ hδ ↦ ?_⟩
  set τ := min 1 (δ / (2 * C)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτC : C * τ ≤ δ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).1 (min_le_right 1 (δ / (2 * C)))
    linarith only [h]
  let Z (k : ℤ) (ω : ℤ → ShellField d) := Y k ω - a
  have hZm (k : ℤ) : Measurable (Z k) := (hYm k).sub_const a
  have hZind : iIndepFun Z Q := hYind.comp (fun _ y ↦ y - a) fun _ ↦ measurable_id.sub_const a
  have hτI : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ0.le, min_le_left _ _⟩
  have hint : Integrable (fun ω ↦ Real.exp (τ * (∑ k ∈ I, Z k) ω)) Q :=
    hZind.integrable_exp_mul_sum hZm fun k hk ↦ ((hone k hk).2.2 τ hτI).1
  have hmgf : mgf (∑ k ∈ I, Z k) Q τ ≤ Real.exp (C * τ ^ 2 * I.card) := by
    rw [hZind.mgf_sum hZm]
    refine (Finset.prod_le_prod₀ (fun k _ ↦ mgf_nonneg)
      fun k hk ↦ ((hone k hk).2.2 τ hτI).2).trans_eq ?_
    rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
  have hsub : {ω | (a + δ) * I.card < ∑ k ∈ I, Y k ω} ⊆
      {ω | δ * I.card ≤ (∑ k ∈ I, Z k) ω} := fun ω hω ↦ by
    change _ ≤ _
    change _ < _ at hω
    rw [Finset.sum_apply]
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith only [hω]
  refine (measureReal_mono hsub).trans ((measure_ge_le_exp_mul_mgf _ hτ0.le hint).trans ?_)
  refine (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτC hτ0.le)
    (Nat.cast_nonneg (α := ℝ) I.card)
  linarith only [h]

end QuenchedIntermittency.OrderLowerBlock
