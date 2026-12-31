module

public import AZCondensed.Fresh.Multiplier2.VectorMoments
public import AZCondensed.Frozen.Defs.growthExponent
import AZCondensed.Fresh.Multiplier.FreshExponential
import AZCondensed.Fresh.Multiplier.LogQuadratic
import AZCondensed.Fresh.Multiplier.Variance

/-! The logarithmic estimate in terms of the individual shell covariance errors. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise InnerProductSpace

namespace AZCondensed.Fresh.Multiplier2

private theorem abs_quadratic_sum_sub_le {ι : Type*} (s : Finset ι) (d : ℕ) {p t : ℝ}
    (hp : 2 ≤ p) (A B : ι → ℝ) :
    |p / 2 * (∑ i ∈ s, (A i + (p - 2) * B i)) - t * growthExponent d p * s.card| ≤
      p / 2 * ∑ i ∈ s, (|A i - t| + (p - 2) / ((d : ℝ) + 2) * |((d : ℝ) + 2) * B i - t|) := by
  let D : ℝ := d + 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hp0 : 0 ≤ p := by linarith
  have hfrac0 : 0 ≤ (p - 2) / D := div_nonneg (sub_nonneg.mpr hp) hD.le
  have hgrowth : growthExponent d p = p / 2 * (1 + (p - 2) / D) := by
    unfold growthExponent D
    field_simp [show (d : ℝ) + 2 ≠ 0 from hD.ne']
    ring
  let R (i : ι) := (A i - t) + (p - 2) / D * (D * B i - t)
  have hR (i : ι) : R i = (A i + (p - 2) * B i) - t * (1 + (p - 2) / D) := by
    dsimp [R]
    field_simp
    ring
  have hrewrite :
      p / 2 * (∑ i ∈ s, (A i + (p - 2) * B i)) - t * growthExponent d p * s.card =
      p / 2 * ∑ i ∈ s, R i := by
    simp_rw [hR]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hgrowth]
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg (div_nonneg hp0 (by norm_num))]
  calc
    _ ≤ p / 2 * ∑ i ∈ s, |R i| := by
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul, abs_of_nonneg hfrac0] using
        (abs_add_le (A i - t) ((p - 2) / D * (D * B i - t)))

private theorem sqrt_moment_le_cube_of_sixth_root {a K δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (h : a ^ (1 / 6 : ℝ) ≤ K * Real.sqrt δ) :
    Real.sqrt a ≤ K ^ 3 * δ ^ (3 / 2 : ℝ) := by
  calc
    _ = (a ^ (1 / 6 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha, Real.sqrt_eq_rpow]
      norm_num
    _ ≤ (K * Real.sqrt δ) ^ (3 : ℕ) := pow_le_pow_left₀ (Real.rpow_nonneg ha _) h _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (Real.sqrt δ), Real.sqrt_eq_rpow, ← Real.rpow_mul hδ]
      norm_num

/-- The first inequality of equation (4.45), before estimating the single-shell covariance errors. -/
theorem abs_log_fresh_moment_sub_growth_le_covariance_errors_of_inputs {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (J : ℕ) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments :
      ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
        NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      ∀ q : ℝ, 1 ≤ q →
      let L : ℤ := m - g
      let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
        Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
      AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
        B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - y)) →
    ∀ η : Vec d, vecNorm η = 1 →
    let μ := M.P.toMeasure
    let X (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat U (freshTensor M 0 m g ω)).transpose η
    let Xk (k : ℤ) := freshShellVector M m L k U η
    |Real.log (∫ ω, vecNorm (η + X ω) ^ p ∂μ) - Real.log 3 * growthExponent d p * γ * g| ≤
      C * p ^ 2 * γ + p / 2 * ∑ k ∈ Finset.Ioc L m,
        (|(∫ ω, vecNorm (Xk k ω) ^ 2 ∂μ) - γ * Real.log 3| +
          (p - 2) / ((d : ℝ) + 2) *
            |((d : ℝ) + 2) * (∫ ω, vecDot η (Xk k ω) ^ 2 ∂μ) - γ * Real.log 3|) := by
  obtain ⟨K, α, hK, hα, hαmax, hm⟩ :=
    fresh_shell_vector_moments_of_inputs hd J cstar hcstar fresh_moments
  obtain ⟨D₀, β, _, hβ, _, he⟩ :=
    Multiplier.exists_integral_exp_fresh_vector_le_of_inputs J cstar hcstar fresh_moments
  let A := K * Real.sqrt 2
  let B := (K * Real.sqrt 6) ^ 3
  let D := Real.sqrt D₀
  obtain ⟨C, δ, hC, hδ, _, hquad⟩ :=
    Multiplier.exists_abs_log_integral_norm_add_rpow_sub_quadratic_le J
      (K := K) (A := A) (B := B) (D := D) (by dsimp [A]; positivity) (by dsimp [B]; positivity)
      (Real.sqrt_nonneg _)
  let ε := min α (min β δ)
  refine ⟨C, ε, hC, lt_min hα (lt_min hβ hδ), (min_le_left _ _).trans hαmax, ?_⟩
  intro lam hlam γ hγ hγε M hM hR m g hg hgmax p hp hscale L hρ U hU hUQ hU0 hdiam hint η hη μ X Xk
  let Ω := ℤ → ShellField d
  let E := EuclideanSpace ℝ (Fin d)
  let v : Vec d →ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap
  have hv : Measurable v := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  let s := Finset.Ioc L m
  let I := {k : ℤ // k ∈ s}
  let Y (k : I) (ω : Ω) : E := v (Xk k.1 ω)
  let Z (ω : Ω) : E := v (X ω)
  let e : E := v η
  have hc : Fintype.card I = g := by
    change Fintype.card ↥s = _
    rw [Fintype.card_coe, Int.card_Ioc]
    dsimp [s, L]
    omega
  have hsum (ω : Ω) : (∑ k : I, Y k ω) = Z ω := by
    change (∑ k : ↥s, v (Xk k.1 ω)) = v (X ω)
    rw [Finset.sum_coe_sort s (fun k ↦ v (Xk k ω)), ← map_sum]
    exact congrArg v (sum_freshShellVector_eq M m g hU hUQ η ω)
  obtain ⟨hind, hsym⟩ := fresh_shell_vectors_indep_symmetric_centered M m L U hU hUQ η
  have hYind : iIndepFun Y μ := hind.comp (fun _ ↦ v) (fun _ ↦ hv)
  have hYs (k : I) : IdentDistrib (Y k) (fun ω ↦ -Y k ω) μ μ := by
    simpa only [Function.comp_def, map_neg, Y] using ((hsym k).1.comp hv)
  have hMom (q : ℝ) (h_q : 1 ≤ q) :=
    hm lam hlam γ hγ (hγε.trans (min_le_left _ _)) M hM hR m g hg hgmax
      p hp hscale hρ U hU hUQ hU0 hdiam hint η hη q h_q
  have hMomY (i : I) (q : ℝ) (hq : 1 ≤ q) :
      Integrable (fun ω ↦ ‖Y i ω‖ ^ q) μ ∧
        (∫ ω, ‖Y i ω‖ ^ q ∂μ) ^ (1 / q) ≤ K * Real.sqrt (q * γ) :=
    (hMom q hq).1 i.1 (Finset.mem_Ioc.1 i.2).1 (Finset.mem_Ioc.1 i.2).2
  have hLp (i : I) : MemLp (Y i) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hYs i).aemeasurable_fst.aestronglyMeasurable).2
      (by simpa only [Real.rpow_ofNat] using (hMomY i 2 (by norm_num)).1)
  have hgR : (g : ℝ) ≤ 3 * J * (blockLength γ : ℝ) := by exact_mod_cast hgmax
  obtain ⟨heInt, heB⟩ := he γ hγ (hγε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    M hM hR lam hlam m g p U η hg hgR hp hscale hρ hU hUQ hU0 hint hdiam hη
  have hZnorm (ω : Ω) : ‖Z ω‖ = vecNorm (X ω) := rfl
  have h2 := (hMom 2 (by norm_num)).2.2
  have h6 := (hMom 6 (by norm_num)).2
  have h2Z : Real.sqrt (∫ ω, ‖Z ω‖ ^ 2 ∂μ) ≤ A * Real.sqrt (γ * g) := by
    simp_rw [hZnorm]
    simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, mul_assoc, A,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using h2
  have h6Z : Integrable (fun ω ↦ ‖Z ω‖ ^ 6) μ :=
    by simpa only [hZnorm, Real.rpow_ofNat] using h6.1
  have h6B : Real.sqrt (∫ ω, ‖Z ω‖ ^ 6 ∂μ) ≤ B * (γ * g) ^ (3 / 2 : ℝ) := by
    refine sqrt_moment_le_cube_of_sixth_root (integral_nonneg fun _ ↦ by positivity)
      (by positivity) ?_
    simp_rw [hZnorm]
    have h6' := h6.2
    simpa only [Real.rpow_ofNat, mul_assoc,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)] using h6'
  have hqZ := hquad γ hγ (hγε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    Y hYind hYs hLp hMomY
  simp only [hc] at hqZ
  specialize hqZ hg hgR p e hp hscale hη
  simp_rw [hsum] at hqZ
  specialize hqZ h6Z heInt h2Z h6B (Real.sqrt_le_sqrt heB)
  have hVar := Multiplier.integral_norm_sq_add_inner_sq_sum_of_indep Finset.univ hYind
    (fun i _ ↦ hLp i) (fun i _ ↦ Multiplier.integral_eq_zero_of_identDistrib_neg (hYs i)) p e
  simp_rw [hsum] at hVar
  rw [hVar] at hqZ
  have hQ (k : I) :
      (∫ ω, ‖Y k ω‖ ^ 2 + (p - 2) * ⟪e, Y k ω⟫_ℝ ^ 2 ∂μ) =
        (∫ ω, vecNorm (Xk k.1 ω) ^ 2 ∂μ) +
          (p - 2) * (∫ ω, vecDot η (Xk k.1 ω) ^ 2 ∂μ) := by
    have hleft := (hLp k).integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide)
    have hright := (memLp_two_iff_integrable_sq ((hLp k).const_inner e).aestronglyMeasurable).1
      ((hLp k).const_inner e)
    rw [integral_add hleft (hright.const_mul _), integral_const_mul]
    have hinner (ω : Ω) : ⟪e, Y k ω⟫_ℝ = vecDot η (Xk k.1 ω) :=
      HilbertVec.inner_def e (Y k ω)
    simp_rw [hinner]
    rfl
  let Q (k : ℤ) := (∫ ω, vecNorm (Xk k ω) ^ 2 ∂μ) +
    (p - 2) * (∫ ω, vecDot η (Xk k ω) ^ 2 ∂μ)
  have hQsum : (∑ i : I, ∫ ω, ‖Y i ω‖ ^ 2 + (p - 2) * ⟪e, Y i ω⟫_ℝ ^ 2 ∂μ) =
      ∑ k ∈ s, Q k :=
    (Finset.sum_congr rfl fun i _ ↦ hQ i).trans (Finset.sum_coe_sort s Q)
  rw [hQsum] at hqZ
  have harr := abs_quadratic_sum_sub_le s d hp
    (t := γ * Real.log 3)
    (fun k ↦ ∫ ω, vecNorm (Xk k ω) ^ 2 ∂μ)
    (fun k ↦ ∫ ω, vecDot η (Xk k ω) ^ 2 ∂μ)
  have hcard : s.card = g := (Fintype.card_coe s).symm.trans hc
  rw [hcard, show γ * Real.log 3 * growthExponent d p * (g : ℝ) =
    Real.log 3 * growthExponent d p * γ * g by ring] at harr
  let a := Real.log (∫ ω, vecNorm (η + X ω) ^ p ∂μ)
  let b := p / 2 * ∑ k ∈ s, ((∫ ω, vecNorm (Xk k ω) ^ 2 ∂μ) +
    (p - 2) * (∫ ω, vecDot η (Xk k ω) ^ 2 ∂μ))
  let c := Real.log 3 * growthExponent d p * γ * g
  change |a - b| ≤ _ at hqZ
  change |b - c| ≤ _ at harr
  change |a - c| ≤ _
  exact (abs_sub_le a b c).trans (add_le_add hqZ harr)

end AZCondensed.Fresh.Multiplier2
