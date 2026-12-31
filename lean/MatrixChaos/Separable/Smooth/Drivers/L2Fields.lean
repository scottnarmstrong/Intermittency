module

public import MatrixChaos.Separable.Smooth.Drivers.MultiDeriv
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Common.Isonormal.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Mean-square derivative fields in `L²(P)`

For separable noise with a (K2) kernel, the entries `x ↦ X_t(x)_p` have derivatives of every
order in `L²(P)` (`sections/08-pf-separable.tex:20`). Their covariance is computed by induction on
the order: the difference quotients are Cauchy because the covariance is twice differentiable, and
the inner product is continuous. The limits form a centred Gaussian family adapted to the
augmented filtration of the noise.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Smooth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The covariance `E[X^μ_t(x)_p X^ν_{t'}(y)_q]` of the derivative fields, `τ = t ∧ t'`. -/
@[expose] noncomputable def derivCov (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σS2 σΩ2 : ℝ)
    (μ ν : Fin d → ℕ) (τ : ℝ) (p q : Fin d × Fin d) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  isoTensor d σS2 σΩ2 p.1 p.2 q.1 q.2 *
    ((-1) ^ (∑ i, ν i) * derivKernel k₀ (μ + ν) τ (x - y))

/-- A Hilbert-space curve whose Gram function is `g (a - b)` with `g` twice differentiable is
differentiable. -/
private theorem exists_hasDerivAt_of_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : ℝ → H) (g g' g'' : ℝ → ℝ)
    (hg : ∀ r, HasDerivAt g (g' r) r) (hg' : ∀ r, HasDerivAt g' (g'' r) r)
    (hc : ContinuousAt g'' 0) (hv : ∀ a b, ⟪v a, v b⟫_ℝ = g (a - b)) :
    ∃ w, HasDerivAt v w 0 := by
  set q : ℝ → H := fun h => h⁻¹ • (v h - v 0)
  have hq : Tendsto (fun p : ℝ × ℝ => ⟪q p.1, q p.2⟫_ℝ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (-g'' 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
    have hsmall : ∀ᶠ a : ℝ in 𝓝[≠] 0, |a| < δ / 2 ∧ a ≠ 0 := by
      refine .and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin
      simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)
    filter_upwards [hsmall.prod_mk hsmall] with ⟨a, b⟩ ⟨⟨ha, ha0⟩, ⟨hb, hb0⟩⟩
    dsimp only at ha ha0 hb hb0 ⊢
    have hstep : ∀ u ∈ Set.uIcc 0 a, |g' (u - b) - g' u + g'' 0 * b| ≤ ε / 2 * |b| := by
      intro u hu
      have hu' : |u| ≤ |a| := by simpa using Set.abs_sub_left_of_mem_uIcc hu
      have hmem : ∀ w ∈ Set.uIcc u (u - b), ‖g'' w - g'' 0‖ ≤ ε / 2 := by
        intro w hw
        have h1 := Set.abs_sub_left_of_mem_uIcc hw
        rw [sub_sub_cancel_left, abs_neg] at h1
        have h2 : |w| < δ := by
          have := abs_sub_abs_le_abs_sub w u
          linarith only [this, h1, hu', ha, hb]
        rw [← dist_eq_norm]
        exact (hδ' (by simpa [Real.dist_eq] using h2)).le
      have hmvt := (convex_uIcc u (u - b)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w => g' w - g'' 0 * w) (f' := fun w => g'' w - g'' 0)
        (fun w _ => (((hg' w).fun_sub ((hasDerivAt_id' w).const_mul (g'' 0))).congr_deriv
          (by rw [mul_one])).hasDerivWithinAt)
        hmem Set.left_mem_uIcc Set.right_mem_uIcc
      rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs] at hmvt
      refine le_of_eq_of_le (congrArg abs ?_) hmvt
      ring
    have hmvt := (convex_uIcc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => g (u - b) - g u + g'' 0 * b * u)
      (f' := fun u => g' (u - b) - g' u + g'' 0 * b)
      (fun u _ => (((((hg (u - b)).comp_sub_const u b).fun_sub (hg u)).fun_add
        ((hasDerivAt_id' u).const_mul (g'' 0 * b))).congr_deriv (by rw [mul_one])).hasDerivWithinAt)
      hstep Set.left_mem_uIcc Set.right_mem_uIcc
    have hinner : ⟪q a, q b⟫_ℝ = a⁻¹ * b⁻¹ * (g (a - b) - g a - g (-b) + g 0) := by
      simp only [q, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        hv, sub_zero, zero_sub, sub_self]
      ring
    have heq : ⟪q a, q b⟫_ℝ - -g'' 0 =
        a⁻¹ * b⁻¹ * ((g (a - b) - g a + g'' 0 * b * a) - (g (0 - b) - g 0 + g'' 0 * b * 0)) := by
      rw [hinner, zero_sub]
      field_simp
      ring
    rw [Real.dist_eq, heq, abs_mul, abs_mul, abs_inv, abs_inv]
    rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmvt (by positivity)) ?_
    have h1 : |a| ≠ 0 := abs_ne_zero.2 ha0
    have h2 : |b| ≠ 0 := abs_ne_zero.2 hb0
    calc |a|⁻¹ * |b|⁻¹ * (ε / 2 * |b| * |a|) = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hdiag : Tendsto (fun a => ⟪q a, q a⟫_ℝ) (𝓝[≠] 0) (𝓝 (-g'' 0)) :=
    hq.comp (tendsto_id.prodMk tendsto_id)
  have hcauchy : Cauchy (map q (𝓝[≠] 0)) := by
    refine cauchy_map_iff.2 ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.2 ?_⟩
    have h := (((hdiag.comp tendsto_fst).sub (hq.const_mul 2)).add (hdiag.comp tendsto_snd)).sqrt
    have h0 : -g'' 0 - 2 * -g'' 0 + -g'' 0 = 0 := by ring
    rw [h0, Real.sqrt_zero] at h
    refine h.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← norm_sub_sq_real,
      Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  obtain ⟨w, hw⟩ := CompleteSpace.complete hcauchy
  refine ⟨w, hasDerivAt_iff_tendsto_slope.2 ?_⟩
  have : slope v 0 = q := by
    funext h
    simp [slope_def_module, q]
  rw [this]
  exact hw

private theorem hasDerivAt_derivCov_left (hk : SatisfiesK2 k₀ κ₀ φ) (μ ν : Fin d → ℕ) (τ : ℝ)
    (p q : Fin d × Fin d) (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun r : ℝ => derivCov k₀ σS2 σΩ2 μ ν τ p q (x + r • EuclideanSpace.single i 1) y)
      (derivCov k₀ σS2 σΩ2 (μ + Pi.single i 1) ν τ p q x y) 0 := by
  have h := ((hasDerivAt_derivKernel hk (μ + ν) τ (x - y) i 0).const_mul
    ((-1 : ℝ) ^ (∑ j, ν j))).const_mul (isoTensor d σS2 σΩ2 p.1 p.2 q.1 q.2)
  rw [zero_smul, add_zero, add_right_comm] at h
  simpa only [derivCov, add_sub_right_comm] using h

private theorem hasDerivAt_derivCov_right (hk : SatisfiesK2 k₀ κ₀ φ) (μ ν : Fin d → ℕ) (τ : ℝ)
    (p q : Fin d × Fin d) (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun r : ℝ => derivCov k₀ σS2 σΩ2 μ ν τ p q x (y + r • EuclideanSpace.single i 1))
      (derivCov k₀ σS2 σΩ2 μ (ν + Pi.single i 1) τ p q x y) 0 := by
  have h0 := hasDerivAt_derivKernel hk (μ + ν) τ (x - y) i (-0)
  have h := ((h0.comp (0 : ℝ) (hasDerivAt_neg 0)).const_mul
    ((-1 : ℝ) ^ (∑ j, ν j))).const_mul (isoTensor d σS2 σΩ2 p.1 p.2 q.1 q.2)
  rw [neg_zero, zero_smul, add_zero, add_assoc] at h
  have hord : ∑ j, (ν + Pi.single i 1 : Fin d → ℕ) j = (∑ j, ν j) + 1 := by
    simp [Finset.sum_add_distrib]
  have hfun : (fun r : ℝ => derivCov k₀ σS2 σΩ2 μ ν τ p q x (y + r • EuclideanSpace.single i 1)) =
      fun r : ℝ => isoTensor d σS2 σΩ2 p.1 p.2 q.1 q.2 * ((-1) ^ (∑ j, ν j) *
        ((fun s : ℝ => derivKernel k₀ (μ + ν) τ (x - y + s • EuclideanSpace.single i 1)) ∘
          Neg.neg) r) := by
    funext r
    simp only [derivCov, Function.comp_apply, neg_smul, ← sub_eq_add_neg, sub_sub]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [derivCov, hord, pow_succ]
  ring

private theorem memLp_noise (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0)
    (p : Fin d × Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => X t ω x p.1 p.2) 2 P := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun a : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X a.1 ω a.2) P := hX.gaussian
  exact (((g.hasGaussianLaw_eval (t, x)).eval p.1).eval p.2).memLp_two

/-- The derivative fields as curves in `L²(P)`, differentiating one coordinate at a time. -/
private noncomputable def derivL2 (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (p : Fin d × Fin d)
    (μ : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d)) : Lp ℝ 2 P :=
  if h : ∃ i, μ i ≠ 0 then
    deriv (fun r : ℝ => derivL2 hX t p (μ - Pi.single h.choose 1)
      (x + r • EuclideanSpace.single h.choose 1)) 0
  else (memLp_noise hX t p x).toLp _
termination_by ∑ i, μ i
decreasing_by
  refine Finset.sum_lt_sum (fun j _ => Nat.sub_le _ _) ⟨h.choose, Finset.mem_univ _, ?_⟩
  have := h.choose_spec
  rw [Pi.sub_apply, Pi.single_eq_same]
  omega

/-- A nonzero multi-index is a successor, the one used by `derivL2`. -/
private theorem derivL2_succ (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (p : Fin d × Fin d)
    {μ : Fin d → ℕ} {n : ℕ} (hμ : ∑ i, μ i = n + 1) :
    ∃ (α : Fin d → ℕ) (i : Fin d), μ = α + Pi.single i 1 ∧ ∑ j, α j = n ∧
      ∀ x, derivL2 hX t p μ x =
        deriv (fun r : ℝ => derivL2 hX t p α (x + r • EuclideanSpace.single i 1)) 0 := by
  have h : ∃ i, μ i ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hμ
  have hμα : μ = (μ - Pi.single h.choose 1) + Pi.single h.choose 1 := by
    funext j
    by_cases hj : j = h.choose
    · subst hj
      have := h.choose_spec
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp [Pi.single_eq_of_ne hj]
  refine ⟨_, _, hμα, ?_, fun x => ?_⟩
  · have := congrArg (fun f : Fin d → ℕ => ∑ j, f j) hμα
    simp only [Pi.add_apply (f := μ - Pi.single h.choose 1), Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true] at this
    omega
  · rw [derivL2, dite_eq_left h]

private theorem derivL2_zero (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (p : Fin d × Fin d)
    {μ : Fin d → ℕ} (hμ : ∑ i, μ i = 0) (x : EuclideanSpace ℝ (Fin d)) :
    μ = 0 ∧ derivL2 hX t p μ x = (memLp_noise hX t p x).toLp _ := by
  have h0 : μ = 0 := funext fun i => Finset.sum_eq_zero_iff.1 hμ i (Finset.mem_univ _)
  refine ⟨h0, ?_⟩
  rw [derivL2, dite_eq_right]
  simp [h0]

/-- Below order `n` the covariance formula gives differentiability one order further. -/
private theorem hasDerivAt_derivL2_of_cov (hk : SatisfiesK2 k₀ κ₀ φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {α : Fin d → ℕ}
    (hcov : ∀ t p x y, ⟪derivL2 hX t p α x, derivL2 hX t p α y⟫_ℝ =
      derivCov k₀ σS2 σΩ2 α α t p p x y)
    (t : ℝ≥0) (p : Fin d × Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun r : ℝ => derivL2 hX t p α (x + r • EuclideanSpace.single i 1))
      (deriv (fun r : ℝ => derivL2 hX t p α (x + r • EuclideanSpace.single i 1)) 0) 0 := by
  set c : ℝ := isoTensor d σS2 σΩ2 p.1 p.2 p.1 p.2 * (-1) ^ (∑ j, α j)
  set e := EuclideanSpace.single i (1 : ℝ)
  have hG (β : Fin d → ℕ) (r : ℝ) :
      HasDerivAt (fun r : ℝ => c * derivKernel k₀ β t (r • e))
        (c * derivKernel k₀ (β + Pi.single i 1) t (r • e)) r := by
    have h := (hasDerivAt_derivKernel hk β t 0 i r).const_mul c
    simpa only [zero_add] using h
  obtain ⟨w, hw⟩ := exists_hasDerivAt_of_inner_eq
    (fun r : ℝ => derivL2 hX t p α (x + r • e)) _ _ _ (hG (α + α)) (hG _)
    (hG _ 0).continuousAt (fun a b => by
      rw [hcov, derivCov, ← mul_assoc, add_sub_add_left_eq_sub, ← sub_smul])
  exact hw.differentiableAt.hasDerivAt

private theorem inner_derivL2 (hk : SatisfiesK2 k₀ κ₀ φ) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (n : ℕ) : ∀ μ ν : Fin d → ℕ, ∑ i, μ i ≤ n → ∑ i, ν i ≤ n → ∀ t t' p q x y,
      ⟪derivL2 hX t p μ x, derivL2 hX t' q ν y⟫_ℝ =
        derivCov k₀ σS2 σΩ2 μ ν (min t t' : ℝ≥0) p q x y := by
  induction n with
  | zero =>
    intro μ ν hμ hν t t' p q x y
    obtain ⟨rfl, h1⟩ := derivL2_zero hX t p (Nat.le_zero.1 hμ) x
    obtain ⟨rfl, h2⟩ := derivL2_zero hX t' q (Nat.le_zero.1 hν) y
    rw [h1, h2, L2.inner_def]
    have hae : (fun ω => ⟪(memLp_noise hX t p x).toLp _ ω, (memLp_noise hX t' q y).toLp _ ω⟫_ℝ)
        =ᵐ[P] fun ω => X t ω x p.1 p.2 * X t' ω y q.1 q.2 := by
      filter_upwards [(memLp_noise hX t p x).coeFn_toLp, (memLp_noise hX t' q y).coeFn_toLp]
        with ω ha hb
      rw [ha, hb, real_inner_comm]
      rfl
    rw [integral_congr_ae hae, hX.cov]
    simp [derivCov, derivKernel, kernelK]
  | succ n ih =>
    have hstep : ∀ μ : Fin d → ℕ, ∑ i, μ i = n + 1 → ∀ t p, ∃ (α : Fin d → ℕ) (i : Fin d),
        μ = α + Pi.single i 1 ∧ ∑ j, α j = n ∧ ∀ x,
          HasDerivAt (fun r : ℝ => derivL2 hX t p α (x + r • EuclideanSpace.single i 1))
            (derivL2 hX t p μ x) 0 := by
      intro μ hμ t p
      obtain ⟨α, i, h1, h2, h3⟩ := derivL2_succ hX t p hμ
      refine ⟨α, i, h1, h2, fun x => ?_⟩
      rw [h3]
      refine hasDerivAt_derivL2_of_cov hk hX (fun t p x y => ?_) t p x i
      simpa using ih α α h2.le h2.le t t p p x y
    have hA : ∀ μ ν : Fin d → ℕ, ∑ i, μ i ≤ n + 1 → ∑ i, ν i ≤ n → ∀ t t' p q x y,
        ⟪derivL2 hX t p μ x, derivL2 hX t' q ν y⟫_ℝ =
          derivCov k₀ σS2 σΩ2 μ ν (min t t' : ℝ≥0) p q x y := by
      intro μ ν hμ hν t t' p q x y
      rcases hμ.lt_or_eq with h | h
      · exact ih μ ν (Nat.lt_succ_iff.1 h) hν t t' p q x y
      obtain ⟨α, i, h1, h2, h3⟩ := hstep μ h t p
      have hd := (h3 x).inner ℝ (hasDerivAt_const (0 : ℝ) (derivL2 hX t' q ν y))
      simp only [inner_zero_right, zero_add, ih α ν h2.le hν] at hd
      rw [h1] at hd ⊢
      exact hd.unique (hasDerivAt_derivCov_left hk α ν _ p q x y i)
    intro μ ν hμ hν t t' p q x y
    rcases hν.lt_or_eq with h | h
    · exact hA μ ν hμ (Nat.lt_succ_iff.1 h) t t' p q x y
    obtain ⟨β, i, h1, h2, h3⟩ := hstep ν h t' q
    have hd := (hasDerivAt_const (0 : ℝ) (derivL2 hX t p μ x)).inner ℝ (h3 y)
    simp only [inner_zero_left, add_zero, hA μ β hμ h2.le] at hd
    rw [h1] at hd ⊢
    exact hd.unique (hasDerivAt_derivCov_right hk μ β _ p q x y i)

private theorem hasDerivAt_derivL2 (hk : SatisfiesK2 k₀ κ₀ φ) (hX : IsSepNoise P X σS2 σΩ2 k₀)
    (μ : Fin d → ℕ) (i : Fin d) (t : ℝ≥0) (p : Fin d × Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ => derivL2 hX t p μ (x + r • EuclideanSpace.single i 1))
      (derivL2 hX t p (μ + Pi.single i 1) x) 0 := by
  have hcov : ∀ (μ ν : Fin d → ℕ) t t' p q x y,
      ⟪derivL2 hX t p μ x, derivL2 hX t' q ν y⟫_ℝ =
        derivCov k₀ σS2 σΩ2 μ ν (min t t' : ℝ≥0) p q x y := fun μ ν =>
    inner_derivL2 hk hX (max (∑ i, μ i) (∑ i, ν i)) μ ν (le_max_left _ _) (le_max_right _ _)
  have hw := hasDerivAt_derivL2_of_cov hk hX (α := μ)
    (fun t p x y => by simpa using hcov μ μ t t p p x y) t p x i
  set w := deriv (fun r : ℝ => derivL2 hX t p μ (x + r • EuclideanSpace.single i 1)) 0
  set z := derivL2 hX t p (μ + Pi.single i 1) x
  have horth : ∀ (ν : Fin d → ℕ) t' q y,
      ⟪w, derivL2 hX t' q ν y⟫_ℝ = ⟪z, derivL2 hX t' q ν y⟫_ℝ := by
    intro ν t' q y
    have hd := hw.inner ℝ (hasDerivAt_const (0 : ℝ) (derivL2 hX t' q ν y))
    simp only [inner_zero_right, zero_add, hcov μ ν] at hd
    rw [show ⟪z, derivL2 hX t' q ν y⟫_ℝ = _ from hcov _ ν t t' p q x y]
    exact hd.unique (hasDerivAt_derivCov_left hk μ ν _ p q x y i)
  have hw' : ⟪w - z, w⟫_ℝ = 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) (w - z)).inner ℝ hw
    simp only [inner_zero_left, add_zero, inner_sub_left w z (derivL2 _ _ _ _ _), horth,
      sub_self] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hz : ⟪w - z, z⟫_ℝ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.2 (horth _ t p x)
  have : ⟪w - z, w - z⟫_ℝ = 0 := by rw [inner_sub_right, hw', hz, sub_zero]
  rwa [sub_eq_zero.1 (inner_self_eq_zero.1 this)] at hw

private theorem integral_derivL2 [IsProbabilityMeasure P] (hk : SatisfiesK2 k₀ κ₀ φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (p : Fin d × Fin d) (n : ℕ) :
    ∀ μ : Fin d → ℕ, ∑ i, μ i = n → ∀ x, ∫ ω, derivL2 hX t p μ x ω ∂P = 0 := by
  have hint (f : Lp ℝ 2 P) : ∫ ω, f ω ∂P =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ), f⟫_ℝ := by
    rw [L2.inner_indicatorConstLp_one, Measure.restrict_univ]
  induction n with
  | zero =>
    intro μ hμ x
    rw [(derivL2_zero hX t p hμ x).2, integral_congr_ae (memLp_noise hX t p x).coeFn_toLp]
    exact hX.centred _ _ _ _
  | succ n ih =>
    intro μ hμ x
    obtain ⟨α, i, rfl, h2, -⟩ := derivL2_succ hX t p hμ
    have hd := (hasDerivAt_const (0 : ℝ)
      (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P _) (1 : ℝ))).inner ℝ
      (hasDerivAt_derivL2 hk hX α i t p x)
    simp only [inner_zero_left, add_zero, ← hint, ih α h2] at hd
    exact hd.unique (hasDerivAt_const _ _)

private theorem aestronglyMeasurable_derivL2 (hk : SatisfiesK2 k₀ κ₀ φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) (t : ℝ≥0) (p : Fin d × Fin d) (n : ℕ) :
    ∀ μ : Fin d → ℕ, ∑ i, μ i = n → ∀ x,
      AEStronglyMeasurable[augmentedFiltration P X
        (fun u => Measurable.of_eval (hX.measurable u)) t] (derivL2 hX t p μ x) P := by
  set 𝓕 := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  induction n with
  | zero =>
    intro μ hμ x
    rw [(derivL2_zero hX t p hμ x).2]
    have hXt : Measurable[𝓕 t] (X t) := by
      refine Measurable.of_comap_le (le_trans ?_ le_sup_left)
      exact le_iSup₂ (f := fun s (_ : s ≤ t) => MeasurableSpace.comap (X s) inferInstance) t le_rfl
    have hm : Measurable[𝓕 t] fun ω => X t ω x p.1 p.2 :=
      (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp
        ((measurable_pi_apply x).comp hXt))
    exact (hm.stronglyMeasurable.aestronglyMeasurable).congr (memLp_noise hX t p x).coeFn_toLp.symm
  | succ n ih =>
    intro μ hμ x
    obtain ⟨α, i, rfl, h2, -⟩ := derivL2_succ hX t p hμ
    have hclosed := isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := P) (𝓕.le t)
    refine hclosed.mem_of_tendsto (hasDerivAt_derivL2 hk hX α i t p x).tendsto_slope_zero
      (.of_forall fun r => ?_)
    refine AEStronglyMeasurable.congr ?_ (Lp.coeFn_smul _ _).symm
    refine AEStronglyMeasurable.const_smul ?_ _
    exact ((ih α h2 _).sub (ih α h2 _)).congr (Lp.coeFn_sub _ _).symm

private theorem isGaussianProcess_derivL2 (hk : SatisfiesK2 k₀ κ₀ φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    IsGaussianProcess (fun a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d) =>
      fun ω => derivL2 hX a.2.1 a.2.2.1 a.1 a.2.2.2 ω) P := by
  classical
  have := hX.gaussian.isProbabilityMeasure
  set Z := fun a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d) =>
    derivL2 hX a.2.1 a.2.2.1 a.1 a.2.2.2
  set W : ℕ → (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d) → Ω → ℝ :=
    fun n a => if ∑ i, a.1 i ≤ n then ⇑(Z a) else 0
  have hW : ∀ n, IsGaussianProcess (W n) P := by
    intro n
    induction n with
    | zero =>
      have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
          (fun a : ℝ≥0 × EuclideanSpace ℝ (Fin d) => fun ω => X a.1 ω a.2) P := hX.gaussian
      have gW : IsGaussianProcess (fun a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) ×
          EuclideanSpace ℝ (Fin d) => fun ω =>
          if ∑ i, a.1 i ≤ 0 then X a.2.1 ω a.2.2.2 a.2.2.1.1 a.2.2.1.2 else 0) P := by
        refine g.of_isGaussianProcess fun a => ?_
        split_ifs
        · exact ⟨{(a.2.1, a.2.2.2)},
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a.2.2.1.2).comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ)
                a.2.2.1.1).comp (ContinuousLinearMap.proj ⟨(a.2.1, a.2.2.2), by simp⟩)),
            fun ω => rfl⟩
        · exact ⟨∅, 0, fun ω => rfl⟩
      refine gW.congr fun a => ?_
      by_cases h : ∑ i, a.1 i ≤ 0
      · simp only [W, Z, ite_eq_left h]
        rw [(derivL2_zero hX _ _ (Nat.le_zero.1 h) _).2]
        exact (memLp_noise hX _ _ _).coeFn_toLp.symm
      · simp only [W, ite_eq_right h]
        exact .rfl
    | succ n ih =>
      have hs : ∀ a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d),
          ∑ i, a.1 i = n + 1 → ∃ (α : Fin d → ℕ) (i : Fin d), a.1 = α + Pi.single i 1 ∧
            ∑ j, α j = n := fun a ha => by
        obtain ⟨α, i, h1, h2, -⟩ := derivL2_succ hX a.2.1 a.2.2.1 ha
        exact ⟨α, i, h1, h2⟩
      choose α e hα hαn using hs
      let V : ℝ → (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d) → Ω → ℝ :=
        fun r a ω => if h : ∑ i, a.1 i = n + 1 then
          r⁻¹ * (W n (α a h, a.2.1, a.2.2.1, a.2.2.2 + r • EuclideanSpace.single (e a h) 1) ω -
            W n (α a h, a.2.1, a.2.2.1, a.2.2.2) ω)
        else W n a ω
      have hV : ∀ r, IsGaussianProcess (V r) P := by
        intro r
        refine ih.of_isGaussianProcess fun a => ?_
        by_cases h : ∑ i, a.1 i = n + 1
        · refine ⟨{(α a h, a.2.1, a.2.2.1, a.2.2.2 + r • EuclideanSpace.single (e a h) 1),
              (α a h, a.2.1, a.2.2.1, a.2.2.2)},
            r⁻¹ • (ContinuousLinearMap.proj ⟨_, Finset.mem_insert_self _ _⟩ -
              ContinuousLinearMap.proj ⟨_, Finset.mem_insert_of_mem
                (Finset.mem_singleton_self _)⟩), fun ω => ?_⟩
          simp only [V, dite_eq_left h]
          rfl
        · refine ⟨{a}, ContinuousLinearMap.proj ⟨a, Finset.mem_singleton_self _⟩, fun ω => ?_⟩
          simp only [V, dite_eq_right h]
          rfl
      have hmem : ∀ a, MemLp (W (n + 1) a) 2 P := fun a => by
        simp only [W]
        split_ifs
        exacts [Lp.memLp _, MemLp.zero]
      refine isGaussianProcess_of_tendstoInL2 (l := 𝓝[≠] (0 : ℝ)) hV hmem fun a => ?_
      by_cases h : ∑ i, a.1 i = n + 1
      · have hd := (hasDerivAt_derivL2 hk hX (α a h) (e a h) a.2.1 a.2.2.1
          a.2.2.2).tendsto_slope_zero
        rw [← hα a h] at hd
        simp only [zero_add, zero_smul, add_zero] at hd
        refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hd).congr fun r => ?_
        refine eLpNorm_congr_ae ?_
        have h1 : W (n + 1) a = ⇑(Z a) := ite_eq_left h.le
        have h2 (y) : W n (α a h, a.2.1, a.2.2.1, y) =
            ⇑(derivL2 hX a.2.1 a.2.2.1 (α a h) y) := ite_eq_left (hαn a h).le
        filter_upwards [Lp.coeFn_smul r⁻¹ (derivL2 hX a.2.1 a.2.2.1 (α a h)
            (a.2.2.2 + r • EuclideanSpace.single (e a h) 1) -
              derivL2 hX a.2.1 a.2.2.1 (α a h) a.2.2.2),
          Lp.coeFn_sub (derivL2 hX a.2.1 a.2.2.1 (α a h)
            (a.2.2.2 + r • EuclideanSpace.single (e a h) 1))
              (derivL2 hX a.2.1 a.2.2.1 (α a h) a.2.2.2)] with ω ha hb
        simp only [Pi.sub_apply, V, dite_eq_left h, h1, h2, ha, Pi.smul_apply, hb, smul_eq_mul, Z]
      · refine tendsto_const_nhds.congr fun r => ?_
        have h1 : W (n + 1) a = W n a := by
          have : (∑ i, a.1 i ≤ n + 1) ↔ ∑ i, a.1 i ≤ n := by omega
          simp only [W, this]
        have h2 : V r a = W n a := by
          funext ω
          simp only [V, dite_eq_right h]
        rw [h1, h2, sub_self, eLpNorm_zero]
  refine ⟨fun I => ?_⟩
  refine ((hW (I.sup fun a => ∑ i, a.1 i)).hasGaussianLaw I).congr (.of_forall fun ω => ?_)
  funext a
  have ha : ∑ i, a.1.1 i ≤ I.sup fun a => ∑ i, a.1 i :=
    Finset.le_sup (f := fun a => ∑ i, a.1 i) a.2
  simp only [Finset.restrict_def, W, ite_eq_left ha, Z]

/-- The mean-square derivative fields in `L²(P)`: they extend the entries of the noise, have the
covariance `derivCov`, are each other's mean-square derivatives, are centred, jointly Gaussian and
adapted to the augmented filtration of the noise. -/
theorem exists_derivL2 (hk : SatisfiesK2 k₀ κ₀ φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    ∃ Z : (Fin d → ℕ) → ℝ≥0 → Fin d × Fin d → EuclideanSpace ℝ (Fin d) → Lp ℝ 2 P,
      (∀ t p x, Z 0 t p x =ᵐ[P] fun ω => X t ω x p.1 p.2) ∧
      (∀ μ ν t t' p q x y, ⟪Z μ t p x, Z ν t' q y⟫_ℝ =
        derivCov k₀ σS2 σΩ2 μ ν (min t t' : ℝ≥0) p q x y) ∧
      (∀ μ i t p x, HasDerivAt (fun r : ℝ => Z μ t p (x + r • EuclideanSpace.single i 1))
        (Z (μ + Pi.single i 1) t p x) 0) ∧
      (∀ μ t p x, ∫ ω, Z μ t p x ω ∂P = 0) ∧
      IsGaussianProcess (fun a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) × EuclideanSpace ℝ (Fin d) =>
        fun ω => Z a.1 a.2.1 a.2.2.1 a.2.2.2 ω) P ∧
      ∀ μ t p x, AEStronglyMeasurable[augmentedFiltration P X
        (fun u => Measurable.of_eval (hX.measurable u)) t] (Z μ t p x) P := by
  have := hX.gaussian.isProbabilityMeasure
  refine ⟨fun μ t p x => derivL2 hX t p μ x, fun t p x => ?_, fun μ ν => ?_,
    fun μ i t p x => hasDerivAt_derivL2 hk hX μ i t p x,
    fun μ t p x => integral_derivL2 hk hX t p _ μ rfl x, isGaussianProcess_derivL2 hk hX,
    fun μ t p x => aestronglyMeasurable_derivL2 hk hX t p _ μ rfl x⟩
  · change derivL2 hX t p 0 x =ᵐ[P] _
    rw [(derivL2_zero hX t p (μ := 0) (by simp) x).2]
    exact (memLp_noise hX t p x).coeFn_toLp
  · exact inner_derivL2 hk hX (max (∑ i, μ i) (∑ i, ν i)) μ ν (le_max_left _ _) (le_max_right _ _)

end MatrixChaos.Smooth
