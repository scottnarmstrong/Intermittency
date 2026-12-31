module

public import MatrixChaos.Noise.CLT.Core
public import MatrixChaos.Frozen.Defs.sepM
public import MatrixChaos.Frozen.Defs.noiseCov
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Radon.Basic
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1

/-! # The characteristic function of the noise, for vector-valued test functions

`sections/10-pf-noise.tex:34–55` (Steps 1 and 4 of the proof of Theorem 4.6): for
`f_1, …, f_m ∈ C_c(ℝ^d)`, bounded `𝓕_s`-measurable `ζ` and `u ∈ ℝ^{m d²}`,
`E[ζ e^{i⟨u, ρ_t⁻¹ M_t(f)⟩}] → E[ζ e^{-⟨u, S u⟩/2}]`, `S = noiseCov … (ν ω) (dens ω)`. Apply Theorem
4.6's scalar case to `Φ = Σ_a Σ_{ij} u_{aij} f_a e_{ij}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace MatrixChaos.Noise

variable {d : ℕ}

theorem frob_gram_expand {m : ℕ} (u : Fin m × Fin d × Fin d → ℝ) (v : Fin m → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) :
    frob ((Matrix.of fun i j => ∑ a, u (a, i, j) * v a)ᵀ *
        (Matrix.of fun i j => ∑ a, u (a, i, j) * v a)) D =
      ∑ a, ∑ i, ∑ j, ∑ b, ∑ l, u (a, i, j) * u (b, i, l) * (v a * v b * D j l) := by
  simp only [frob_eq_sum_entries, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  conv_rhs => rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => ((((x.2, x.1.1.2), x.1.1.1.1), x.1.2), x.1.1.1.2),
    fun y => ((((y.1.1.2, y.2), y.1.1.1.2), y.1.2), y.1.1.1.1), fun x => rfl, fun y => rfl⟩ _ _
    fun x => by simp only [Equiv.coe_fn_mk]; ring

theorem quad_form_expand {m : ℕ} (u : Fin m × Fin d × Fin d → ℝ) (c : ℝ)
    (I : Fin m → Fin m → Fin d → Fin d → ℝ) :
    (u ⬝ᵥ (Matrix.of fun (p q : Fin m × Fin d × Fin d) => c *
      if p.2.1 = q.2.1 then I p.1 q.1 p.2.2 q.2.2 else 0) *ᵥ u) =
      c * ∑ a, ∑ i, ∑ j, ∑ b, ∑ l, u (a, i, j) * u (b, i, l) * I a b j l := by
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
    mul_zero, zero_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

theorem IsAdm.mono {R F R' F' : ℝ} {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsAdm R F Ψ) (hR : R ≤ R') (hF : F ≤ F') : IsAdm R' F' Ψ :=
  ⟨h.1, fun x => (h.2.1 x).trans hF, fun x hx => h.2.2 x fun hx' => hx
    (Metric.ball_subset_ball hR hx')⟩

theorem exists_isAdm {Ψ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hc : Continuous Ψ)
    (hs : HasCompactSupport Ψ) : ∃ R F : ℝ, 0 ≤ R ∧ 0 ≤ F ∧ IsAdm R F Ψ := by
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hfc : Continuous fun x => frobNorm (Ψ x) := by
    unfold frobNorm
    simp only [frob_eq_sum_entries]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => (hc.matrix_elem i j).mul (hc.matrix_elem i j))
  have hfs : HasCompactSupport fun x => frobNorm (Ψ x) :=
    hs.comp_left (g := frobNorm) (by simp [frobNorm, frob])
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hfs
  refine ⟨max r 0, max C 0, le_max_right _ _, le_max_right _ _, hc.measurable, fun x => ?_,
    fun x hx => ?_⟩
  · exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm ▸ hC x).trans (le_max_left _ _))
  · by_contra h
    exact hx (Metric.ball_subset_ball (le_max_left _ _) (hr (subset_tsupport _ h)))


theorem frob_smul_single (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (i j : Fin d) :
    frob (c • Matrix.single i j (1 : ℝ)) A = c * A i j := by
  simp [frob_eq_sum_entries, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ} (hX : IsSepNoise P X (1 / 2) (1 / 2) k₀)
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The quadratic form of `noiseCov` is `(c/d) ∫ tr(Φᵗ Φ Π) dν`, `Φ = Σ u_{aij} f_a e_{ij}`. -/
theorem quadForm_noiseCov {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hν : IsSymPosRadon ν dens)
    {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hfc : ∀ a, Continuous (f a))
    (hfs : ∀ a, HasCompactSupport (f a)) (u : EuclideanSpace ℝ (Fin m × Fin d × Fin d))
    (γ : ℝ) :
    u.ofLp ⬝ᵥ noiseCov d γ k₀ f ν dens *ᵥ u.ofLp =
      noiseConst d γ k₀ / d * ∫ x, frob ((Matrix.of fun i j => ∑ a, u.ofLp (a, i, j) * f a x)ᵀ *
        (Matrix.of fun i j => ∑ a, u.ofLp (a, i, j) * f a x)) (dens x) ∂ν := by
  have := hν.locallyFinite
  have hint (a b : Fin m) (j l : Fin d) :
      Integrable (fun x => f a x * f b x * dens x j l) ν :=
    hν.integrable_mul_apply (((hfc a).mul (hfc b)).integrable_of_hasCompactSupport
      ((hfs b).mul_left)) j l
  unfold noiseCov
  rw [quad_form_expand u.ofLp (noiseConst d γ k₀ / d)
    (fun a b j l => ∫ x, f a x * f b x * dens x j l ∂ν)]
  congr 1
  simp only [frob_gram_expand]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun i _ => integrable_finsetSum _
    fun j _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun l _ =>
      (hint a b j l).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _
    fun b _ => integrable_finsetSum _ fun l _ => (hint a b j l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _
    fun l _ => (hint a b j l).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun l _ => (hint a b j l).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint a b j l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]


/-- The characteristic function of the rescaled noise `ρ_t⁻¹ M_t(f)` against `𝓕_s`-measurable
bounded `ζ` converges to that of the Gaussian mixture with covariance `noiseCov`. -/
theorem tendsto_condExp_charFun_sepM (hd : 2 ≤ d) (hk : SatisfiesK2 k₀ 1 φ) (hrad : IsRadial φ)
    (hγ : (d : ℝ) ≤ β ^ 2) (hγ' : β ^ 2 < d * (d + 2) / 2)
    (hE' : IsJointVersion hX β E') {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hfc : ∀ a, Continuous (f a)) (hfs : ∀ a, HasCompactSupport (f a)) {ζ : Ω → ℝ} {s : ℝ≥0}
    (hζm : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) s] ζ)
    (hζb : ∃ C, ∀ ω, |ζ ω| ≤ C) (u : EuclideanSpace ℝ (Fin m × Fin d × Fin d)) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, (ζ ω : ℂ) * Complex.exp (((⟪u, WithLp.toLp 2
        fun p : Fin m × Fin d × Fin d => (noiseRho d (β ^ 2) t)⁻¹ *
          sepM E' t (f p.1) ω p.2.1 p.2.2⟫ : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∫ ω, (ζ ω : ℂ) * (Real.exp (-(u.ofLp ⬝ᵥ noiseCov d (β ^ 2) k₀ f (ν ω) (dens ω) *ᵥ
        u.ofLp) / 2) : ℂ) ∂P)) := by
  obtain ⟨C0, hC0⟩ := hζb
  set C : ℝ := max C0 0 + 1 with hCdef
  have hC : 0 < C := by positivity
  set Ψ : Fin m × Fin d × Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun p x => (u.ofLp p * f p.1 x) • Matrix.single p.2.1 p.2.2 (1 : ℝ) with hΨ
  set Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun x => ∑ p, Ψ p x with hΦ
  have hΦe (x : EuclideanSpace ℝ (Fin d)) : Φ x = Matrix.of fun i j => ∑ a, u.ofLp (a, i, j) * f a x := by
    ext i j
    simp [hΦ, hΨ, Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type,
      ite_and]
  have hΨc (p) : Continuous (Ψ p) := (continuous_const.mul (hfc p.1)).smul continuous_const
  have hΨs (p) : HasCompactSupport (Ψ p) := (hfs p.1).mono' fun x hx => by
    refine subset_tsupport _ (fun h => hx ?_)
    simp [hΨ, h]
  choose R F hR hF hadm using fun p => exists_isAdm (hΨc p) (hΨs p)
  have hadm' (p) (_ : p ∈ Finset.univ) : IsAdm (∑ p, R p) (∑ p, F p) (Ψ p) :=
    (hadm p).mono (Finset.single_le_sum (fun q _ => hR q) (Finset.mem_univ p))
      (Finset.single_le_sum (fun q _ => hF q) (Finset.mem_univ p))
  have hΦc : Continuous Φ := continuous_finsetSum _ fun p _ => hΨc p
  have hΦs : HasCompactSupport Φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (∑ p, R p)) fun x hx => Finset.sum_eq_zero fun p _ => (hadm p).2.2 x fun hx' => hx ?_
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball
      (Finset.single_le_sum (fun q _ => hR q) (Finset.mem_univ p)) hx')
  obtain ⟨R1, F1, hR1, hF1, hΦadm⟩ := exists_isAdm hΦc hΦs
  have hζ'm : StronglyMeasurable[augmentedFiltration P X
      (fun t => measurable_pi_iff.2 (hX.measurable t)) s] fun ω => ((ζ ω * C⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp_stronglyMeasurable (hζm.mul_const _)
  have hζ' : ∀ ω, ‖((ζ ω * C⁻¹ : ℝ) : ℂ)‖ ≤ 1 := fun ω => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hC),
      ← div_eq_mul_inv, div_le_one hC]
    exact (hC0 ω).trans (by rw [hCdef]; linarith [le_max_left C0 0])
  have core := tendsto_integral_mul_exp_funPairing hX hd hk hrad hγ hγ' hE' hν hΦc hΦs hΦadm hR1
    hζ'm hζ'
  have hsepM (t : ℝ≥0) (ω : Ω) (a : Fin m) (i j : Fin d) :
      sepM E' t (f a) ω i j = ∫ x, f a x * E' t ω x i j := by
    simp [sepM, matrixIntegral]
  have hident (t : ℝ≥0) : ∀ᵐ ω ∂P, (⟪u, WithLp.toLp 2
      fun p : Fin m × Fin d × Fin d => (noiseRho d (β ^ 2) t)⁻¹ *
        sepM E' t (f p.1) ω p.2.1 p.2.2⟫ : ℝ) =
      (noiseRho d (β ^ 2) t)⁻¹ * funPairing Φ (E' t ω) := by
    filter_upwards [funPairing_sum_ae hX hd hk hE' Finset.univ hadm' t] with ω h
    have h1 : funPairing Φ (E' t ω) = ∑ p, u.ofLp p * sepM E' t (f p.1) ω p.2.1 p.2.2 := by
      rw [show funPairing Φ (E' t ω) = funPairing (fun x => ∑ p, Ψ p x) (E' t ω) from rfl, h]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [funPairing, hΨ, frob_smul_single, hsepM, ← integral_const_mul, mul_assoc]
    rw [h1, Finset.mul_sum]
    simp only [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hV (ω : Ω) : u.ofLp ⬝ᵥ noiseCov d (β ^ 2) k₀ f (ν ω) (dens ω) *ᵥ u.ofLp =
      noiseConst d (β ^ 2) k₀ / d * ∫ x, frob ((Φ x)ᵀ * Φ x) (dens ω x) ∂ν ω := by
    rw [quadForm_noiseCov (hν.1 ω) hfc hfs u]
    simp only [hΦe]
  have hCc : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
  have e1 (g : Ω → ℂ) : ∫ ω, (ζ ω : ℂ) * g ω ∂P = C * ∫ ω, ((ζ ω * C⁻¹ : ℝ) : ℂ) * g ω ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    push_cast
    field_simp
  have := core.const_mul (C : ℂ)
  simp only [← e1] at this
  simp only [hV]
  refine this.congr fun t => ?_
  exact integral_congr_ae ((hident t).mono fun ω h => by simp only [h])

end MatrixChaos.Noise
