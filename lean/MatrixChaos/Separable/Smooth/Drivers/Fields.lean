module

public import MatrixChaos.Separable.Smooth.Drivers.MultiDeriv
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Separable.Smooth.Drivers.L2Fields
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Separable.KernelEst.K2
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # The derivative fields `X^μ` of separable noise

For separable noise `X` with a (K2) kernel there are fields `X^μ`, `μ : Fin d → ℕ`, with
`X^0 = X`, jointly Gaussian, continuous in `t`, with
`E[X^μ_t(x)_ij X^ν_{t'}(y)_kl] = 𝖢_ijkl ∫_0^{t∧t'} (-1)^{|ν|} e^{s|μ+ν|} ∂^{μ+ν}k₀(e^s(x-y)) ds`,
and `X^{μ+e_i}` the mean-square derivative of `X^μ` in the `i`-th direction. The paper defines
`X^μ` from a white noise representation of `X` (`sections/08-pf-separable.tex:20`); here they are
built on the probability space of any given noise.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Smooth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Over a time interval the derivative of the kernel changes by at most a multiple of the
length of the interval, uniformly in space. -/
theorem abs_derivKernel_sub_le {κ₀ : ℝ} (hk₀ : SatisfiesK2 k₀ κ₀ φ) (α : Fin d → ℕ) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ z,
      |derivKernel k₀ α t z - derivKernel k₀ α s z| ≤ M * (t - s) := by
  obtain ⟨C, hC⟩ := exists_abs_multiPDeriv_k2_le hk₀ α
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨Real.exp (T * (∑ i, α i : ℕ)) * C, by positivity, fun s t _ hst htT z => ?_⟩
  have hi (a b : ℝ) :=
    (continuous_derivKernel_integrand (Separable.contDiff_of_satisfiesK2 hk₀) α z).intervalIntegrable
    (μ := volume) a b
  rw [derivKernel, derivKernel, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
    ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.2 hst)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  rw [Set.uIoc_of_le hst] at hr
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (hC _) (abs_nonneg _) (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_right (hr.2.trans htT) (Nat.cast_nonneg _)

private theorem lintegral_enorm_rpow_four_of_gaussian {f : Ω → ℝ} (hf : HasGaussianLaw f P)
    (h0 : ∫ ω, f ω ∂P = 0) :
    ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂P = ENNReal.ofReal ((∫ ω, f ω ^ 2 ∂P) ^ 2) *
      ∫⁻ y, ‖y‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) := by
  have := hf.isProbabilityMeasure
  set v : ℝ := ∫ ω, f ω ^ 2 ∂P
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have hmap : P.map f = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [hf.map_eq_gaussianReal, h0, gaussianReal_map_const_mul, mul_zero, mul_one,
      variance_of_integral_eq_zero hf.aemeasurable h0]
    congr 1
    ext
    simp [v, Real.sq_sqrt hv, max_eq_left (show 0 ≤ ∫ ω, f ω ^ 2 ∂P from hv)]
  have hm : Measurable fun y : ℝ => ‖y‖ₑ ^ (4 : ℝ) := by fun_prop
  have hs : ‖Real.sqrt v‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (v ^ 2) := by
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, show 4 = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt hv]
  calc ∫⁻ ω, ‖f ω‖ₑ ^ (4 : ℝ) ∂P = ∫⁻ y, ‖y‖ₑ ^ (4 : ℝ) ∂(P.map f) :=
        (lintegral_map' hm.aemeasurable hf.aemeasurable).symm
    _ = ∫⁻ y, ‖Real.sqrt v * y‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) := by
        rw [hmap, lintegral_map hm (measurable_const_mul _)]
    _ = _ := by
        simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num)]
        rw [lintegral_const_mul _ hm, hs]

/-- **Derivative fields** of separable noise with a (K2) kernel. -/
theorem exists_derivFields (hk₀ : SatisfiesK2 k₀ 1 φ) (hX : IsSepNoise P X σS2 σΩ2 k₀) :
    ∃ Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      Xd 0 = X ∧
      (∀ μ t x, Measurable fun ω => Xd μ t ω x) ∧
      (∀ μ ω x, Continuous fun t => Xd μ t ω x) ∧
      IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        fun ω => Xd p.1 p.2.1 ω p.2.2) P ∧
      (∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
        isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
          (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
            multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y))) ∧
      ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
          h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
        (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x) := by
  classical
  have := hX.gaussian.isProbabilityMeasure
  obtain ⟨Z, h0, hcov, hder, hcen, hgauss, -⟩ := exists_derivL2 hk₀ hX
  have hZm (μ t p x) : Measurable (Z μ t p x) := (Lp.stronglyMeasurable _).measurable
  have hmod : ∀ μ x p, ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t => Y t ω) ∧ ∀ t, Y t =ᵐ[P] Z μ t p x := by
    intro μ x p
    refine Kolmogorov.exists_continuous_modification_nnreal (fun t => hZm μ t p x)
      (p := 4) (q := 2) (by norm_num) (by norm_num) fun T => ?_
    obtain ⟨M, hM0, hM⟩ := abs_derivKernel_sub_le hk₀ (μ + μ) T
    set c : ℝ := isoTensor d σS2 σΩ2 p.1 p.2 p.1 p.2
    set m4 := ∫⁻ y, ‖y‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)
    have hm4 : m4 ≠ ∞ := by
      have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
      have h' := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 4) (by norm_num) (by simp) h
      simpa [m4] using h'.ne
    refine ⟨((|c| * M) ^ 2).toNNReal * m4.toNNReal, fun s hs t ht => ?_⟩
    wlog hst : s ≤ t generalizing s t
    · rw [edist_comm s t]
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) (this t ht s hs (le_of_not_ge hst))
      rw [← enorm_neg, neg_sub]
    set D := Z μ s p x - Z μ t p x
    have hD : (fun ω => Z μ s p x ω - Z μ t p x ω) =ᵐ[P] D := (Lp.coeFn_sub _ _).symm
    have hg : HasGaussianLaw (fun ω => Z μ s p x ω - Z μ t p x ω) P :=
      hgauss.hasGaussianLaw_sub (s := (μ, s, p, x)) (t := (μ, t, p, x))
    have hint (a : ℝ≥0) : Integrable (Z μ a p x) P := (Lp.memLp _).integrable (by norm_num)
    have hmean : ∫ ω, Z μ s p x ω - Z μ t p x ω ∂P = 0 := by
      rw [integral_sub (hint s) (hint t), hcen, hcen, sub_zero]
    have hvar : ∫ ω, (Z μ s p x ω - Z μ t p x ω) ^ 2 ∂P =
        c * (-1) ^ (∑ a, μ a) * (derivKernel k₀ (μ + μ) t 0 - derivKernel k₀ (μ + μ) s 0) := by
      have h1 : ∫ ω, (Z μ s p x ω - Z μ t p x ω) ^ 2 ∂P = ⟪D, D⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae (hD.mono fun ω h => ?_)
        simp only [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [h1]
      simp only [D, inner_sub_left, inner_sub_right, hcov, derivCov, min_self, min_eq_left hst,
        min_eq_right hst]
      simp only [sub_self x, c]
      ring
    have hbound : ∫ ω, (Z μ s p x ω - Z μ t p x ω) ^ 2 ∂P ≤ |c| * M * ((t : ℝ) - s) := by
      rw [hvar]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_neg_one_pow, mul_one, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hM s t s.coe_nonneg (NNReal.coe_le_coe.2 hst) (NNReal.coe_le_coe.2 ht) 0) (abs_nonneg _)
    have hv0 : 0 ≤ ∫ ω, (Z μ s p x ω - Z μ t p x ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    have hed : edist s t ^ (2 : ℝ) = ENNReal.ofReal (((t : ℝ) - s) ^ 2) := by
      have h : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      rw [edist_dist, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg h,
        ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.rpow_two]
    rw [lintegral_enorm_rpow_four_of_gaussian hg hmean, hed, ENNReal.coe_mul,
      ENNReal.coe_toNNReal hm4]
    rw [mul_right_comm]
    refine mul_le_mul_left ?_ _
    change _ ≤ ENNReal.ofReal ((|c| * M) ^ 2) * _
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hv0 hbound 2)
  choose Y hYm hYc hYae using hmod
  let Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun μ t ω x => if μ = 0 then X t ω x else Matrix.of fun i j => Y μ x (i, j) t ω
  have hXd0 : Xd 0 = X := by
    funext t ω x
    exact ite_eq_left rfl
  have hXd (μ) (hμ : μ ≠ 0) (t ω x) : Xd μ t ω x = Matrix.of fun i j => Y μ x (i, j) t ω :=
    ite_eq_right hμ
  have hae (μ t x) (i j : Fin d) : (fun ω => Xd μ t ω x i j) =ᵐ[P] Z μ t (i, j) x := by
    by_cases hμ : μ = 0
    · subst hμ
      rw [hXd0]
      exact (h0 t (i, j) x).symm
    · simp only [hXd μ hμ, Matrix.of_apply]
      exact hYae μ x (i, j) t
  refine ⟨Xd, hXd0, fun μ t x => ?_, fun μ ω x => ?_, ?_, ?_, ?_⟩
  · by_cases hμ : μ = 0
    · subst hμ
      rw [hXd0]
      exact hX.measurable t x
    · simp only [hXd μ hμ]
      exact Measurable.of_eval fun i => Measurable.of_eval fun j => hYm μ x (i, j) t
  · by_cases hμ : μ = 0
    · subst hμ
      rw [hXd0]
      exact hX.continuous ω x
    · simp only [hXd μ hμ]
      exact continuous_matrix fun i j => hYc μ x (i, j) ω
  · have hs : IsGaussianProcess (fun a : (Fin d → ℕ) × ℝ≥0 × (Fin d × Fin d) ×
        EuclideanSpace ℝ (Fin d) => fun ω => Xd a.1 a.2.1 ω a.2.2.2 a.2.2.1.1 a.2.2.1.2) P :=
      hgauss.congr fun a => (hae _ _ _ _ _).symm
    have hm : IsGaussianProcess (E := Fin d → Fin d → ℝ)
        (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          fun ω => Xd p.1 p.2.1 ω p.2.2) P := by
      refine hs.of_isGaussianProcess fun a => ?_
      let I := Finset.univ.image fun q : Fin d × Fin d => (a.1, a.2.1, q, a.2.2)
      have hI (i j : Fin d) : (a.1, a.2.1, (i, j), a.2.2) ∈ I :=
        Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩
      exact ⟨I, ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj ⟨_, hI i j⟩, fun ω => rfl⟩
    exact hm
  · intro μ ν t t' x y i j k l
    have h1 : ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
        ⟪Z μ t (i, j) x, Z ν t' (k, l) y⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae μ t x i j, hae ν t' y k l] with ω ha hb
      rw [ha, hb, real_inner_comm]
      rfl
    rw [h1, hcov, derivCov, derivKernel, ← intervalIntegral.integral_const_mul
      ((-1 : ℝ) ^ (∑ a, ν a))]
    simp only [mul_assoc]
  · intro μ i t x
    refine ⟨fun a b => (Lp.memLp _).ae_eq (hae _ t x a b).symm, fun a b => ?_⟩
    have hd := (hder μ i t (a, b) x).tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero] at hd
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hd).congr fun r => ?_
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r⁻¹ (Z μ t (a, b) (x + r • EuclideanSpace.single i 1) -
        Z μ t (a, b) x),
      Lp.coeFn_sub (Z μ t (a, b) (x + r • EuclideanSpace.single i 1)) (Z μ t (a, b) x),
      hae μ t (x + r • EuclideanSpace.single i 1) a b, hae μ t x a b,
      hae (μ + Pi.single i 1) t x a b] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, h1, Pi.smul_apply, h2, smul_eq_mul, Matrix.smul_apply,
      Matrix.sub_apply, h3, h4, h5]

end MatrixChaos.Smooth
