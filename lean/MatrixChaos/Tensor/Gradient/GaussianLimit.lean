module

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! A sequence of jointly Gaussian centered variables converging almost surely converges in
(L^2). The characteristic functions of pairwise differences control their (L^2) distances. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace MatrixChaos.Tensor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem integral_mul_toLp {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ⟪hX.toLp X, hY.toLp Y⟫_ℝ = ∫ ω, X ω * Y ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω hx hy
  rw [hx, hy, real_inner_comm]
  rfl

/-- Products converge in expectation when both factors converge in (L^2). -/
theorem tendsto_integral_mul_of_tendsto_toLp {ι : Type*} {l : Filter ι}
    {X Y : ι → Ω → ℝ} {x y : Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 P) (hY : ∀ i, MemLp (Y i) 2 P)
    (hx : MemLp x 2 P) (hy : MemLp y 2 P)
    (hlimX : Tendsto (fun i => (hX i).toLp (X i)) l (𝓝 (hx.toLp x)))
    (hlimY : Tendsto (fun i => (hY i).toLp (Y i)) l (𝓝 (hy.toLp y))) :
    Tendsto (fun i => ∫ ω, X i ω * Y i ω ∂P) l (𝓝 (∫ ω, x ω * y ω ∂P)) := by
  simpa only [integral_mul_toLp] using hlimX.inner (𝕜 := ℝ) hlimY

private theorem centered_gaussian_char {X : Ω → ℝ}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) :
    (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P) =
      (Real.exp (-(‖hX.memLp_two.toLp X‖ ^ 2) / 2) : ℂ) := by
  have hv : Var[X; P] = ‖hX.memLp_two.toLp X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, integral_mul_toLp, variance_eq_integral hX.aemeasurable,
      hmean]
    simp only [sub_zero, pow_two]
  have h := charFun_gaussianReal (μ := 0) (v := Var[X; P].toNNReal) 1
  rw [← hmean, ← hX.map_eq_gaussianReal, charFun_apply_real,
    integral_map hX.aemeasurable (by fun_prop), hmean] at h
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  rw [h, Complex.ofReal_exp]
  congr 1
  have hv' : (Var[X; P].toNNReal : ℝ) = Var[X; P] := Real.coe_toNNReal _ (variance_nonneg _ _)
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_ofNat,
    Complex.ofReal_inj]
  rw [hv', hv]
  ring

variable [IsProbabilityMeasure P]

/-- Almost-sure limits of jointly Gaussian centered real sequences are (L^2) limits. -/
theorem gaussian_seq_memLp_tendsto_of_ae {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    MemLp Y 2 P ∧ Tendsto (fun n => eLpNorm (X n - Y) 2 P) atTop (𝓝 0) := by
  let Z (n : ℕ) := (hX.hasGaussianLaw_eval n).memLp_two.toLp (X n)
  let W (p : ℕ × ℕ) (ω : Ω) := X p.1 ω - X p.2 ω
  have hg (p : ℕ × ℕ) : HasGaussianLaw (W p) P := hX.hasGaussianLaw_fun_sub
  have hm (p : ℕ × ℕ) : ∫ ω, W p ω ∂P = 0 := by
    change ∫ ω, X p.1 ω - X p.2 ω ∂P = 0
    rw [integral_sub
      (hX.hasGaussianLaw_eval p.1).integrable (hX.hasGaussianLaw_eval p.2).integrable,
      hmean, hmean, sub_zero]
  have hc : Tendsto (fun p => ∫ ω, Complex.exp ((W p ω : ℂ) * Complex.I) ∂P)
      (atTop : Filter (ℕ × ℕ)) (𝓝 1) := by
    have h := tendsto_integral_filter_of_norm_le_const
      (μ := P) (l := (atTop : Filter (ℕ × ℕ)))
      (F := fun p ω => Complex.exp ((W p ω : ℂ) * Complex.I)) (f := fun _ => 1)
      (Eventually.of_forall fun p => by
        have := (hg p).aemeasurable
        exact (show AEMeasurable (fun ω => Complex.exp ((W p ω : ℂ) * Complex.I)) P
          by fun_prop).aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun p => Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I]⟩ ?_
    · simpa using h
    · rw [← prod_atTop_atTop_eq]
      filter_upwards [hlim] with ω hω
      have hw : Tendsto (fun p => W p ω) (atTop ×ˢ atTop) (𝓝 0) := by
        simpa only [W, sub_self, Function.comp_apply] using (hω.comp tendsto_fst).sub (hω.comp tendsto_snd)
      simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).mul_const Complex.I)
  have he (p : ℕ × ℕ) : (hg p).memLp_two.toLp (W p) = Z p.1 - Z p.2 :=
    MemLp.toLp_sub _ _
  simp_rw [fun p => centered_gaussian_char (hg p) (hm p), he, ← dist_eq_norm] at hc
  have hre : Tendsto (fun p : ℕ × ℕ => Real.exp (-(dist (Z p.1) (Z p.2) ^ 2) / 2))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_re, Complex.one_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hc
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (Z p.1) (Z p.2) ^ 2) atTop (𝓝 0) := by
    have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hre).const_mul (-2)
    have heq (p : ℕ × ℕ) : -2 * Real.log (Real.exp (-(dist (Z p.1) (Z p.2) ^ 2) / 2)) =
        dist (Z p.1) (Z p.2) ^ 2 := by rw [Real.log_exp]; ring
    simpa only [Function.comp_apply, heq, Real.log_one, mul_zero] using h
  have hC : CauchySeq Z := cauchySeq_iff_tendsto_dist_atTop_0.mpr (by
    simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
  have hae : (z : Ω → ℝ) =ᵐ[P] Y := by
    apply tendstoInMeasure_ae_unique (μ := P) (u := atTop) (f := X)
    · exact (tendstoInMeasure_of_tendsto_Lp hz).congr_left
        (fun n => (hX.hasGaussianLaw_eval n).memLp_two.coeFn_toLp)
    · exact tendstoInMeasure_of_tendsto_ae
        (fun n => (hX.hasGaussianLaw_eval n).memLp_two.aestronglyMeasurable) hlim
  have hY := (Lp.memLp z).ae_eq hae
  refine ⟨hY, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X
    (fun n => (hX.hasGaussianLaw_eval n).memLp_two) Y hY).mp ?_⟩
  rwa [show hY.toLp Y = z from Lp.ext (hY.coeFn_toLp.trans hae.symm)]

end MatrixChaos.Tensor
