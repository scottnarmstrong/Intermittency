module

public import MatrixChaos.Frozen.Defs.IsWhiteNoise
public import MatrixChaos.Frozen.Defs.whiteNoiseKernel
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
import MatrixChaos.Common.Kolmogorov.Modification
import MatrixChaos.Fields.Exist.GaussianField
import MatrixChaos.Fields.WhiteNoise.Kernel
import MatrixChaos.Kernel.K2
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.exists_isSepNoise_whiteNoise`.

At a fixed point `x` the entries of `𝐖(whiteNoiseKernel φ t x)` have Gaussian increments of
variance proportional to the time increment, so they have versions continuous in `t`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

open Fields

variable {d : ℕ}

/-- The fourth moment of a centred real Gaussian variable is a constant times its squared
variance. -/
private theorem whiteNoise_fourthMoment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} :
    ∃ A : ℝ≥0, ∀ Z : Ω → ℝ, HasGaussianLaw Z P → ∫ ω, Z ω ∂P = 0 →
      ∫⁻ ω, ‖Z ω‖ₑ ^ 4 ∂P = A * ENNReal.ofReal (∫ ω, Z ω * Z ω ∂P) ^ 2 := by
  have hA : ∫⁻ z : ℝ, ‖z‖ₑ ^ 4 ∂gaussianReal 0 1 ≠ ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := ((4 : ℝ≥0) : ℝ≥0∞))
      (by norm_num) ENNReal.coe_ne_top
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
    rw [ENNReal.coe_toReal, NNReal.coe_ofNat] at h
    simp_rw [ENNReal.rpow_ofNat, id_eq] at h
    exact h.ne
  refine ⟨(∫⁻ z : ℝ, ‖z‖ₑ ^ 4 ∂gaussianReal 0 1).toNNReal, fun Z hZ hZ0 => ?_⟩
  have hZm : AEMeasurable Z P := hZ.aemeasurable
  have hv : Var[Z; P] = ∫ ω, Z ω * Z ω ∂P := by
    rw [variance_of_integral_eq_zero hZm hZ0]
    simp_rw [sq]
  have hv0 : 0 ≤ ∫ ω, Z ω * Z ω ∂P := integral_nonneg fun ω => mul_self_nonneg _
  have hmap : (gaussianReal 0 1).map (Real.sqrt (∫ ω, Z ω * Z ω ∂P) * ·) =
      P.map Z := by
    rw [hZ.map_eq_gaussianReal, hZ0, hv, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hv0, hv0])
  rw [← lintegral_map' (f := fun z : ℝ => ‖z‖ₑ ^ 4) (by fun_prop) hZm, ← hmap,
    lintegral_map (by fun_prop) (by fun_prop), ENNReal.coe_toNNReal hA]
  simp_rw [enorm_mul, mul_pow]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm,
    Real.enorm_of_nonneg (Real.sqrt_nonneg _), show 4 = 2 * 2 by rfl,
    pow_mul (ENNReal.ofReal _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hv0]

/-- Definition 4.2, last sentence (`01-statements.tex:342`), the white-noise realization: if `k₀`
satisfies (K2) with `κ₀ = 1` and data `φ`, and `𝐖` is a white noise with values in `sl(d)` and
covariance `𝖢`, then `X_t(x) := ∫_0^t ∫ e^{sd/2} φ(e^s(x - z)) 𝐖(dz, ds)` has a version which is a
noise as in Definition 4.2 (continuous in `t`, with the covariance (e.sep.noise) for the kernel
`k₀`). -/
theorem exists_isSepNoise_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    {W : (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsWhiteNoise P W σS2 σΩ2) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ,
      IsSepNoise P X σS2 σΩ2 k₀ ∧
        ∀ t x, (fun ω => X t ω x) =ᵐ[P] W (whiteNoiseKernel φ t x) := by
  -- the signs of the variances are already encoded in the existence of `W`
  let V := EuclideanSpace ℝ (Fin d)
  let g (t : ℝ≥0) (x : V) : {f // MemLp f 2 (whiteNoiseMeasure d)} :=
    ⟨whiteNoiseKernel φ t x, memLp_whiteNoiseKernel hk₀ t x⟩
  have hW' : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun f : {f // MemLp f 2 (whiteNoiseMeasure d)} => W f.1) P := hW.gaussian
  have hG : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : ℝ≥0 × V => W (g p.1 p.2).1) P :=
    hW'.comp_right fun p : ℝ≥0 × V => g p.1 p.2
  have hcov (t t' : ℝ≥0) (x y : V) (i j k l : Fin d) :
      ∫ ω, W (g t x).1 ω i j * W (g t' y).1 ω k l ∂P =
        isoTensor d σS2 σΩ2 i j k l * kernelK k₀ (min t t') x y := by
    rw [hW.cov _ _ (g t x).2 (g t' y).2, integral_whiteNoiseKernel_mul hk₀]
  have hmod (x : V) (i j : Fin d) : ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧
      (∀ ω, Continuous fun t => Z t ω) ∧ ∀ t, Z t =ᵐ[P] fun ω => W (g t x).1 ω i j := by
    have hm (t : ℝ≥0) : Measurable fun ω => W (g t x).1 ω i j :=
      (continuous_id.matrix_elem i j).measurable.comp (hW.measurable _ (g t x).2)
    have hL2 (t : ℝ≥0) : MemLp (fun ω => W (g t x).1 ω i j) 2 P :=
      (((hG.hasGaussianLaw_eval (t, x)).map_fun
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
          (ContinuousLinearMap.proj i))).memLp_two :)
    obtain ⟨A, hA⟩ := whiteNoise_fourthMoment (P := P)
    let c : ℝ := |isoTensor d σS2 σΩ2 i j i j|
    refine Kolmogorov.exists_continuous_modification_nnreal hm (p := (4 : ℕ)) (q := (2 : ℕ))
      (by norm_num) (by norm_num) fun _ => ⟨A * c.toNNReal ^ 2, fun s _ t _ => ?_⟩
    have hsub : HasGaussianLaw (fun ω => W (g s x).1 ω i j - W (g t x).1 ω i j) P :=
      ((hG.hasGaussianLaw_fun_sub (s := (s, x)) (t := (t, x))).map_fun
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
          (ContinuousLinearMap.proj i)) :)
    have h0 : ∫ ω, (W (g s x).1 ω i j - W (g t x).1 ω i j) ∂P = 0 := by
      rw [integral_sub ((hL2 s).integrable one_le_two) ((hL2 t).integrable one_le_two),
        hW.centred _ (g s x).2, hW.centred _ (g t x).2, sub_zero]
    have hk (r : ℝ≥0) : kernelK k₀ r x x = r := by
      simp [kernelK, Kernel.k2_apply_zero hk₀]
    have hvar : ∫ ω, (W (g s x).1 ω i j - W (g t x).1 ω i j) *
          (W (g s x).1 ω i j - W (g t x).1 ω i j) ∂P =
        isoTensor d σS2 σΩ2 i j i j * dist s t := by
      have hint (a b : ℝ≥0) :
          Integrable (fun ω => W (g a x).1 ω i j * W (g b x).1 ω i j) P :=
        (hL2 a).integrable_mul (hL2 b)
      simp_rw [sub_mul, mul_sub]
      rw [integral_sub, integral_sub (hint s s) (hint s t),
        integral_sub (hint t s) (hint t t)]
      · simp only [hcov, hk, min_self, min_comm t s, NNReal.coe_min, NNReal.dist_eq]
        rcases le_total (s : ℝ) t with hst | hst
        · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.2 hst)]
          ring
        · rw [min_eq_right hst, abs_of_nonneg (sub_nonneg.2 hst)]
          ring
      · exact (hint s s).sub (hint s t)
      · exact (hint t s).sub (hint t t)
    simp_rw [ENNReal.rpow_natCast]
    rw [hA _ hsub h0, hvar, ENNReal.coe_mul, ENNReal.coe_pow, mul_assoc, ← mul_pow]
    gcongr
    rw [edist_dist, ← ENNReal.ofReal.eq_1, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  choose Z hZm hZc hZa using hmod
  let X (t : ℝ≥0) (ω : Ω) (x : V) : Matrix (Fin d) (Fin d) ℝ :=
    fieldTraceProjection (Matrix.of fun i j => Z x i j t ω)
  have hX (t : ℝ≥0) (x : V) : (fun ω => X t ω x) =ᵐ[P] W (g t x).1 := by
    filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hZa x i j t] with ω hω
    have h : (Matrix.of fun i j => Z x i j t ω) = W (g t x).1 ω := Matrix.ext hω
    simp [X, h, fieldTraceProjection, hW.traceless _ (g t x).2]
  have hXe (t : ℝ≥0) (x : V) (i j : Fin d) :
      (fun ω => X t ω x i j) =ᵐ[P] fun ω => W (g t x).1 ω i j :=
    (hX t x).mono fun ω h => congrFun (congrFun h i) j
  refine ⟨X, ⟨fun t x => ?_, ?_, fun t x i j => ?_, fun ω x => ?_,
    fun t ω x => trace_fieldTraceProjection hd _, fun t t' x y i j k l => ?_⟩, hX⟩
  · exact continuous_fieldTraceProjection.measurable.comp
      (Measurable.of_eval fun i => Measurable.of_eval fun j => hZm x i j t)
  · exact IsGaussianProcess.congr (E := Fin d → Fin d → ℝ) hG fun p => (hX p.1 p.2).symm
  · exact (integral_congr_ae (hXe t x i j)).trans (hW.centred _ (g t x).2 i j)
  · exact continuous_fieldTraceProjection.comp (continuous_matrix fun i j => hZc x i j ω)
  · exact (integral_congr_ae ((hXe t x i j).mul (hXe t' y k l))).trans (hcov t t' x y i j k l)

end MatrixChaos.Provider
