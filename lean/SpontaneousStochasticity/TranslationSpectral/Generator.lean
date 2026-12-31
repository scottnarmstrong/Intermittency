module

public import SpontaneousStochasticity.TranslationSpectral.SpectralCalculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # The generator in cyclic coordinates

An L² limit of the orbit difference quotients lies in the closed cyclic
range. In the scalar L² space a subsequence converges almost everywhere,
where the derivative of the positive Fourier phase identifies the limit.
-/

public section

namespace SpontaneousStochasticity.TranslationSpectral

open MeasureTheory BoundedContinuousFunction Set Filter
open scoped ENNReal Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem tendsto_character_slope (e ξ : E) :
    Tendsto (fun t : ℝ => t⁻¹ • (innerProbChar (t • e) ξ - 1))
      (𝓝[≠] 0) (𝓝 (↑⟪ξ, e⟫ * Complex.I)) := by
  let a : ℂ := ↑⟪ξ, e⟫ * Complex.I
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * a) a 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const a
  have hd' : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * a)) a 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hd.cexp
  convert hd'.tendsto_slope_zero using 2 with t
  simp only [zero_add, Complex.ofReal_zero, zero_mul, Complex.exp_zero, innerProbChar_apply,
    real_inner_smul_right, Complex.ofReal_mul, a, mul_assoc]

variable (U : E → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ v, U 0 v = v) (hadd : ∀ x y v, U (x + y) v = U x (U y v))
  (hcont : ∀ f, Continuous fun x => U x f)

/-- Clause (iii) for a directional derivative. For a coordinate direction the
symbol is multiplication by `i ξⱼ`. -/
theorem unitarySpectralApply_generator (f g : H) (e : E)
    (hg : Tendsto (fun t : ℝ => t⁻¹ • (U (t • e) f - f)) (𝓝[≠] 0) (𝓝 g)) :
    ∃ hm : MemLp (fun ξ => ↑⟪ξ, e⟫ * Complex.I) 2
        (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure E),
      g = unitarySpectralApply U hzero hadd hcont f _ hm := by
  let μ : Measure E := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let J := unitaryCyclicIsometry U hzero hadd f (hcont f)
  let Q (t : ℝ) : Lp ℂ 2 μ := t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)
  have hJ (x : E) : J (shellCharacterLp μ x) = U x f :=
    unitaryCyclicIsometry_character U hzero hadd f (hcont f) x
  have hQ (t : ℝ) : J (Q t) = t⁻¹ • (U (t • e) f - f) := by
    change J (t⁻¹ • (shellCharacterLp μ (t • e) - shellCharacterLp μ 0)) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ (_ - _), map_smul, map_sub, hJ, hJ,
      hzero, ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hQlim : Tendsto (fun t : ℝ => J (Q t)) (𝓝[≠] 0) (𝓝 g) := hg.congr fun t => (hQ t).symm
  have hclosed : IsClosed (range J) := J.isometry.isUniformInducing.isComplete_range.isClosed
  obtain ⟨v, hv⟩ : g ∈ range J :=
    hclosed.mem_of_tendsto hQlim (.of_forall fun t => mem_range_self (Q t))
  have hlim : Tendsto Q (𝓝[≠] 0) (𝓝 v) :=
    J.isometry.tendsto_nhds_iff.mpr (hv ▸ hQlim)
  let a (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have ha : Tendsto a atTop (𝓝[≠] 0) := by
    refine tendsto_inf.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop),
      tendsto_principal.mpr (.of_forall fun n => ?_)⟩
    exact Set.mem_compl_singleton_iff.mpr (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
  obtain ⟨k, hk, hkv⟩ := (tendstoInMeasure_of_tendsto_Lp (hlim.comp ha)).exists_seq_tendsto_ae
  have hrep (n : ℕ) : (Q (a n) : E → ℂ) =ᵐ[μ]
      fun ξ => (a n)⁻¹ • (innerProbChar (a n • e) ξ - 1) := by
    unfold Q
    filter_upwards [Lp.coeFn_smul ((a n)⁻¹) (shellCharacterLp μ (a n • e) - shellCharacterLp μ 0),
      Lp.coeFn_sub (shellCharacterLp μ (a n • e)) (shellCharacterLp μ 0),
      ae_shellCharacterLp μ (a n • e), ae_shellCharacterLp μ 0] with ξ h₁ h₂ h₃ h₄
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, innerProbChar_zero]
    rfl
  have hae : (v : E → ℂ) =ᵐ[μ] fun ξ => ↑⟪ξ, e⟫ * Complex.I := by
    filter_upwards [ae_all_iff.2 hrep, hkv] with ξ hξ hξlim
    have hpt := (tendsto_character_slope e ξ).comp (ha.comp hk.tendsto_atTop)
    exact tendsto_nhds_unique hξlim (hpt.congr fun n => (hξ (k n)).symm)
  have hm := (memLp_congr_ae hae).mp (Lp.memLp v)
  refine ⟨hm, ?_⟩
  have he : v = hm.toLp _ := Lp.ext (hae.trans hm.coeFn_toLp.symm)
  calc
    g = J v := hv.symm
    _ = J (hm.toLp _) := congrArg J he
    _ = _ := rfl

end SpontaneousStochasticity.TranslationSpectral
