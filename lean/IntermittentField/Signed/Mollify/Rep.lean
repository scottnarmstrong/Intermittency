module

public import IntermittentField.Signed.Mollify.Test
import IntermittentField.Signed.Mollify.Decay
import IntermittentField.Signed.Dual.Fourier
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L2Space
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# Riesz representation of a bounded functional on `H^s` test functions

A real-linear functional `T` on `SgmolTest O` with `|T f| ≤ C ‖f‖_{H^s}` is given by an `L²` function `Z`:
`T f = Re ∫ conj Z · J^s f`, where `J^s f = (1+|ξ|²)^{s/2} 𝓕f` (`sgmol_riesz`). The proof is Hahn–Banach on
the range of `J^s` in the real Hilbert space `L²(ℝ^d; ℂ)` and the Riesz theorem. This representation makes
the mollified functional `x ↦ T(ρ_ε(x - ·))` a Fourier integral (`Smooth.lean`).
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform SpontaneousStochasticity

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The Bessel-weighted Fourier transform `J^s f = (1+|ξ|²)^{s/2} 𝓕 f`. -/
@[expose] noncomputable def sgmolJ (s : ℝ) (f : E → ℝ) (ξ : E) : ℂ :=
  (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * 𝓕 (fun x ↦ (f x : ℂ)) ξ

/-- `𝓕` of a real-linear combination of integrable functions. -/
theorem sgmol_fourier_comb {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) (a b : ℝ) (ξ : E) :
    𝓕 (fun x ↦ (((a • f + b • g) x : ℝ) : ℂ)) ξ =
      (a : ℂ) * 𝓕 (fun x ↦ (f x : ℂ)) ξ + (b : ℂ) * 𝓕 (fun x ↦ (g x : ℂ)) ξ := by
  simp only [Real.fourier_eq]
  have hf' : Integrable (fun x : E ↦ (f x : ℂ)) := hf.ofReal
  have hg' : Integrable (fun x : E ↦ (g x : ℂ)) := hg.ofReal
  have h1 := (Real.fourierIntegral_convergent_iff ξ).2 hf'
  have h2 := (Real.fourierIntegral_convergent_iff ξ).2 hg'
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul (a : ℂ)) (h2.const_mul (b : ℂ))]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [Circle.smul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `J^s f ∈ L²` for a test function `f`. -/
theorem sgmolJ_memLp (s : ℝ) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    MemLp (sgmolJ s f) 2 volume := by
  have := sgmol_memLp_fourier hf hc 0 s
  simp only [pow_zero, one_mul] at this
  exact this

/-- `J^s` is real-linear on integrable functions. -/
theorem sgmolJ_comb (s : ℝ) {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g) (a b : ℝ) :
    sgmolJ s (a • f + b • g) = fun ξ ↦ (a : ℂ) * sgmolJ s f ξ + (b : ℂ) * sgmolJ s g ξ := by
  funext ξ
  rw [sgmolJ, sgmol_fourier_comb hf hg]
  simp only [sgmolJ]
  ring

/-- `‖J^s f‖_{L²}` is an `H^s` bound of a test function. -/
theorem sgmol_hasSobolevNormLE_J (s : ℝ) {f : E → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) :
    HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ f (WithLp.toLp 2 y))
      ‖(sgmolJ_memLp s hf hc).toLp (sgmolJ s f)‖ := by
  have h1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  have h2 : MemLp f 2 := hf.continuous.memLp_of_hasCompactSupport hc
  rw [sgdual_hasSobolevNormLE_iff s h1 h2]
  refine ⟨norm_nonneg _, le_of_eq ?_⟩
  rw [ofReal_norm, Lp.enorm_def, ← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [(sgmolJ_memLp s hf hc).coeFn_toLp] with ξ h
  rw [h, sgmolJ, enorm_mul, mul_pow]
  congr 1
  have hw : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by positivity
  rw [← ofReal_norm (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg hw,
    ← ENNReal.ofReal_pow hw, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (s / 2)) 2,
    ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring

/-- The real vector space `SgmolTest O`. -/
private def sgmolSub (O : Set E) : Submodule ℝ (E → ℝ) where
  carrier := SgmolTest O
  add_mem' := fun {f g} hf hg ↦ by simpa using SgmolTest.comb hf hg 1 1
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c f hf ↦ by simpa using SgmolTest.comb hf hf c 0

/-- `f ↦ J^s f` as a real-linear map into the real Hilbert space `L²(ℝ^d; ℂ)`. -/
private noncomputable def sgmolJL (s : ℝ) (O : Set E) :
    sgmolSub O →ₗ[ℝ] Lp ℂ 2 (volume : Measure E) where
  toFun f := (sgmolJ_memLp s f.2.1 f.2.2.1).toLp (sgmolJ s f.1)
  map_add' f g := by
    refine Lp.ext ?_
    have hf := f.2
    have hg := g.2
    filter_upwards [(sgmolJ_memLp s (f + g).2.1 (f + g).2.2.1).coeFn_toLp,
      (sgmolJ_memLp s f.2.1 f.2.2.1).coeFn_toLp, (sgmolJ_memLp s g.2.1 g.2.2.1).coeFn_toLp,
      Lp.coeFn_add ((sgmolJ_memLp s f.2.1 f.2.2.1).toLp (sgmolJ s f.1))
        ((sgmolJ_memLp s g.2.1 g.2.2.1).toLp (sgmolJ s g.1))] with ξ h1 h2 h3 h4
    rw [h4, Pi.add_apply, h2, h3]
    have := congrFun (sgmolJ_comb s (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2.1)
      (g.2.1.continuous.integrable_of_hasCompactSupport g.2.2.1) 1 1) ξ
    simp only [one_smul, Complex.ofReal_one, one_mul] at this
    exact h1.trans this
  map_smul' c f := by
    rw [RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [(sgmolJ_memLp s (c • f).2.1 (c • f).2.2.1).coeFn_toLp,
      (sgmolJ_memLp s f.2.1 f.2.2.1).coeFn_toLp,
      Lp.coeFn_smul c ((sgmolJ_memLp s f.2.1 f.2.2.1).toLp (sgmolJ s f.1))] with ξ h1 h2 h3
    rw [h3, Pi.smul_apply, h2]
    have := congrFun (sgmolJ_comb s (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2.1)
      (f.2.1.continuous.integrable_of_hasCompactSupport f.2.2.1) c 0) ξ
    simp only [zero_smul, add_zero, Complex.ofReal_zero, zero_mul] at this
    refine h1.trans (this.trans ?_)
    simp [Complex.real_smul]

/-- **Riesz representation** of a bounded functional on `H^s` test functions: `T f = Re ∫ conj Z · J^s f`
for some `Z ∈ L²(ℝ^d; ℂ)`. -/
theorem sgmol_riesz {s : ℝ} {O : Set E} {T : (E → ℝ) → ℝ} (hT : SgmolBounded s O T) :
    ∃ Z : E → ℂ, MemLp Z 2 volume ∧ ∀ f ∈ SgmolTest O,
      T f = (∫ ξ, starRingEnd ℂ (Z ξ) * sgmolJ s f ξ).re := by
  obtain ⟨hlin, C, hC⟩ := hT
  let J := sgmolJL s O
  let T' : sgmolSub O →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ T f.1
      map_add' := fun f g ↦ by simpa using hlin f.1 f.2 g.1 g.2 1 1
      map_smul' := fun c f ↦ by simpa using hlin f.1 f.2 f.1 f.2 c 0 }
  have hb : ∀ f : sgmolSub O, |T' f| ≤ max C 0 * ‖J f‖ := fun f ↦
    (hC f.1 f.2 _ (sgmol_hasSobolevNormLE_J s f.2.1 f.2.2.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hker : LinearMap.ker J ≤ LinearMap.ker T' := fun f hf ↦ by
    have h0 : J f = 0 := hf
    have := hb f
    rw [h0, norm_zero, mul_zero] at this
    exact LinearMap.mem_ker.2 (abs_nonpos_iff.1 this)
  let ℓ : LinearMap.range J →ₗ[ℝ] ℝ :=
    (Submodule.liftQ _ T' hker).comp J.quotKerEquivRange.symm.toLinearMap
  have hℓ : ∀ f : sgmolSub O, ℓ ⟨J f, LinearMap.mem_range_self J f⟩ = T' f := fun f ↦ by
    simp [ℓ, LinearMap.quotKerEquivRange_symm_apply_image]
  let ℓc : LinearMap.range J →L[ℝ] ℝ := ℓ.mkContinuous (max C 0) (fun v ↦ by
    obtain ⟨f, hf⟩ := v.2
    have hv : v = ⟨J f, LinearMap.mem_range_self J f⟩ := Subtype.ext hf.symm
    rw [hv, hℓ f, Real.norm_eq_abs]
    exact (hb f))
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (LinearMap.range J) ℓc
  let Zr := (InnerProductSpace.toDual ℝ (Lp ℂ 2 (volume : Measure E))).symm g
  refine ⟨Zr, Lp.memLp Zr, fun f hf ↦ ?_⟩
  let fS : sgmolSub O := ⟨f, hf⟩
  have e1 : T f = g (J fS) := by
    have := hg ⟨J fS, LinearMap.mem_range_self J fS⟩
    rw [this]
    exact (hℓ fS).symm
  have e2 : g (J fS) = @inner ℝ _ _ Zr (J fS) := (InnerProductSpace.toDual_symm_apply).symm
  have hZc : MemLp (fun ξ ↦ starRingEnd ℂ (Zr ξ)) 2 volume := (Lp.memLp Zr).star
  have hint : Integrable (fun ξ ↦ starRingEnd ℂ (Zr ξ) * sgmolJ s f ξ) volume :=
    hZc.integrable_mul (sgmolJ_memLp s hf.1 hf.2.1)
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [e1, e2, MeasureTheory.L2.inner_def, ← hre]
  refine integral_congr_ae ?_
  filter_upwards [(sgmolJ_memLp s hf.1 hf.2.1).coeFn_toLp] with ξ h
  have hJ : ((J fS : Lp ℂ 2 volume) ξ) = sgmolJ s f ξ := h
  rw [hJ, Complex.inner, mul_comm]

end IntermittentField
