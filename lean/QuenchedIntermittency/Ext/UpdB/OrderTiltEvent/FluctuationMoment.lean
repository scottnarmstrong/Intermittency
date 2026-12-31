module

public import AnomalousScaling.Common.SubGaussian.Basic
public import AnomalousScaling.Fresh.Shell.Matrix
public import QuenchedIntermittency.Ext.UpdB.OrderTilt.Shells
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Average
import QuenchedIntermittency.Ext.UpdB.OrderTilt.ShellBounds

/-! # Exponential squares of averaged one-shell quantities

Section 11, Step 6c. Jensen's inequality and Tonelli's theorem pass the exponential-square bound
from the points of a set `D` to the normalized `L²(D)` norm, and (T3) passes it to the tilted law,
after subtraction of the mean. The bound holds for all shells, tilted or not.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Fresh AnomalousScaling.SubGaussian
open QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderTiltEvent

/-- Jensen's inequality and Tonelli's theorem: the exponential moment of a spatial mean is at most
the supremum of the pointwise exponential moments. -/
theorem lintegral_exp_mean_le {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [SFinite P] (ν : Measure X) [IsProbabilityMeasure ν] {f : Ω → X → ℝ}
    (hf : Measurable (Function.uncurry f)) (h0 : ∀ ω x, 0 ≤ f ω x) {c : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω x)) ∂P ≤ c) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, f ω x ∂ν)) ∂P ≤ c := by
  have hm : Measurable (Function.uncurry fun ω x ↦ ENNReal.ofReal (Real.exp (f ω x))) :=
    hf.exp.ennreal_ofReal
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (∫ x, f ω x ∂ν)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (f ω x)) ∂ν := by
    have hfω : Measurable (f ω) := hf.comp measurable_prodMk_left
    by_cases htop : ∫⁻ x, ENNReal.ofReal (Real.exp (f ω x)) ∂ν = ⊤
    · rw [htop]; exact le_top
    have hi : Integrable (fun x ↦ Real.exp (f ω x)) ν :=
      ⟨hfω.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (.of_forall fun _ ↦ (Real.exp_pos _).le)).2 (lt_top_iff_ne_top.2 htop)⟩
    have hi' : Integrable (f ω) ν := hi.mono' hfω.aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h0 ω x)]
      linarith only [Real.add_one_le_exp (f ω x)])
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _) hi' hi)
  calc _ ≤ ∫⁻ ω, ∫⁻ x, ENNReal.ofReal (Real.exp (f ω x)) ∂ν ∂P := lintegral_mono hpt
    _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (Real.exp (f ω x)) ∂P ∂ν :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _x, c ∂ν := lintegral_mono_ae h
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

variable {d : ℕ} {U D : Set (Vec d)}

/-- The restriction of a field on `U` to `D`, with the normalized `L²(D)` norm. -/
@[expose] noncomputable def averageCLM (U D : Set (Vec d)) :
    HilbertVectorL2 U →L[ℝ] Lp (HilbertVec d) 2 ((volume.restrict U).restrict D) :=
  (Real.sqrt (volume D).toReal)⁻¹ • LpToLpRestrictCLM (Vec d) (HilbertVec d) ℝ (volume.restrict U) 2 D

theorem norm_averageCLM_sq (hDm : MeasurableSet D) (hDU : D ⊆ U) {F : HilbertVectorL2 U}
    {g : Vec d → Vec d} (hF : F =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (g x)) :
    ‖averageCLM U D F‖ ^ 2 = volumeAverage D fun x ↦ vecNormSq (g x) := by
  have hr : (volume.restrict U).restrict D = volume.restrict D := by
    rw [Measure.restrict_restrict hDm, Set.inter_eq_left.2 hDU]
  have h1 : (LpToLpRestrictCLM (Vec d) (HilbertVec d) ℝ (volume.restrict U) 2 D F : Vec d → _)
      =ᵐ[(volume.restrict U).restrict D] fun x ↦ HilbertVec.ofVec (g x) :=
    (LpToLpRestrictCLM_coeFn ℝ D F).trans (ae_restrict_of_ae hF)
  rw [averageCLM, smul_apply, norm_smul, mul_pow, norm_inv, inv_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ENNReal.toReal_nonneg,
    ← real_inner_self_eq_norm_sq, L2.inner_def, volumeAverage, ← hr]
  congr 1
  refine integral_congr_ae (h1.mono fun x hx ↦ ?_)
  change inner ℝ _ _ = _
  rw [hx, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  rfl

/-- A pointwise sub-Gaussian bound on `D` for a random matrix field of the shell `k` gives the
exponential-square bound for the normalized `L²(D)` norm of its columns. -/
theorem integral_exp_averageCLM_le (M : ABKModel d) (k : ℤ) (hDm : MeasurableSet D) (hDU : D ⊆ U)
    (hD0 : volume D ≠ 0) (hD1 : volume D ≠ ⊤) {Z : ShellField d → HilbertVectorL2 U} {S : ShellField d → Vec d → Mat d}
    (hS : Measurable fun p : ShellField d × Vec d ↦ S p.1 p.2) {ξ : Vec d} (hξ : vecNorm ξ ≤ 1)
    (hZS : ∀ j, Z j =ᵐ[volume.restrict U] fun x ↦ HilbertVec.ofVec (matVecMul (S j x) ξ)) {τ : ℝ}
    (hτ : 0 < τ) (hψ : ∀ x ∈ D, psi2Norm (fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (S (ω k) x))
      M.P.toMeasure ≤ ENNReal.ofReal τ) :
    Integrable (fun ω : ℤ → ShellField d ↦
        Real.exp (‖averageCLM U D (Z (ω k))‖ ^ 2 / τ ^ 2)) M.P.toMeasure ∧
      ∫ ω : ℤ → ShellField d, Real.exp (‖averageCLM U D (Z (ω k))‖ ^ 2 / τ ^ 2) ∂M.P.toMeasure ≤ 2 := by
  let ν : Measure (Vec d) := (volume D)⁻¹ • volume.restrict D
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hD0 hD1]⟩
  have hk : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  let f (ω : ℤ → ShellField d) (x : Vec d) : ℝ := vecNormSq (matVecMul (S (ω k) x) ξ) / τ ^ 2
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Continuous fun A : Mat d ↦ vecNormSq (matVecMul A ξ) := by
      unfold vecNormSq vecDot matVecMul
      fun_prop
    exact (h1.measurable.comp (hS.comp ((hk.comp measurable_fst).prodMk measurable_snd))).div_const _
  have hval (ω : ℤ → ShellField d) : ‖averageCLM U D (Z (ω k))‖ ^ 2 / τ ^ 2 = ∫ x, f ω x ∂ν := by
    rw [norm_averageCLM_sq hDm hDU (hZS _), integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      integral_div, volumeAverage, mul_div_assoc]
  have hle : ∫⁻ ω, ENNReal.ofReal (Real.exp (∫ x, f ω x ∂ν)) ∂M.P.toMeasure ≤ 2 := by
    refine lintegral_exp_mean_le _ ν hfm (fun ω x ↦ div_nonneg (vecNormSq_nonneg _) (sq_nonneg _)) ?_
    have hae : ∀ᵐ x ∂ν, x ∈ D := Measure.ae_smul_measure (ae_restrict_mem hDm) _
    filter_upwards [hae] with x hx
    have hop : Measurable fun ω : ℤ → ShellField d ↦ matrixOperatorNorm (S (ω k) x) :=
      ShellField.continuous_matrixOperatorNorm.measurable.comp
        (hS.comp (hk.prodMk measurable_const))
    refine le_trans (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (lintegral_exp_sq_le_two_of_le hop.aestronglyMeasurable hτ (hψ x hx))
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← vecNorm_sq_eq_vecNormSq, Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
    refine pow_le_pow_left₀ (vecNorm_nonneg _) ?_ 2
    exact (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans
      (mul_le_of_le_one_right (matrixOperatorNorm_nonneg _) hξ)
  simp only [hval]
  have hm : Measurable fun ω ↦ Real.exp (∫ x, f ω x ∂ν) :=
    hfm.stronglyMeasurable.integral_prod_right.measurable.exp
  have hp : ∀ᵐ ω ∂M.P.toMeasure, 0 ≤ Real.exp (∫ x, f ω x ∂ν) := .of_forall fun _ ↦ (Real.exp_pos _).le
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2
    (hle.trans_lt (by norm_num))⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (by norm_num) hle).trans_eq (by norm_num)

/-- (T3) for all shells: an exponential-square bound under the model law passes to the centred
variable under the tilted law, for shells inside and outside the tilted range. -/
theorem exists_centred_exp_sq_le (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) (K₁ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar →
      ∀ (r : ℕ) (x₀ : Vec d) (I : Finset ℤ) (K : ℝ), |K| ≤ K₁ → ∀ k : ℤ,
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Z : ShellField d → E) (τ : ℝ),
        StronglyMeasurable Z → 0 < τ →
        Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖Z (ω k)‖ ^ 2 / τ ^ 2)) M.P.toMeasure →
        ∫ ω, Real.exp (‖Z (ω k)‖ ^ 2 / τ ^ 2) ∂M.P.toMeasure ≤ 2 →
        let Q := shellTilt M cstar r x₀ I K
        MemLp (fun ω : ℤ → ShellField d ↦ Z (ω k)) 2 Q ∧ ∀ (m : E) (σ : ℝ),
          ∫ ω, Z (ω k) ∂Q = m → A * τ ≤ σ →
          Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖Z (ω k) - m‖ ^ 2 / σ ^ 2)) Q ∧
          ∫ ω, Real.exp (‖Z (ω k) - m‖ ^ 2 / σ ^ 2) ∂Q ≤ 2 := by
  obtain ⟨b, hb, h⟩ := exists_shellTilt_bounds d cstar hcstar
  refine ⟨Real.sqrt (32 * Real.exp (2 * b ^ 2 * K₁ ^ 2)), by positivity, ?_⟩
  intro M γ hM r x₀ I K hK k E _ _ Z τ hZ hτ hi hi2 Q
  have hp : Measurable fun ω : ℤ → ShellField d ↦ ω k := measurable_pi_apply k
  have hprob : IsProbabilityMeasure Q := (shellTilt_spec cstar hcstar M hM r x₀ I K).1
  -- the marginal law of the shell is that of a tilt which contains it
  obtain ⟨I', K', hkI, hK', hlaw⟩ : ∃ (I' : Finset ℤ) (K' : ℝ), k ∈ I' ∧ K' ^ 2 ≤ K₁ ^ 2 ∧
      Q.map (fun ω ↦ ω k) = (shellTilt M cstar r x₀ I' K').map fun ω ↦ ω k := by
    have hKs : K ^ 2 ≤ K₁ ^ 2 := sq_le_sq' (neg_le_of_abs_le hK) (le_of_abs_le hK)
    by_cases hk : k ∈ I
    · exact ⟨I, K, hk, hKs, rfl⟩
    · refine ⟨{k}, 0, Finset.mem_singleton_self k,
        by rw [zero_pow two_ne_zero]; exact sq_nonneg _, ?_⟩
      rw [(shellTilt_spec cstar hcstar M hM r x₀ I K).2.2.2 k hk,
        (shellTilt_spec cstar hcstar M hM r x₀ {k} 0).2.2.1 k (Finset.mem_singleton_self k)]
      have hp1 : IsProbabilityMeasure (M.P.toMeasure.map fun ω : ℤ → ShellField d ↦ ω k) :=
        (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).2 inferInstance
      simp only [zero_mul, tilted_const]
  obtain ⟨h1, h2, h3⟩ := (h M γ hM r x₀ I' K' k hkI).2.2 E Z τ hZ hτ hi hi2
  set Q' := shellTilt M cstar r x₀ I' K' with hQ'
  have hmean : ∫ ω, Z (ω k) ∂Q = ∫ ω, Z (ω k) ∂Q' := by
    rw [← integral_map hp.aemeasurable hZ.aestronglyMeasurable, hlaw,
      integral_map hp.aemeasurable hZ.aestronglyMeasurable]
  set c := Real.sqrt (32 * Real.exp (2 * b ^ 2 * K' ^ 2)) * τ with hc
  have hc0 : 0 < c := by positivity
  set m := ∫ ω, Z (ω k) ∂Q with hm
  rw [← hmean] at h2 h3
  have hφ (σ : ℝ) : StronglyMeasurable fun j ↦ Real.exp (‖Z j - m‖ ^ 2 / σ ^ 2) :=
    (by fun_prop : Continuous fun z : E ↦ Real.exp (‖z - m‖ ^ 2 / σ ^ 2)).comp_stronglyMeasurable hZ
  have h2' : Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖Z (ω k) - m‖ ^ 2 / c ^ 2)) Q := by
    have h4 := (integrable_map_measure (hφ c).aestronglyMeasurable hp.aemeasurable).2 h2
    rw [← hlaw] at h4
    exact (integrable_map_measure (hφ c).aestronglyMeasurable hp.aemeasurable).1 h4
  have h3' : ∫ ω, Real.exp (‖Z (ω k) - m‖ ^ 2 / c ^ 2) ∂Q ≤ 2 := by
    rw [← integral_map hp.aemeasurable (hφ c).aestronglyMeasurable] at h3 ⊢
    rwa [hlaw]
  have hZk : AEStronglyMeasurable (fun ω : ℤ → ShellField d ↦ Z (ω k)) Q :=
    (hZ.comp_measurable hp).aestronglyMeasurable
  refine ⟨?_, fun m' σ hm' hσ ↦ ?_⟩
  · have h4 : MemLp (fun ω : ℤ → ShellField d ↦ Z (ω k) - m) 2 Q := by
      have hms := hZk.sub (aestronglyMeasurable_const (b := m))
      refine (memLp_two_iff_integrable_sq_norm hms).2 ((h2'.const_mul (c ^ 2)).mono'
        (hms.norm.pow 2) (.of_forall fun ω ↦ ?_))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h5 := Real.add_one_le_exp (‖Z (ω k) - m‖ ^ 2 / c ^ 2)
      refine ((div_le_iff₀' (by positivity)).1 ((le_add_of_nonneg_right zero_le_one).trans h5))
    have h5 := h4.add (memLp_const m)
    refine h5.ae_eq (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  · obtain rfl : m = m' := hm'
    have hcσ : c ≤ σ := by
      refine le_trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) (by norm_num))) hτ.le) hσ
      exact mul_le_mul_of_nonneg_left hK' (by positivity)
    have hle (ω : ℤ → ShellField d) : Real.exp (‖Z (ω k) - m‖ ^ 2 / σ ^ 2) ≤
        Real.exp (‖Z (ω k) - m‖ ^ 2 / c ^ 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hc0.le hcσ 2))
    have hint : Integrable (fun ω : ℤ → ShellField d ↦ Real.exp (‖Z (ω k) - m‖ ^ 2 / σ ^ 2)) Q :=
      h2'.mono' ((hφ σ).comp_measurable hp).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle ω)
    exact ⟨hint, (integral_mono hint h2' hle).trans h3'⟩

end QuenchedIntermittency.OrderTiltEvent
