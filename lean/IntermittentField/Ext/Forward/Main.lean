module

public import IntermittentField.Frozen.Defs.generator
public import MatrixChaos.Frozen.Defs.brownianSL
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
import IntermittentField.Ext.Forward.Duality
import IntermittentField.Ext.Forward.Semigroup
import IntermittentField.Propagation.Law.Lim
import IntermittentField.Propagation.Law.Semi
import IntermittentField.Propagation.Law.Smooth
import IntermittentField.Propagation.Law.Time
import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Step.Taylor
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Uniqueness for the forward equation of the matrix Brownian motion

*Matrix multiplicative chaos*, Proposition 2.9 (`p.bm.forward`, `01-statements.tex:167`): a weakly continuous
family of probability measures on `(ℝ^{d×d})^r` which satisfies the forward equation of `𝓛^{(r)}` is the law
of `𝐀 · 𝐅_t`. The theorem is in the package of *The intermittent field*, whose estimates for the semigroup of
the matrix Brownian motion (`pgsemi_contDiff_norm_le`, `pgsemi_sub_generator_le`) it uses.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Set Filter
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- Finite measures on a finite-dimensional space are equal if they agree on smooth compactly
supported functions. -/
private theorem fwd_measure_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  let ρ := μ + ν
  have h1 : μ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right ν
  have h2 : ν ≪ ρ := by
    rw [show ρ = ν + μ from add_comm _ _]
    exact Measure.AbsolutelyContinuous.rfl.add_right μ
  have hi (κ : Measure E) [IsFiniteMeasure κ] : LocallyIntegrable (fun x ↦ (κ.rnDeriv ρ x).toReal) ρ :=
    (integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv κ ρ).aemeasurable
      (Measure.lintegral_rnDeriv_lt_top κ ρ).ne).locallyIntegrable
  have hae := ae_eq_of_integral_contDiff_smul_eq (hi μ) (hi ν) fun g hg hgc ↦ by
      have e := h g hg hgc
      rw [← integral_rnDeriv_smul h1, ← integral_rnDeriv_smul h2] at e
      simpa only [smul_eq_mul, mul_comm] using e
  rw [← Measure.withDensity_rnDeriv_eq μ ρ h1, ← Measure.withDensity_rnDeriv_eq ν ρ h2]
  refine withDensity_congr_ae ?_
  filter_upwards [hae, Measure.rnDeriv_lt_top μ ρ, Measure.rnDeriv_lt_top ν ρ] with x hx h3 h4
  exact (ENNReal.toReal_eq_toReal_iff' h3.ne h4.ne).1 hx

private theorem fwd_measurable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (_ : BorelSpace E) {f : E → ℝ} (hf : Continuous f) : Measurable f := hf.measurable

variable {d r : ℕ}

private theorem fwd_borel_one : BorelSpace (Fin 1 → Fin r → Mat d) := by
  have : BorelSpace (Fin r → Mat d) := pglaw_borel d r
  exact Pi.borelSpace

private noncomputable def fwdCopy : (Fin r → Mat d) →L[ℝ] (Fin 1 → Fin r → Mat d) :=
  ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ _

private theorem fwdCopy_apply (U : Fin r → Mat d) : fwdCopy U = fun _ ↦ U := rfl

private theorem fwdCopy_zero (V : Fin 1 → Fin r → Mat d) : fwdCopy (V 0) = V := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

private theorem fwd_integral_copy (ν : Measure (Fin r → Mat d))
    {g : (Fin 1 → Fin r → Mat d) → ℝ} (hg : Continuous g) :
    ∫ V, g V ∂ν.map fwdCopy = ∫ U, g (fwdCopy U) ∂ν :=
  integral_map fwdCopy.continuous.measurable.aemeasurable hg.aestronglyMeasurable

private theorem fwd_integral_eq (hd : 2 ≤ d) {T : ℝ≥0} {μ : ℝ≥0 → Measure (Fin r → Mat d)}
    (hμ : ∀ t ≤ T, IsProbabilityMeasure (μ t))
    (hcont : ∀ g : (Fin r → Mat d) → ℝ, Continuous g → (∃ C, ∀ U, |g U| ≤ C) →
      ContinuousOn (fun t ↦ ∫ U, g U ∂μ t) (Iic T))
    (hfwd : ∀ t ≤ T, ∀ f : (Fin r → Mat d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∫ U, f U ∂μ t = ∫ U, f U ∂μ 0 + ∫ s in (0 : ℝ)..t, ∫ U, generator f U ∂μ s.toNNReal)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) {t : ℝ≥0} (ht : t ≤ T)
    {f : (Fin r → Mat d) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    ∫ U, f U ∂μ t = ∫ U, ∫ ω, f (fun j ↦ U j * MatrixChaos.brownianSL hG t ω) ∂P ∂μ 0 := by
  let F : (Fin 1 → Fin r → Mat d) → ℝ := fun V ↦ f (V 0)
  have hF : ContDiff ℝ 4 F := (hf.of_le (by simp)).comp (contDiff_apply ℝ (Fin r → Mat d) 0)
  have hFc : HasCompactSupport F := hc.comp_homeomorph (Homeomorph.funUnique (Fin 1) (Fin r → Mat d))
  obtain ⟨B, K, hB, hK⟩ := exists_pgsemiP_bounds hd (by norm_num) hG (T + 1) hF hFc
  let ν (s : ℝ) := (μ s.toNNReal).map fwdCopy
  let u (σ : ℝ) := pgsemiP hG σ.toNNReal F
  have hT {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
  have hT1 : ((T : ℝ) + 1).toNNReal = T + 1 := by
    rw [Real.toNNReal_add T.coe_nonneg zero_le_one, Real.toNNReal_coe, Real.toNNReal_one]
  have hν (s) (hs : s ∈ Icc 0 (T : ℝ)) : IsProbabilityMeasure (ν s) := by
    have := hμ _ (hT hs)
    exact (Measure.isProbabilityMeasure_map_iff fwdCopy.continuous.measurable.aemeasurable).2 this
  have hw : FwdWeak ν T := by
    intro g hg ⟨C, hC⟩
    have h := (hcont (fun U ↦ g (fwdCopy U)) (hg.comp fwdCopy.continuous) ⟨C, fun U ↦ hC _⟩).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc 0 (T : ℝ)) ↦ hT hs
    refine h.congr fun s _ ↦ ?_
    exact fwd_integral_copy _ hg
  have he (g : (Fin 1 → Fin r → Mat d) → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
      FwdEq (fwdCoef d 1) (fun p ↦ fwdDir r p.1 p.2.1 p.2.2.1)
        (fun p ↦ fwdDir r p.1 p.2.2.2.1 p.2.2.2.2) ν T g := by
    intro s hs
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun U ↦ g (fwdCopy U)) := hg.comp fwdCopy.contDiff
    have hgc' : HasCompactSupport (fun U ↦ g (fwdCopy U)) :=
      hgc.comp_homeomorph (Homeomorph.funUnique (Fin 1) (Fin r → Mat d)).symm
    have h := hfwd _ (hT hs) _ hg' hgc'
    rw [Real.coe_toNNReal s hs.1] at h
    have hgen (U : Fin r → Mat d) : generator (fun U ↦ g (fwdCopy U)) U = pgsemiL g (fwdCopy U) := by
      have h := pgsemi_generator_one (hg'.of_le (by simp)) (fwdCopy U)
      simp only [fwdCopy_zero] at h
      exact h.symm
    have hLc : Continuous (pgsemiL g) := by
      rw [pgsemiL_eq_fwdOp]
      exact continuous_fwdOp _ _ _ (hg.of_le (by simp))
    simp only [← pgsemiL_eq_fwdOp, ν, fwd_integral_copy _ hLc, fwd_integral_copy _ hg.continuous,
      Real.toNNReal_zero]
    simpa only [hgen] using h
  have key := @fwd_duality (Fin 1 → Fin r → Mat d) _ _ _ _ _ _ _ _ _ _ _ fwd_borel_one u B K hν hw he
    (fun σ hσ ↦ hB _ (by rw [← hT1]; exact Real.toNNReal_le_toNNReal hσ.2))
    (fun σ δ hσ hδ hσδ V ↦ by
      have h := hK σ.toNNReal δ.toNNReal (by
        rw [← Real.toNNReal_add hσ hδ, ← hT1]; exact Real.toNNReal_le_toNNReal hσδ) V
      rw [← pgsemiL_eq_fwdOp]
      simpa only [u, Real.toNNReal_add hσ hδ, Real.coe_toNNReal δ hδ] using h)
    t ⟨t.coe_nonneg, by exact_mod_cast ht⟩
  have hcu (σ : ℝ≥0) (hσ : σ ≤ T + 1) : Continuous (pgsemiP hG σ F) := (hB σ hσ).1.continuous
  simp only [u, ν, Real.toNNReal_zero, Real.toNNReal_coe] at key
  rw [fwd_integral_copy _ (hcu 0 zero_le), fwd_integral_copy _ (hcu t (ht.trans le_self_add)),
    pglaw_semi_zero hd hG (by norm_num) hF (pglaw_norm_ne_top hF hFc)] at key
  simpa only [fwdCopy_apply, F, pglaw_semi_one hG t f] using key

/-- ***Matrix multiplicative chaos*, Proposition 2.9** (`p.bm.forward`), on a bounded time interval. Let
`(μ_t)`, `t ≤ T`, be a weakly continuous family of probability measures on `(ℝ^{d×d})^r` with
`∫ f dμ_t = ∫ f dμ_0 + ∫_0^t ∫ 𝓛^{(r)} f dμ_s ds` for all `t ≤ T` and `f ∈ C_c^∞`, where
`𝓛^{(r)} f(𝐔) = ½ E[D²f(𝐔)[𝐔·G, 𝐔·G]]` is `generator f` (`generator_eq_integral_isSlBrownian`). Then, for
`t ≤ T`, `μ_t` is the image of `μ_0 ⊗ P` under `(𝐔, ω) ↦ 𝐔 · 𝐅_t(ω)`; equivalently, `μ_t` is the law of
`𝐀 · 𝐅_t` for every random tuple `𝐀` with the law `μ_0` which is independent of `𝐅_t`.

The printed hypothesis `sup_{t ≤ T} ∫ |𝐔|² dμ_t < ∞` is not needed: `𝐔 ↦ E[f(𝐔 · 𝐅_s)]` has the
weighted bounds `(1 + |𝐔|)^l |D^l| ≤ C`, because `det 𝐅_s = 1`. The case `r = 0` is included. -/
theorem map_mul_brownianSL_eq_of_forwardEquation_Iic (hd : 2 ≤ d) {T : ℝ≥0}
    {μ : ℝ≥0 → Measure (Fin r → Mat d)} (hμ : ∀ t ≤ T, IsProbabilityMeasure (μ t))
    (hcont : ∀ g : (Fin r → Mat d) → ℝ, Continuous g → (∃ C, ∀ U, |g U| ≤ C) →
      ContinuousOn (fun t ↦ ∫ U, g U ∂μ t) (Iic T))
    (hfwd : ∀ t ≤ T, ∀ f : (Fin r → Mat d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∫ U, f U ∂μ t = ∫ U, f U ∂μ 0 + ∫ s in (0 : ℝ)..t, ∫ U, generator f U ∂μ s.toNNReal)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) {t : ℝ≥0} (ht : t ≤ T) :
    ((μ 0).prod P).map (fun p j ↦ p.1 j * MatrixChaos.brownianSL hG t p.2) = μ t ∧
      ∀ A : Ω → Fin r → Mat d, AEMeasurable A P → P.map A = μ 0 → IndepFun A (MatrixChaos.brownianSL hG t) P →
        P.map (fun ω j ↦ A ω j * MatrixChaos.brownianSL hG t ω) = μ t := by
  have := hμ t ht
  have := hμ 0 zero_le
  let M : (Fin r → Mat d) × Mat d → Fin r → Mat d := fun p j ↦ p.1 j * p.2
  have hMc : Continuous M := continuous_pi fun j ↦
    ((continuous_apply j).comp continuous_fst).matrix_mul continuous_snd
  have hM : Measurable M := hMc.measurable
  have hY : Measurable (MatrixChaos.brownianSL hG t) := (MatrixChaos.brownianSL hG t).measurable
  have hZ : Measurable (fun p : (Fin r → Mat d) × Ω ↦ (p.1, MatrixChaos.brownianSL hG t p.2)) :=
    measurable_fst.prodMk (hY.comp measurable_snd)
  have h1 : ((μ 0).prod P).map (fun p j ↦ p.1 j * MatrixChaos.brownianSL hG t p.2) = μ t := by
    have hm : Measurable (fun (p : (Fin r → Mat d) × Ω) j ↦
      p.1 j * MatrixChaos.brownianSL hG t p.2) := hM.comp hZ
    have := (Measure.isProbabilityMeasure_map_iff (μ := (μ 0).prod P) hm.aemeasurable).2 inferInstance
    refine @fwd_measure_ext (Fin r → Mat d) _ _ _ _ (pglaw_borel d r) _ _ _ _ fun f hf hc ↦ ?_
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    have hfm : Measurable f := fwd_measurable (pglaw_borel d r) hf.continuous
    rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable,
      fwd_integral_eq hd hμ hcont hfwd hG ht hf hc]
    exact integral_prod _ (Integrable.of_bound (hfm.comp hm).aestronglyMeasurable
      C (ae_of_all _ fun _ ↦ hC _))
  refine ⟨h1, fun A hAm hA hind ↦ ?_⟩
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hAm hY.aemeasurable).1 hind
  rw [← h1]
  change P.map (M ∘ fun ω ↦ (A ω, MatrixChaos.brownianSL hG t ω)) =
    ((μ 0).prod P).map (M ∘ fun p ↦ (p.1, MatrixChaos.brownianSL hG t p.2))
  rw [← AEMeasurable.map_map_of_aemeasurable hM.aemeasurable (hAm.prodMk hY.aemeasurable), h2,
    ← Measure.map_map hM hZ, hA]
  congr 1
  have h3 := Measure.map_prod_map (μ 0) P measurable_id hY
  rwa [Measure.map_id] at h3

/-- ***Matrix multiplicative chaos*, Proposition 2.9** (`p.bm.forward`): if a weakly continuous family
`(μ_t)_{t ≥ 0}` of probability measures on `(ℝ^{d×d})^r` satisfies the forward equation of `𝓛^{(r)}` for all
`t ≥ 0` and `f ∈ C_c^∞`, then `μ_t` is, for every `t ≥ 0`, the law of `𝐀 · 𝐅_t`, where `𝐀` has the law `μ_0`
and is independent of `𝐅`. The version for `t ∈ [0, T]` (the last sentence of the proposition) is
`map_mul_brownianSL_eq_of_forwardEquation_Iic`; the printed second moment bound is not needed. -/
theorem map_mul_brownianSL_eq_of_forwardEquation (hd : 2 ≤ d)
    {μ : ℝ≥0 → Measure (Fin r → Mat d)} (hμ : ∀ t, IsProbabilityMeasure (μ t))
    (hcont : ∀ g : (Fin r → Mat d) → ℝ, Continuous g → (∃ C, ∀ U, |g U| ≤ C) →
      Continuous (fun t ↦ ∫ U, g U ∂μ t))
    (hfwd : ∀ (t : ℝ≥0) (f : (Fin r → Mat d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∫ U, f U ∂μ t = ∫ U, f U ∂μ 0 + ∫ s in (0 : ℝ)..t, ∫ U, generator f U ∂μ s.toNNReal)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (t : ℝ≥0) :
    ((μ 0).prod P).map (fun p j ↦ p.1 j * MatrixChaos.brownianSL hG t p.2) = μ t ∧
      ∀ A : Ω → Fin r → Mat d, AEMeasurable A P → P.map A = μ 0 → IndepFun A (MatrixChaos.brownianSL hG t) P →
        P.map (fun ω j ↦ A ω j * MatrixChaos.brownianSL hG t ω) = μ t :=
  map_mul_brownianSL_eq_of_forwardEquation_Iic hd (fun s _ ↦ hμ s)
    (fun g hg hC ↦ (hcont g hg hC).continuousOn) (fun s _ f hf hc ↦ hfwd s f hf hc) hG le_rfl

end IntermittentField
