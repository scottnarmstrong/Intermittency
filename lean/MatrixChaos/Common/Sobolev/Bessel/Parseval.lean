module

public import MatrixChaos.Common.Sobolev.Bessel.Kernel
public import MatrixChaos.Frozen.Defs.frob
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! # Parseval with the Bessel weight

For `g ∈ L¹ ∩ L²`,
`∫ (1 + 4π²|ξ|²)^{-s} |𝓕g(ξ)|² dξ = ∬ G_{2s}(x - y) g(x) g(y) dx dy`,
the double integral converging absolutely (`01-statements.tex:12`). The proof subordinates both
sides to the heat kernel; no Plancherel theorem is used. -/

public section

open MeasureTheory Real Set FourierTransform
open scoped RealInnerProductSpace ENNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The subordination integrand times a function of one of the two points is integrable. -/
private lemma bessel_integrable_triple_right {s : ℝ} (hs : 0 < s)
    {a : EuclideanSpace ℝ (Fin d) → ℝ} (ha : Integrable a) :
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2) * a q.2.2)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
  have hm : AEStronglyMeasurable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2) * a q.2.2)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
    have h : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2)) := by
      unfold besselHeat; fun_prop
    exact h.aestronglyMeasurable.mul (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd))
  have hslice : ∀ u : ℝ, 0 < u →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) * a p.2) (volume.prod volume) :=
    fun u hu => (ha.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ).flip
      ((integrable_besselHeat hu).const_mul (u ^ (s - 1) * rexp (-u)))).congr
      (.of_forall fun p => by simp [mul_comm])
  refine (integrable_prod_iff hm).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) using hslice u hu
  refine ((GammaIntegral_convergent hs).mul_const (∫ y, ‖a y‖)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have e : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) * a p.2‖ =
        u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) * ‖a p.2‖ := fun p => by
    rw [norm_mul, norm_of_nonneg (mul_nonneg (by positivity) (besselHeat_nonneg hu.le _))]
  rw [integral_congr_ae (.of_forall e), integral_prod_symm _
    ((hslice u hu).norm.congr (.of_forall e))]
  simp only [integral_mul_const, integral_const_mul,
    integral_sub_right_eq_self (besselHeat d u), integral_besselHeat hu, mul_one]
  rw [mul_comm (rexp (-u))]

/-- For `g, h ∈ L²` the subordinated double integral converges absolutely. -/
private lemma bessel_integrable_triple {s : ℝ} (hs : 0 < s)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2) (hh : MemLp h 2) :
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2) * (g q.2.1 * h q.2.2))
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
  have h1 := bessel_integrable_triple_right hs hh.integrable_sq
  have h2 : Integrable
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2) * g q.2.1 ^ 2)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
    refine (((MeasurePreserving.id (volume.restrict (Ioi (0 : ℝ)))).prod
      Measure.measurePreserving_swap).integrable_comp_of_integrable
        (bessel_integrable_triple_right hs hg.integrable_sq)).congr (.of_forall fun q => ?_)
    simp only [Function.comp, Prod.map, id, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub q.2.1, besselHeat_neg]
  refine ((h2.add h1).div_const 2).mono ?_ ?_
  · have hm : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
        q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2)) := by
      unfold besselHeat; fun_prop
    exact hm.aestronglyMeasurable.mul
      ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)).mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd)))
  have hpos : ∀ᵐ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      ∂(volume.restrict (Ioi 0)).prod (volume.prod volume), 0 < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hpos] with q hq
  have hF : 0 ≤ q.1 ^ (s - 1) * rexp (-q.1) * besselHeat d q.1 (q.2.1 - q.2.2) :=
    mul_nonneg (by positivity) (besselHeat_nonneg hq.le _)
  rw [norm_mul, norm_of_nonneg hF, Pi.add_apply, ← mul_add, mul_div_assoc,
    norm_of_nonneg (mul_nonneg hF (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ hF
  rw [norm_mul, norm_eq_abs, norm_eq_abs]
  nlinarith [two_mul_le_add_sq |g q.2.1| |h q.2.2|, sq_abs (g q.2.1), sq_abs (h q.2.2)]

private lemma bessel_integral_triple_eq {s : ℝ} (hs : 0 < s)
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (∫ u in Ioi 0, u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) * (g p.1 * h p.2)) =
      Gamma s * (besselKernel d s (p.1 - p.2) * (g p.1 * h p.2)) := by
  rw [integral_mul_const (g p.1 * h p.2), besselKernel_eq hs, ← mul_assoc (Gamma s),
    mul_inv_cancel_left₀ (Gamma_pos_of_pos hs).ne']

/-- For `g, h ∈ L²`, `G_{2s}(x - y) g(x) h(y)` is integrable on `ℝ^d × ℝ^d`. -/
theorem integrable_besselKernel_sub_mul {s : ℝ} (hs : 0 < s)
    {g h : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2) (hh : MemLp h 2) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      besselKernel d s (p.1 - p.2) * (g p.1 * h p.2)) := by
  have h' := (bessel_integrable_triple hs hg hh).integral_prod_right
  simp only [bessel_integral_triple_eq hs] at h'
  exact (h'.const_mul (Gamma s)⁻¹).congr (.of_forall fun p =>
    inv_mul_cancel_left₀ (Gamma_pos_of_pos hs).ne' _)

private lemma bessel_integrable_symbol {u : ℝ} (hu : 0 < u) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2))) := by
  simpa only [neg_mul] using
    integrable_besselGaussian (d := d) (b := 4 * π ^ 2 * u) (by positivity)

/-- The heat-regularized Parseval identity, for `g ∈ L¹`. -/
theorem integral_exp_mul_norm_fourier_sq_eq {u : ℝ} (hu : 0 < u)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) :
    ∫ ξ, rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        besselHeat d u (p.1 - p.2) * (g p.1 * g p.2) := by
  set γ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ => rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) with hγ
  have hγi : Integrable γ := bessel_integrable_symbol hu
  have hconj : ∀ ξ, (starRingEnd ℂ) (𝓕 (fun x => (g x : ℂ)) ξ) =
      ∫ x, (𝐞 ⟪x, ξ⟫ : ℂ) * (g x : ℂ) := by
    intro ξ
    rw [fourier_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_ofReal, fourierChar_apply,
      ← Complex.exp_conj, Complex.conj_I]
    push_cast
    ring_nf
  have hprod : ∀ ξ, ((γ ξ * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (𝐞 (-⟪ξ, p.2 - p.1⟫) • (γ ξ : ℂ)) * ((g p.1 : ℂ) * (g p.2 : ℂ)) := by
    intro ξ
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', hconj, fourier_eq,
      Measure.volume_eq_prod, ← integral_prod_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    have e : (𝐞 (-⟪ξ, p.2 - p.1⟫) : ℂ) = (𝐞 ⟪p.1, ξ⟫ : ℂ) * (𝐞 (-⟪p.2, ξ⟫) : ℂ) := by
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_sub_right, real_inner_comm ξ,
        real_inner_comm ξ, neg_sub, sub_eq_add_neg]
    simp only [Circle.smul_def, smul_eq_mul, e]
    ring
  have hint : Integrable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      (𝐞 (-⟪ξ, p.2 - p.1⟫) • (γ ξ : ℂ)) * ((g p.1 : ℂ) * (g p.2 : ℂ)))
      (volume.prod volume) := by
    have hgg : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (g p.1 : ℂ) * (g p.2 : ℂ)) := hg.ofReal.mul_prod hg.ofReal
    have h := (hγi.ofReal (𝕜 := ℂ)).mul_prod hgg
    refine h.norm.mono' ?_ (.of_forall fun q => le_of_eq ?_)
    · have hc : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
          (𝐞 (-⟪q.1, q.2.2 - q.2.1⟫) : ℂ)) :=
        continuous_subtype_val.comp (continuous_fourierChar.comp (by fun_prop))
      refine (hc.aestronglyMeasurable.mul h.aestronglyMeasurable).congr (.of_forall fun q => ?_)
      simp only [Function.uncurry, Circle.smul_def, smul_eq_mul, Pi.mul_apply, mul_assoc]
      rfl
    · simp only [Function.uncurry, norm_mul, Circle.norm_smul]
      rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal,
    integral_congr_ae (.of_forall hprod), integral_integral_swap hint]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [integral_mul_const]
  rw [← fourier_eq, fourier_exp_eq_besselHeat hu, ← neg_sub p.1, besselHeat_neg]
  push_cast
  ring

private lemma bessel_continuous_fourier {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) :
    Continuous (𝓕 (fun x => (g x : ℂ))) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ (EuclideanSpace ℝ (Fin d)))
    continuous_fourierChar (by exact continuous_inner) hg.ofReal

private lemma bessel_integrable_exp_mul_fourier_sq {u : ℝ} (hu : 0 < u)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g) :
    Integrable (fun ξ =>
      rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2) := by
  refine (bessel_integrable_symbol hu).mul_bdd (c := (∫ x, ‖(g x : ℂ)‖) ^ 2)
    ((bessel_continuous_fourier hg).norm.pow 2).aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _) 2

/-- Parseval with the Bessel weight, scalar form: both the identity and the sign of the double
integral. -/
theorem lintegral_weight_fourier_sq_eq_scalar {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg1 : Integrable g) (hg2 : MemLp g 2) :
    (0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        besselKernel d s (p.1 - p.2) * (g p.1 * g p.2)) ∧
    ∫⁻ ξ, ENNReal.ofReal ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        besselKernel d s (p.1 - p.2) * (g p.1 * g p.2)) := by
  have hG := Gamma_pos_of_pos hs
  set ĝ := 𝓕 (fun x => (g x : ℂ)) with hĝ
  set c : ℝ → ℝ := fun u => u ^ (s - 1) * rexp (-u) with hc
  set e : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u ξ => rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) * ‖ĝ ξ‖ ^ 2 with he
  have htri := bessel_integrable_triple (d := d) hs hg2 hg2
  -- the common value `J u` of the two sides at the time `u`
  set J : ℝ → ℝ := fun u => ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) * (g p.1 * g p.2) with hJ
  have hJe : ∀ u ∈ Ioi (0 : ℝ), c u * ∫ ξ, e u ξ = J u := by
    intro u (hu : 0 < u)
    simp only [he, hJ, hc, hĝ]
    rw [integral_exp_mul_norm_fourier_sq_eq hu hg1, ← integral_const_mul]
    simp only [mul_assoc]
  have hJ0 : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ J u := by
    intro u (hu : 0 < u)
    rw [← hJe u hu]
    exact mul_nonneg (by positivity) (integral_nonneg fun ξ => by positivity)
  have hJi : IntegrableOn J (Ioi 0) := htri.integral_prod_left
  have hJint : ∫ u in Ioi 0, J u = Gamma s *
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        besselKernel d s (p.1 - p.2) * (g p.1 * g p.2) := by
    rw [← integral_const_mul]
    refine (integral_integral_swap (f := fun u (p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d)) => u ^ (s - 1) * rexp (-u) * besselHeat d u (p.1 - p.2) *
        (g p.1 * g p.2)) htri).trans ?_
    simp only [bessel_integral_triple_eq hs]
    rfl
  have hnonneg : 0 ≤ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      besselKernel d s (p.1 - p.2) * (g p.1 * g p.2) :=
    nonneg_of_mul_nonneg_right (hJint ▸ setIntegral_nonneg measurableSet_Ioi hJ0) hG
  refine ⟨hnonneg, ?_⟩
  -- subordination of the weight
  have hweight : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) * ‖ĝ ξ‖ₑ ^ 2 =
        ENNReal.ofReal (Gamma s)⁻¹ * ∫⁻ u in Ioi 0, ENNReal.ofReal (c u * e u ξ) := by
    intro ξ
    have hr : 0 < 1 + 4 * π ^ 2 * ‖ξ‖ ^ 2 := by positivity
    have hval := integral_rpow_mul_exp_neg_mul_Ioi hs hr
    rw [one_div, inv_rpow hr.le, ← rpow_neg hr.le] at hval
    have hi : IntegrableOn (fun u => u ^ (s - 1) * rexp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * u)))
        (Ioi 0) :=
      Integrable.of_integral_ne_zero (hval ▸ (mul_pos (rpow_pos_of_pos hr _) hG).ne')
    have ece : ∀ u, c u * e u ξ =
        u ^ (s - 1) * rexp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * u)) * ‖ĝ ξ‖ ^ 2 := by
      intro u
      have : rexp (-((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) * u)) =
          rexp (-u) * rexp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) := by
        rw [← exp_add]; ring_nf
      simp only [hc, he, this]
      ring
    simp only [ece]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _), integral_mul_const, hval,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hG.le), ← ofReal_norm, ← ENNReal.ofReal_pow
      (norm_nonneg _), ← ENNReal.ofReal_mul (rpow_nonneg hr.le _)]
    · congr 1
      field_simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    positivity
  have hmeas : Measurable (Function.uncurry fun (ξ : EuclideanSpace ℝ (Fin d)) (u : ℝ) =>
      ENNReal.ofReal (c u * e u ξ)) := by
    have : Measurable ĝ := (bessel_continuous_fourier hg1).measurable
    simp only [Function.uncurry_def, hc, he]
    fun_prop
  have hslice : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ ξ, ENNReal.ofReal (c u * e u ξ) = ENNReal.ofReal (J u) := by
    intro u (hu : 0 < u)
    rw [← hJe u hu, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((bessel_integrable_exp_mul_fourier_sq hu hg1).const_mul _)]
    exact .of_forall fun ξ => mul_nonneg (by positivity) (by positivity)
  have hmeas' : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ∫⁻ u in Ioi 0, ENNReal.ofReal (c u * e u ξ)) := hmeas.lintegral_prod_right'
  rw [lintegral_congr hweight, lintegral_const_mul _ hmeas',
    lintegral_lintegral_swap hmeas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi hslice,
    ← ofReal_integral_eq_lintegral_ofReal hJi ((ae_restrict_mem measurableSet_Ioi).mono hJ0),
    hJint, ← ENNReal.ofReal_mul (inv_nonneg.2 hG.le), inv_mul_cancel_left₀ hG.ne']

/-- Parseval with the Bessel weight: for a matrix function `g` with entries in `L¹ ∩ L²`,
`∫ (1 + 4π²|ξ|²)^{-s} ∑_ij |𝓕g_ij(ξ)|² dξ = ∬ G_{2s}(x - y) g(x) : g(y) dx dy`, the double
integral being absolutely convergent. -/
theorem lintegral_weight_fourier_sq_eq {s : ℝ} (hs : 0 < s)
    {g : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hg1 : ∀ i j, Integrable (fun x => g x i j)) (hg2 : ∀ i j, MemLp (fun x => g x i j) 2) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      besselKernel d s (p.1 - p.2) * frob (g p.1) (g p.2)) ∧
    ∫⁻ ξ, ENNReal.ofReal ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) * ∑ i, ∑ j,
        ‖𝓕 (fun x => ((g x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2 =
      ENNReal.ofReal (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        besselKernel d s (p.1 - p.2) * frob (g p.1) (g p.2)) := by
  have hfrob : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      besselKernel d s (p.1 - p.2) * frob (g p.1) (g p.2) =
        ∑ i, ∑ j, besselKernel d s (p.1 - p.2) * (g p.1 i j * g p.2 i j) := by
    intro p
    simp only [frob, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hint : ∀ i j, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      besselKernel d s (p.1 - p.2) * (g p.1 i j * g p.2 i j)) := fun i j =>
    integrable_besselKernel_sub_mul hs (hg2 i j) (hg2 i j)
  have hsum : ∀ i, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ∑ j, besselKernel d s (p.1 - p.2) * (g p.1 i j * g p.2 i j)) := fun i =>
    integrable_finsetSum _ fun j _ => hint i j
  have hscalar := fun i j => lintegral_weight_fourier_sq_eq_scalar hs (hg1 i j) (hg2 i j)
  have hm : ∀ i j, Measurable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal ((1 + 4 * π ^ 2 * ‖ξ‖ ^ 2) ^ (-s)) *
        ‖𝓕 (fun x => ((g x i j : ℝ) : ℂ)) ξ‖ₑ ^ 2) := by
    intro i j
    have : Measurable (𝓕 (fun x => ((g x i j : ℝ) : ℂ))) :=
      (bessel_continuous_fourier (hg1 i j)).measurable
    fun_prop
  simp only [hfrob]
  refine ⟨integrable_finsetSum _ fun i _ => hsum i, ?_⟩
  simp only [Finset.mul_sum]
  rw [lintegral_finsetSum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => hm i j,
    integral_finsetSum _ fun i _ => hsum i,
    ENNReal.ofReal_sum_of_nonneg fun i _ => by
      rw [integral_finsetSum _ fun j _ => hint i j]
      exact Finset.sum_nonneg fun j _ => (hscalar i j).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum _ fun j _ => hm i j, integral_finsetSum _ fun j _ => hint i j,
    ENNReal.ofReal_sum_of_nonneg fun j _ => (hscalar i j).1]
  exact Finset.sum_congr rfl fun j _ => (hscalar i j).2

end MatrixChaos
