module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Positivity of the autocorrelation kernel pairing

For the autocorrelation kernels in (e.pf.cmp.planch), Fubini gives a pointwise
matrix quadratic form under one integral. For strict positivity, Fourier
inversion and analyticity along rays show that convolution detects a nonzero
test field.
-/

public section

open MeasureTheory Function Set Filter ProbabilityTheory
open scoped Matrix FourierTransform Convolution RealInnerProductSpace Topology ENNReal NNReal

namespace MatrixChaos.FourierPos

variable {d : ℕ}

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem compact_parameterIntegral
    {X Y V : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] {f : X × Y → V}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (fun x => ∫ y, f (x, y) ∂μ) ∧
      HasCompactSupport (fun x => ∫ y, f (x, y) ∂μ) := by
  constructor
  · rw [← continuousOn_univ]
    refine continuousOn_integral_of_compact_support
      (hfc.image continuous_snd) hf.continuousOn ?_
    intro x y _ hy
    exact notMem_support.mp fun h => hy ⟨(x, y), subset_tsupport f h, rfl⟩
  · refine HasCompactSupport.of_support_subset_isCompact (hfc.image continuous_fst) ?_
    intro x hx
    by_contra hn
    apply hx
    have hz (y : Y) : f (x, y) = 0 :=
      notMem_support.mp fun h => hn ⟨(x, y), subset_tsupport f h, rfl⟩
    simp only [hz, integral_zero]

private noncomputable def pairing (A : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((Matrix.toLinearMap₂' ℝ (S₁ := ℝ) (S₂ := ℝ)) A))

private theorem pairing_apply (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    pairing A u v = u ⬝ᵥ (A *ᵥ v) :=
  Matrix.toLinearMap₂'_apply' A u v

private theorem smear_joint {φ : Space d → ℝ} {w : Space d → Fin d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hw : Continuous w) (hwc : HasCompactSupport w) (a : ℝ) :
    Continuous (fun p : Space d × Space d => φ (p.1 + a • p.2) • w p.2) ∧
      HasCompactSupport (fun p : Space d × Space d => φ (p.1 + a • p.2) • w p.2) := by
  refine ⟨by fun_prop, ?_⟩
  -- Undo the translation in the first factor to enclose the support in a compact image.
  let shift (p : Space d × Space d) := (p.1 - a • p.2, p.2)
  refine HasCompactSupport.of_support_subset_isCompact
    ((hφc.prod hwc).image (show Continuous shift by dsimp [shift]; fun_prop)) ?_
  rintro ⟨z, x⟩ hx
  refine ⟨(z + a • x, x), ⟨subset_tsupport φ ?_, subset_tsupport w ?_⟩, ?_⟩
  · exact fun hz => hx (by simp [hz])
  · exact fun hz => hx (by simp [hz])
  · simp [shift]

private theorem pairing_integral_integral
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → Fin d → ℝ} {v : Y → Fin d → ℝ}
    (hu : Integrable u μ) (hv : Integrable v ν) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ x, ∫ y, pairing A (u x) (v y) ∂ν ∂μ) =
      pairing A (∫ x, u x ∂μ) (∫ y, v y ∂ν) := by
  simp_rw [ContinuousLinearMap.integral_comp_comm _ hv]
  rw [← ContinuousLinearMap.integral_apply ((pairing A).integrable_comp hu),
    (pairing A).integral_comp_comm hu]

private theorem kernel_translate (φ : Space d → ℝ) (w : Space d → Fin d → ℝ)
    (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x y : Space d) :
    (∫ z, φ z * φ (z - a • (x - y))) * (w x ⬝ᵥ (A *ᵥ w y)) =
      ∫ z, pairing A (φ (z + a • x) • w x) (φ (z + a • y) • w y) := by
  have hshift (z : Space d) : z + a • x - a • (x - y) = z + a • y := by
    rw [smul_sub]
    abel
  rw [← integral_mul_const, ← integral_add_right_eq_self
    (fun z => φ z * φ (z - a • (x - y)) * (w x ⬝ᵥ (A *ᵥ w y))) (a • x)]
  apply integral_congr_ae
  filter_upwards with z
  rw [hshift, map_smul, map_smul]
  simp only [smul_apply, smul_eq_mul, pairing_apply]
  ring

private theorem pairing_joint {w : Space d → Fin d → ℝ}
    (hwc : HasCompactSupport w) {φ : Space d → ℝ} {a : ℝ}
    (hf : Continuous (fun p : Space d × Space d => φ (p.1 + a • p.2) • w p.2))
    (hfc : HasCompactSupport (fun p : Space d × Space d => φ (p.1 + a • p.2) • w p.2))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    let f (z x : Space d) := φ (z + a • x) • w x
    let g (p : (Space d × Space d) × Space d) :=
      pairing A (f p.2 p.1.1) (f p.2 p.1.2)
    Continuous g ∧ HasCompactSupport g := by
  intro f g
  constructor
  · have hf₁ : Continuous (fun p : (Space d × Space d) × Space d => f p.2 p.1.1) :=
      hf.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    have hf₂ : Continuous (fun p : (Space d × Space d) × Space d => f p.2 p.1.2) :=
      hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact ((pairing A).continuous.comp hf₁).clm_apply hf₂
  · let j (p : (Space d × Space d) × Space d) := ((p.1.2, p.2), p.1.1)
    refine HasCompactSupport.of_support_subset_isCompact
      ((hfc.prod hwc).image (show Continuous j by dsimp [j]; fun_prop)) ?_
    rintro ⟨⟨x, y⟩, z⟩ hp
    refine ⟨((z, x), y), ⟨subset_tsupport _ ?_, subset_tsupport w ?_⟩, rfl⟩
    · intro hz
      change f z x = 0 at hz
      exact hp (by simp [g, hz])
    · exact fun hy => hp (by simp [g, f, hy])

private theorem pairing_slice {f : Space d → Fin d → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∫ p : Space d × Space d, pairing A (f p.1) (f p.2) ∂(volume.prod volume)) =
      pairing A (∫ x, f x) (∫ x, f x) := by
  have hp : Continuous (fun p : Space d × Space d => pairing A (f p.1) (f p.2)) :=
    ((pairing A).continuous.comp (hf.comp continuous_fst)).clm_apply (hf.comp continuous_snd)
  have hpc : HasCompactSupport (fun p : Space d × Space d => pairing A (f p.1) (f p.2)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hfc.prod hfc) ?_
    rintro ⟨x, y⟩ hp
    exact ⟨subset_tsupport f (fun hx => hp (by simp [hx])),
      subset_tsupport f (fun hy => hp (by simp [hy]))⟩
  have hi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  exact (integral_integral (hp.integrable_of_hasCompactSupport hpc)).symm.trans
    (pairing_integral_integral hi hi A)

private theorem integral_rotate
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite μ] [SFinite ν] [SFinite ρ]
    {g : (X × Y) × Z → ℝ} (hg : Integrable g ((μ.prod ν).prod ρ)) :
    (∫ x, ∫ y, ∫ z, g ((x, y), z) ∂ρ ∂ν ∂μ) =
      ∫ z, ∫ p, g (p, z) ∂(μ.prod ν) ∂ρ :=
  (integral_integral hg.integral_prod_left).trans (integral_integral_swap hg)

private theorem pairing_fubini {f : Space d → Space d → Fin d → ℝ}
    (hf : Continuous (fun p : Space d × Space d => f p.1 p.2))
    (hfc : ∀ z, HasCompactSupport (f z)) (A : Matrix (Fin d) (Fin d) ℝ)
    (hg : Integrable (fun p : (Space d × Space d) × Space d =>
      pairing A (f p.2 p.1.1) (f p.2 p.1.2)) ((volume.prod volume).prod volume)) :
    (∫ x, ∫ y, ∫ z, pairing A (f z x) (f z y)) =
      ∫ z, pairing A (∫ x, f z x) (∫ x, f z x) := by
  refine (integral_rotate hg).trans (integral_congr_ae ?_)
  filter_upwards with z
  exact pairing_slice (hf.comp (continuous_const.prodMk continuous_id)) (hfc z) A

private theorem convKernel_eq
    {φ : Space d → ℝ} {w : Space d → Fin d → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hw : Continuous w) (hwc : HasCompactSupport w) (a : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun p : Space d × Space d =>
      (∫ z, φ z * φ (z - a • (p.1 - p.2))) * (w p.1 ⬝ᵥ (A *ᵥ w p.2)))
      (volume.prod volume) ∧
    (∫ x, ∫ y, (∫ z, φ z * φ (z - a • (x - y))) * (w x ⬝ᵥ (A *ᵥ w y))) =
      ∫ z, pairing A (∫ x, φ (z + a • x) • w x) (∫ x, φ (z + a • x) • w x) := by
  let f (z x : Space d) := φ (z + a • x) • w x
  let g (p : (Space d × Space d) × Space d) := pairing A (f p.2 p.1.1) (f p.2 p.1.2)
  obtain ⟨hf, hfc⟩ := smear_joint hφ hφc hw hwc a
  obtain ⟨hg, hgc⟩ : Continuous g ∧ HasCompactSupport g := pairing_joint hwc hf hfc A
  have hgint : Integrable g ((volume.prod volume).prod volume) :=
    hg.integrable_of_hasCompactSupport hgc
  have hfc' (z : Space d) : HasCompactSupport (f z) :=
    hwc.smul_left (f := fun x => φ (z + a • x))
  simp only [kernel_translate]
  exact ⟨hgint.integral_prod_left, pairing_fubini (f := f) hf hfc' A hgint⟩


private theorem analytic_fourier_ray {g : Space d → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hg₀ : ∀ x, 0 ≤ g x) (ξ : Space d) :
    AnalyticOnNhd ℝ (fun r : ℝ => 𝓕 (fun x => (g x : ℂ)) (r • ξ)) univ := by
  -- The restriction of the Fourier transform to the ray is a complex MGF on a line.
  let ρ (x : Space d) := Real.toNNReal (g x)
  let μ := (volume : Measure (Space d)).withDensity (fun x => (ρ x : ℝ≥0∞))
  let X (x : Space d) := -2 * Real.pi * ⟪x, ξ⟫
  have hρ : Measurable ρ := continuous_real_toNNReal.measurable.comp hg.measurable
  have hX : Continuous X := by dsimp [X]; fun_prop
  have hExp : integrableExpSet X μ = univ := by
    ext t
    simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
    rw [integrable_withDensity_iff_integrable_smul hρ]
    have hc : Continuous (fun x => g x * Real.exp (t * X x)) := by fun_prop
    have hc' : HasCompactSupport (fun x => g x * Real.exp (t * X x)) :=
      hgc.mul_right
    simpa only [ρ, NNReal.smul_def, Real.coe_toNNReal _ (hg₀ _), smul_eq_mul] using
      hc.integrable_of_hasCompactSupport hc'
  have hAnalytic (z : ℂ) : AnalyticAt ℂ (complexMGF X μ) z :=
    analyticAt_complexMGF (by rw [hExp, interior_univ]; exact mem_univ _)
  have heq (r : ℝ) :
      𝓕 (fun x => (g x : ℂ)) (r • ξ) = complexMGF X μ ((r : ℂ) * Complex.I) := by
    rw [Real.fourier_eq', complexMGF, integral_withDensity_eq_integral_smul hρ]
    apply integral_congr_ae
    filter_upwards with x
    have harg : ((↑(-2 * Real.pi * ⟪x, r • ξ⟫) : ℂ) * Complex.I) =
        (r : ℂ) * Complex.I * (X x : ℂ) := by
      simp only [inner_smul_right, X, Complex.ofReal_mul]
      ring
    rw [harg, NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal _ (hg₀ x),
      smul_eq_mul, mul_comm]
  intro r _
  have hline : AnalyticAt ℝ (fun t : ℝ => (t : ℂ) * Complex.I) r :=
    (Complex.ofRealCLM.analyticAt r).mul analyticAt_const
  simp only [heq]
  exact ((hAnalytic ((r : ℂ) * Complex.I)).restrictScalars (𝕜 := ℝ)).comp
    (f := fun t : ℝ => (t : ℂ) * Complex.I) hline

private theorem eq_zero_of_convolution_eq_zero
    {g : Space d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hg₀ : ∀ x, 0 ≤ g x) (hgne : g ≠ 0)
    {v : Space d → ℂ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hvc : HasCompactSupport v)
    (hzero : ∀ z, ∫ x, v x * (g (z - x) : ℂ) = 0) : v = 0 := by
  let G (x : Space d) : ℂ := g x
  let V := hvc.toSchwartzMap hv
  have hGc : Continuous G := Complex.continuous_ofReal.comp hg
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport
    (hgc.comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have hVi : Integrable v := hv.continuous.integrable_of_hasCompactSupport hvc
  have hprod (ξ : Space d) : 𝓕 v ξ * 𝓕 G ξ = 0 := by
    rw [← Real.fourier_mul_convolution_eq hVi hGi, Real.fourier_eq']
    simp only [convolution_def, ContinuousLinearMap.mul_apply', G, hzero, smul_zero, integral_zero]
  have hG₀ : 𝓕 G 0 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
      by_contra! h
      exact hgne (funext h)
    have hgpos := hg.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hgc hg₀ hx
    rw [Real.fourier_eq']
    simp only [inner_zero_right, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_smul,
      G]
    have he : (∫ x, (g x : ℂ)) = Complex.ofReal (∫ x, g x) :=
      by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm
          (hg.integrable_of_hasCompactSupport (μ := volume) hgc)
    rw [he]
    exact fun h => (ne_of_gt hgpos) (Complex.ofReal_injective h)
  have hVcont : Continuous (𝓕 v) := by
    exact (𝓕 V).continuous
  -- Nonvanishing of the test transform near ξ would force the kernel transform
  -- to vanish on the entire ray, including at the origin.
  have hVzero (ξ : Space d) : 𝓕 v ξ = 0 := by
    by_contra hn
    have hne : ∀ᶠ r : ℝ in 𝓝 1, 𝓕 v (r • ξ) ≠ 0 := by
      have hc : Continuous (fun r : ℝ => 𝓕 v (r • ξ)) :=
        hVcont.comp (continuous_id.smul continuous_const)
      exact hc.continuousAt.eventually_ne (by simpa only [one_smul] using hn)
    have hRay : (fun r : ℝ => 𝓕 G (r • ξ)) =ᶠ[𝓝 (1 : ℝ)] 0 :=
      hne.mono fun r hr => (mul_eq_zero.mp (hprod (r • ξ))).resolve_left hr
    have he := (analytic_fourier_ray hg hgc hg₀ ξ).eq_of_eventuallyEq analyticOnNhd_const hRay
    have h := congrFun he 0
    change 𝓕 G ((0 : ℝ) • ξ) = (0 : ℂ) at h
    exact hG₀ (by simpa only [zero_smul] using h)
  have hinv := hv.continuous.fourierInv_fourier_eq hVi (show Integrable (𝓕 v) from (𝓕 V).integrable)
  rw [funext hVzero] at hinv
  ext x
  rw [← hinv]
  simp only [Real.fourierInv_eq, smul_zero, integral_zero, Pi.zero_apply]

private theorem smear_ne_zero
    {φ : Space d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ₀ : ∀ x, 0 ≤ φ x) (hφne : φ ≠ 0)
    {w : Space d → Fin d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwc : HasCompactSupport w) (hw₀ : w ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    (fun z : Space d => ∫ x, φ (z + a • x) • w x) ≠ 0 := by
  let g (z : Space d) := φ ((-a) • z)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hgc : HasCompactSupport g := hφc.comp_smul (neg_ne_zero.mpr ha.ne')
  have hg₀ (z : Space d) : 0 ≤ g z := hφ₀ _
  have hgne : g ≠ 0 := by
    intro hg
    apply hφne
    funext x
    change φ x = (0 : ℝ)
    have hx := congrFun hg ((-a)⁻¹ • x)
    change φ ((-a) • ((-a)⁻¹ • x)) = (0 : ℝ) at hx
    simpa only [smul_smul, mul_inv_cancel₀ (neg_ne_zero.mpr ha.ne'), one_smul] using hx
  intro hF
  apply hw₀
  funext x i
  change w x i = (0 : ℝ)
  let L : (Fin d → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  let v (x : Space d) := L (w x)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := L.contDiff.comp hw
  have hvc : HasCompactSupport v := hwc.comp_left L.map_zero
  have hvz : v = 0 := eq_zero_of_convolution_eq_zero hc hgc hg₀ hgne hv hvc (by
    intro z
    let f (x : Space d) := φ ((-a) • z + a • x) • w x
    have hfi : Integrable f volume :=
      (show Continuous f by dsimp [f]; fun_prop).integrable_of_hasCompactSupport
        (hwc.smul_left (f := fun x => φ ((-a) • z + a • x)))
    have he (x : Space d) : v x * (g (z - x) : ℂ) = L (f x) := by
      have hs : (-a) • (z - x) = (-a) • z + a • x := by
        rw [smul_sub, neg_smul a x, sub_neg_eq_add, neg_smul a z]
      simp only [v, g, f, hs, map_smul, Complex.real_smul, mul_comm]
    simp only [he, L.integral_comp_comm hfi]
    rw [show (∫ x, f x) = 0 from congrFun hF ((-a) • z), map_zero])
  have he := congrFun hvz x
  change Complex.ofRealCLM (w x i) = (0 : ℂ) at he
  rw [Complex.ofRealCLM_apply] at he
  exact Complex.ofReal_injective he

/-- The autocorrelation kernel has strictly positive pairing with every nonzero
smooth compactly supported test field when the matrix is positive definite. -/
theorem integral_integral_convKernel_pos {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ z, 0 ≤ φ z) (hφne : φ ≠ 0)
    {w : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w) (hw0 : w ≠ 0)
    {a : ℝ} (ha : 0 < a) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    0 < ∫ x, ∫ y, (∫ z, φ z * φ (z - a • (x - y))) * (w x ⬝ᵥ (A *ᵥ w y)) := by
  let F (z : Space d) := ∫ x, φ (z + a • x) • w x
  have hF : F ≠ 0 := smear_ne_zero hφ.continuous hφc hφ0 hφne hw hwc hw0 ha
  obtain ⟨z, hz⟩ : ∃ z, F z ≠ 0 := by
    by_contra! h
    exact hF (funext h)
  obtain ⟨hf, hfc⟩ := smear_joint hφ.continuous hφc hw.continuous hwc a
  obtain ⟨hFc, hFcs⟩ : Continuous F ∧ HasCompactSupport F :=
    compact_parameterIntegral (μ := volume) hf hfc
  let q (z : Space d) := pairing A (F z) (F z)
  have hqc : Continuous q := ((pairing A).continuous.comp hFc).clm_apply hFc
  have hqcs : HasCompactSupport q := hFcs.comp_left (g := fun u => pairing A u u) (by simp)
  have hq₀ (z : Space d) : 0 ≤ q z := by
    simpa only [q, pairing_apply, star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (F z)
  have hqz : 0 < q z := by
    simpa only [q, pairing_apply, star_trivial] using hA.dotProduct_mulVec_pos hz
  rw [(convKernel_eq hφ.continuous hφc hw.continuous hwc a A).2]
  exact hqc.integral_pos_of_hasCompactSupport_nonneg_nonzero hqcs hq₀ hqz.ne'

end MatrixChaos.FourierPos
