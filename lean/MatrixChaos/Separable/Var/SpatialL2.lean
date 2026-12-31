module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance
import MatrixChaos.Triadic.Mart.Spatial
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Ring

/-! # Spatial integration of the linear projection in probability L² -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace MatrixChaos.Separable

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure S}

/-- A uniform second-moment bound gives product square integrability on a finite
spatial measure. -/
theorem memLp_two_prod_of_integral_sq_le [IsFiniteMeasure μ] {u : Ω × S → ℝ}
    (hm : Measurable u) (hu : ∀ x, MemLp (fun ω => u (ω, x)) 2 P)
    {C : ℝ} (hC : ∀ x, (∫ ω, u (ω, x) ^ 2 ∂P) ≤ C) :
    MemLp u 2 (P.prod μ) := by
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have hi := (hm.pow_const 2).aestronglyMeasurable (μ := P.prod μ)
  refine (integrable_prod_iff' hi).2 ⟨.of_forall fun x =>
    (memLp_two_iff_integrable_sq (hu x).aestronglyMeasurable).1 (hu x), ?_⟩
  refine (integrable_const C).mono' ((hm.pow_const 2).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) (.of_forall fun x => ?_)
  simpa only [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (integral_nonneg (fun ω => sq_nonneg (u (ω, x))))] using hC x

omit [IsProbabilityMeasure P] in
/-- The probability (L^2) inner product of real random variables is the integral
of their product. -/
theorem inner_toLp_real {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hω hω'
  rw [hω, hω', RCLike.inner_apply, conj_trivial, mul_comm]

private theorem inner_spatial_integral [IsFiniteMeasure μ] {u : Ω × S → ℝ}
    (hm : Measurable u) (hu : MemLp u 2 (P.prod μ))
    (hsec : ∀ x, MemLp (fun ω => u (ω, x)) 2 P)
    (z : Lp ℝ 2 P) :
    ⟪(Triadic.memLp_two_integral_spatial hm hu).toLp (fun ω => ∫ x, u (ω, x) ∂μ), z⟫_ℝ =
      ∫ x, ⟪(hsec x).toLp (fun ω => u (ω, x)), z⟫_ℝ ∂μ := by
  have hz {f : Ω → ℝ} (hf : MemLp f 2 P) :
      ⟪hf.toLp f, z⟫_ℝ = ∫ ω, f ω * z ω ∂P := by
    conv_lhs => rw [← Lp.toLp_coeFn z (Lp.memLp z), inner_toLp_real]
  simp_rw [hz, ← integral_mul_const]
  exact integral_integral_swap (hu.integrable_mul ((Lp.memLp z).comp_fst μ))

/-- The variance of the joint field pairing dominates its projection onto the
integrated, centred (L^2) noise. -/
theorem variance_ge_spatial_projection [IsFiniteMeasure μ] {u : Ω × S → ℝ}
    (hm : Measurable u) (hu : MemLp u 2 (P.prod μ))
    (hsec : ∀ x, MemLp (fun ω => u (ω, x)) 2 P)
    {F : S → Lp ℝ 2 P} (hF : Integrable F μ) (β : ℝ)
    (hc : ∀ x, ∫ ω, (F x) ω ∂P = 0)
    (hcross : ∀ x y, ⟪(hsec x).toLp (fun ω => u (ω, x)), F y⟫_ℝ = β * ⟪F x, F y⟫_ℝ) :
    β ^ 2 * (∫ x, ∫ y, ⟪F x, F y⟫_ℝ ∂μ ∂μ) ≤ variance (fun ω => ∫ x, u (ω, x) ∂μ) P ∧
      MemLp (fun ω => ∫ x, u (ω, x) ∂μ) 2 P := by
  let B := ∫ x, F x ∂μ
  let V := fun ω => ∫ x, u (ω, x) ∂μ
  have hV : MemLp V 2 P := Triadic.memLp_two_integral_spatial hm hu
  let A := hV.toLp V
  have hB (z : Lp ℝ 2 P) : (∫ x, ⟪F x, z⟫_ℝ ∂μ) = ⟪B, z⟫_ℝ := by
    calc
      _ = ∫ x, ⟪z, F x⟫_ℝ ∂μ := integral_congr_ae (.of_forall fun x => real_inner_comm _ _)
      _ = _ := (integral_inner hF z).trans (real_inner_comm _ _)
  have hAA : ⟪A, B⟫_ℝ = β * ⟪B, B⟫_ℝ := by
    rw [← integral_inner hF A]
    have he (y : S) : ⟪A, F y⟫_ℝ = β * ⟪B, F y⟫_ℝ := by
      change ⟪(Triadic.memLp_two_integral_spatial hm hu).toLp
        (fun ω => ∫ x, u (ω, x) ∂μ), F y⟫_ℝ = _
      rw [inner_spatial_integral hm hu hsec]
      simp_rw [hcross, integral_const_mul, hB]
    simp_rw [he, integral_const_mul, integral_inner hF B]
    rfl
  have hBB : (∫ x, ∫ y, ⟪F x, F y⟫_ℝ ∂μ ∂μ) = ⟪B, B⟫_ℝ := by
    simp_rw [integral_inner hF]
    exact hB B
  let I := (memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp (fun _ => 1)
  have hI (z : Lp ℝ 2 P) : ⟪I, z⟫_ℝ = ∫ ω, z ω ∂P := by
    change ⟪(memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp (fun _ => 1), z⟫_ℝ = _
    conv_lhs => rw [← Lp.toLp_coeFn z (Lp.memLp z), inner_toLp_real]
    simp only [one_mul]
  have hIB : ⟪I, B⟫_ℝ = 0 := by
    rw [← integral_inner hF I]
    simp only [hI, hc, integral_zero]
  let C := A - (∫ ω, V ω ∂P) • I
  have hCB : ⟪C, B⟫_ℝ = β * ⟪B, B⟫_ℝ := by
    simp only [C, inner_sub_left, real_inner_smul_left, hAA, hIB, mul_zero, sub_zero]
  have hC : (⇑C) =ᵐ[P] fun ω => V ω - ∫ ξ, V ξ ∂P := by
    filter_upwards [Lp.coeFn_sub A ((∫ ω, V ω ∂P) • I), hV.coeFn_toLp,
      Lp.coeFn_smul (∫ ω, V ω ∂P) I, (memLp_const (μ := P) (p := 2) (1 : ℝ)).coeFn_toLp]
      with ω hω hAω hsω hIω
    change A ω = V ω at hAω
    change I ω = 1 at hIω
    rw [hω, Pi.sub_apply, hsω, Pi.smul_apply, hAω, hIω, smul_eq_mul, mul_one]
  have hvar : variance V P = ‖C‖ ^ 2 := by
    rw [variance_eq_integral hV.aemeasurable, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hC] with ω hω
    simp only [hω, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  refine ⟨?_, hV⟩
  rw [hBB, hvar, real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖C - β • B‖
  rw [norm_sub_sq_real, real_inner_smul_right, hCB, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at h
  linarith only [h]

/-- Variance passes to a square-integrable limit along any filter. -/
theorem tendsto_variance_of_eLpNorm_sub {ι : Type*} {l : Filter ι} {u : ι → Ω → ℝ}
    {Z : Ω → ℝ} (hu : ∀ t, MemLp (u t) 2 P) (hZ : MemLp Z 2 P)
    (h : Tendsto (fun t => eLpNorm (fun ω => u t ω - Z ω) 2 P) l (𝓝 0)) :
    Tendsto (fun t => variance (u t) P) l (𝓝 (variance Z P)) := by
  have hU := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu Z hZ).2 h
  let I := (memLp_const (μ := P) (p := 2) (1 : ℝ)).toLp (fun _ => 1)
  have hm {f : Ω → ℝ} (hf : MemLp f 2 P) : ⟪I, hf.toLp f⟫_ℝ = ∫ ω, f ω ∂P := by
    simp only [I, inner_toLp_real, one_mul]
  have hs {f : Ω → ℝ} (hf : MemLp f 2 P) :
      variance f P = ⟪hf.toLp f, hf.toLp f⟫_ℝ - ⟪I, hf.toLp f⟫_ℝ ^ 2 := by
    simp only [variance_eq_sub hf, inner_toLp_real, hm, pow_two, Pi.mul_apply]
  rw [hs hZ]
  exact ((hU.inner (𝕜 := ℝ) hU).sub
    ((tendsto_const_nhds (x := I)).inner (𝕜 := ℝ) hU |>.pow 2)).congr (fun t => (hs (hu t)).symm)

end MatrixChaos.Separable
