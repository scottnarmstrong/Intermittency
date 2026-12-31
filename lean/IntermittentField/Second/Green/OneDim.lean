module

public import SpontaneousStochasticity.Frozen.Defs.OpenCube
public import SpontaneousStochasticity.Radial.HarmonicMean
import IntermittentField.Second.Green.Interior
import IntermittentField.Second.Green.Reflect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The field `F` of the splitting, in every dimension

`sections/10-second.tex:69`. On `Q = (-3/2, 3/2)^d`, with `-Δw = b` weakly, there is a field `F`, continuous
on `Q̄` and bounded by `‖b‖_∞`, such that `∇w + F` is componentwise weakly harmonic. In `d ≥ 2` it is the
Newtonian field of `b` (the paper's `Γ * b`). In `d = 1`, which the paper's argument does not cover, it is the
primitive of `b`.
-/

public section

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Newton Homogenization Set
open scoped ENNReal

namespace IntermittentField

/-- In one dimension the primitive `B` of `b` satisfies `∫_Q B θ' = -∫_Q b θ`. -/
private theorem sgfield_one {b : Vec 1 → ℝ}
    (hb : IntegrableOn b (openCube (0 : Vec 1) 3)) {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec 1) 3), ‖b x‖ ≤ B) (hB0 : 0 ≤ B) :
    ∃ F : Vec 1 → ℝ, Continuous (fun x => F x) ∧ (∀ x ∈ openCube (0 : Vec 1) 3, |F x| ≤ 3 * B) ∧
      ∀ θ : Vec 1 → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → tsupport θ ⊆ openCube (0 : Vec 1) 3 →
        ∫ x in openCube (0 : Vec 1) 3, F x * fderiv ℝ θ x (basisVec 0) =
          -∫ x in openCube (0 : Vec 1) 3, b x * θ x := by
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hemb := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' openCube (0 : Vec 1) 3 =
      Ioo (-(3 / 2) : ℝ) (3 / 2) := by
    ext t
    simp [openCube]
  have hcov : ∀ h : Vec 1 → ℝ, ∫ x in openCube (0 : Vec 1) 3, h x =
      ∫ t in (-(3 / 2) : ℝ)..(3 / 2), h (fun _ => t) := fun h => by
    have e := hmp.setIntegral_preimage_emb hemb h (openCube (0 : Vec 1) 3)
    rw [hpre] at e
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact e.symm
  set β : ℝ → ℝ := fun t => b (fun _ => t) with hβ
  have hβI : IntervalIntegrable β volume (-(3 / 2)) (3 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num), ← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).2 hb
  have hβB : ∀ᵐ t ∂volume.restrict (Ioo (-(3 / 2) : ℝ) (3 / 2)), ‖β t‖ ≤ B := by
    rw [← hpre]
    exact (hmp.restrict_preimage_emb hemb _).quasiMeasurePreserving.ae hB
  set P : ℝ → ℝ := fun t => ∫ s in (-(3 / 2) : ℝ)..t, β s with hP
  have hPc : ContinuousOn P (uIcc (-(3 / 2)) (3 / 2)) :=
    intervalIntegral.continuousOn_primitive_interval' hβI left_mem_uIcc
  have hu : uIcc (-(3 / 2) : ℝ) (3 / 2) = Icc (-(3 / 2)) (3 / 2) := uIcc_of_le (by norm_num)
  -- the primitive, frozen outside `[-3/2, 3/2]`
  set proj : ℝ → ℝ := fun t => max (-(3 / 2)) (min t (3 / 2)) with hproj
  have hproj_mem : ∀ t, proj t ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hproj_id : ∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), proj t = t := fun t ht => by
    simp only [hproj, min_eq_left ht.2, max_eq_right ht.1]
  refine ⟨fun x => P (proj (x 0)), ?_, fun x hx => ?_, fun θ hθ hs => ?_⟩
  · refine (hu ▸ hPc).comp_continuous ?_ fun x => hproj_mem _
    exact continuous_const.max ((continuous_apply 0).min continuous_const)
  · have hx0 : x 0 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by
      simpa [neg_div] using mem_univ_pi.1 hx 0
    simp only [hproj_id _ (Ioo_subset_Icc_self hx0), hP]
    have hle : -(3 / 2) ≤ x 0 := hx0.1.le
    have hsub : Ioo (-(3 / 2) : ℝ) (x 0) ⊆ Ioo (-(3 / 2)) (3 / 2) := Ioo_subset_Ioo_right hx0.2.le
    rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
    refine (norm_setIntegral_le_of_norm_le_const_ae' measure_Ioo_lt_top
      ((ae_restrict_iff' measurableSet_Ioo).1 (ae_restrict_of_ae_restrict_of_subset hsub hβB))).trans ?_
    rw [Real.volume_real_Ioo_of_le hle]
    nlinarith [hx0.2]
  set τ : ℝ → ℝ := fun t => θ (fun _ => t) with hτ
  have hτc : ContDiff ℝ (⊤ : ℕ∞) τ := hθ.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hτd : ∀ t, deriv τ t = fderiv ℝ θ (fun _ => t) (basisVec 0) := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (fun _ => s : Vec 1)) (basisVec 0) t := by
      refine hasDerivAt_pi.2 fun i => ?_
      rw [Subsingleton.elim i 0]
      simpa [basisVec] using hasDerivAt_id' t
    exact ((hθ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hτ0 : ∀ t : ℝ, t = -(3 / 2) ∨ t = 3 / 2 → τ t = 0 := fun t ht => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h' := tsupport_comp_subset_preimage θ (f := fun s : ℝ => (fun _ => s : Vec 1))
      (continuous_pi fun _ => continuous_id) h
    have := mem_univ_pi.1 (hs h') 0
    simp only [Pi.zero_apply, zero_sub, zero_add, mem_Ioo] at this
    rcases ht with rfl | rfl <;> linarith [this.1, this.2]
  have hPa : AbsolutelyContinuousOnInterval P (-(3 / 2)) (3 / 2) :=
    hβI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hτa : AbsolutelyContinuousOnInterval τ (-(3 / 2)) (3 / 2) :=
    (hτc.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hibp := hPa.integral_mul_deriv_eq_deriv_mul hτa
  rw [hτ0 _ (Or.inl rfl), hτ0 _ (Or.inr rfl), mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  rw [hcov, hcov]
  refine (intervalIntegral.integral_congr fun t ht => ?_).trans (hibp.trans (congrArg Neg.neg ?_))
  · simp only [hproj_id t (hu ▸ ht), hτd]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hβI.ae_hasDerivAt_integral] with t ht htm
    rw [(ht (uIoc_subset_uIcc htm) _ left_mem_uIcc).deriv]

/-- **The splitting.** On `Q = (-3/2, 3/2)^d`, with `-Δw = b ∈ L^∞` weakly, there is a continuous field `F`,
bounded by `‖b‖_∞`, with `∇w + F` componentwise weakly harmonic. -/
theorem sgfield_exists (d : ℕ) [NeZero d] {b : Vec d → ℝ}
    (hb : MemLp b ∞ (volume.restrict (openCube (0 : Vec d) 3))) {B : ℝ}
    (hB : ∀ᵐ x ∂volume.restrict (openCube (0 : Vec d) 3), ‖b x‖ ≤ B) (hB0 : 0 ≤ B)
    {w : Vec d → ℝ} {G : Fin d → Vec d → ℝ}
    (hG : ∀ k, IntegrableOn (G k) (openCube (0 : Vec d) 3))
    (hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube (0 : Vec d) 3 → ∀ k,
      ∫ x in openCube (0 : Vec d) 3, w x * euclideanCoordDeriv k φ x =
        -∫ x in openCube (0 : Vec d) 3, G k x * φ x)
    (hdiv : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ openCube (0 : Vec d) 3 →
      ∫ x in openCube (0 : Vec d) 3, ∑ k, G k x * euclideanCoordDeriv k φ x =
        ∫ x in openCube (0 : Vec d) 3, b x * φ x) :
    ∃ F : Fin d → Vec d → ℝ, (∀ k, ContinuousOn (F k) (closure (openCube (0 : Vec d) 3))) ∧
      (∀ k, ∀ x ∈ openCube (0 : Vec d) 3, |F k x| ≤ 3 * (d + 1) * B) ∧
      ∀ k (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ openCube (0 : Vec d) 3 →
        ∫ x in openCube (0 : Vec d) 3, (G k x + F k x) * euclideanCoordLaplacian ψ x = 0 := by
  have hQ : openCube (0 : Vec d) 3 = openCube (0 : Vec d) ((3 : ℝ) ^ (1 : ℤ)) := by rw [zpow_one]
  have hfin : IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) 3)) :=
    ⟨by simp [Measure.restrict_apply, Classical.volume_openCube_side (d := d) 0 three_pos]⟩
  rcases (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).lt_or_eq with hd | rfl
  · have hb' := hQ ▸ hb
    have hlp : lpNorm b ∞ (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ (1 : ℤ)))) ≤ B := by
      rw [← hQ, ← toReal_eLpNorm, eLpNorm_exponent_top]
      exact ENNReal.toReal_le_of_le_ofReal hB0 (eLpNormEssSup_le_of_ae_bound hB)
      exact hb.aestronglyMeasurable
    refine ⟨fun k x => newtonField 0 ((3 : ℝ) ^ (1 : ℤ)) b x k,
      fun k => hQ ▸ sgint_field_continuousOn hd hb' k, fun k x hx => ?_, fun k ψ hψ hc hs => ?_⟩
    · refine (PiLp.norm_apply_le _ k).trans ((newton_field_norm_le (by omega) (by positivity) hb'
        (subset_closure (hQ ▸ hx))).trans ?_)
      rw [zpow_one] at hlp ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) d, lpNorm_nonneg (f := b) (p := ∞)
        (μ := volume.restrict (openCube (0 : Vec d) 3))]
    · have h := sgh_harmonic (z := (0 : Vec d)) (a := (3 : ℝ) ^ (1 : ℤ)) (b := b) (w := w) (G := G)
        (by omega) (by positivity) hb' (hQ ▸ hG) (hQ ▸ hGrad) (hQ ▸ hdiv) k hψ hc (hQ ▸ hs)
      rwa [← hQ] at h
  · obtain ⟨F, hFc, hFb, hF⟩ := sgfield_one (hb.integrable le_top) hB hB0
    refine ⟨fun _ => F, fun _ => hFc.continuousOn, fun _ x hx => (hFb x hx).trans (by norm_num; linarith),
      fun k ψ hψ hc hs => ?_⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    set θ : Vec 1 → ℝ := euclideanCoordDeriv 0 ψ with hθ
    have hθc : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_euclideanCoordDeriv hψ 0
    have hθs : tsupport θ ⊆ openCube (0 : Vec 1) 3 :=
      (tsupport_euclideanCoordDeriv_subset_tsupport 0 ψ).trans hs
    have hΔ : ∀ x, euclideanCoordLaplacian ψ x = euclideanCoordDeriv 0 θ x := fun x => by
      rw [euclideanCoordLaplacian, Fin.sum_univ_one]; rfl
    have h1 := hdiv θ hθc (hasCompactSupport_euclideanCoordDeriv hc 0) hθs
    simp only [Fin.sum_univ_one] at h1
    have h2 := hF θ hθc hθs
    have hd : Continuous (euclideanCoordDeriv 0 θ) :=
      (contDiff_euclideanCoordDeriv hθc 0).continuous
    have hdc : HasCompactSupport (euclideanCoordDeriv 0 θ) :=
      hasCompactSupport_euclideanCoordDeriv (hasCompactSupport_euclideanCoordDeriv hc 0) 0
    obtain ⟨M, hM⟩ := hd.bounded_above_of_compact_support hdc
    have hI1 : IntegrableOn (fun x => G 0 x * euclideanCoordDeriv 0 θ x) (openCube (0 : Vec 1) 3) :=
      (hG 0).mul_bdd hd.aestronglyMeasurable (Filter.Eventually.of_forall hM)
    have hI2 : IntegrableOn (fun x => F x * euclideanCoordDeriv 0 θ x) (openCube (0 : Vec 1) 3) :=
      (hd.integrable_of_hasCompactSupport hdc).restrict.bdd_mul
        hFc.aestronglyMeasurable ((ae_restrict_iff' (sgref_measurableSet _ _)).2
          (Filter.Eventually.of_forall fun x hx => (Real.norm_eq_abs _).le.trans (hFb x hx)))
    simp only [hΔ, add_mul]
    rw [integral_add hI1 hI2, h1]
    simp only [euclideanCoordDeriv] at h2 ⊢
    rw [h2, add_neg_cancel]

end IntermittentField
