module

public import Homogenization.Ambient.Euclidean
public import Mathlib.Analysis.Normed.Lp.Matrix
public import AZCondensed.LocalStability.Fresh.SobolevLipschitz
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! # The fractional seminorm split at a prescribed length scale -/

public section

open MeasureTheory Homogenization Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.LocalStability

private theorem fresh_radial_split (d : ℕ) [NeZero d] {R A B : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫⁻ z : Vec d, ENNReal.ofReal
      (if ‖z‖ ≤ R then A * ‖z‖ ^ (3 / 2 - (d : ℝ))
        else B * ‖z‖ ^ (-(d : ℝ) - 1 / 2))) =
      ENNReal.ofReal ((d : ℝ) * volume.real (Metric.ball (0 : Vec d) 1) *
        (A * (2 / 3) * R ^ (3 / 2 : ℝ) + B * 2 * R ^ (-(1 / 2 : ℝ)))) := by
  let g (r : ℝ) := if r ≤ R then A * r ^ (3 / 2 - (d : ℝ))
      else B * r ^ (-(d : ℝ) - 1 / 2)
  let w (r : ℝ) := r ^ (Module.finrank ℝ (Vec d) - 1) • g r
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hdim : Module.finrank ℝ (Vec d) = d := by simp [Vec]
  have hw (r : ℝ) (hr : 0 < r) :
      w r = if r ≤ R then A * r ^ (1 / 2 : ℝ) else B * r ^ (-(3 / 2 : ℝ)) := by
    have hexp : ((d - 1 : ℕ) : ℝ) = d - 1 := by simpa using (Nat.cast_sub (R := ℝ) hd)
    simp only [w, hdim, smul_eq_mul, ← Real.rpow_natCast, hexp, g]
    split_ifs
    · rw [mul_left_comm, ← Real.rpow_add hr]
      congr 2
      ring
    · rw [mul_left_comm, ← Real.rpow_add hr]
      congr 2
      ring
  have hnear : EqOn w (fun r ↦ A * r ^ (1 / 2 : ℝ)) (Ioc 0 R) := fun r hr ↦ by
    rw [hw r hr.1, ite_eq_left hr.2]
  have hfar : EqOn w (fun r ↦ B * r ^ (-(3 / 2 : ℝ))) (Ioi R) := fun r hr ↦ by
    rw [hw r (hR.trans hr), ite_eq_right (not_le_of_gt hr)]
  have hi₁ : IntegrableOn w (Ioc 0 R) :=
    (integrableOn_congr_fun hnear measurableSet_Ioc).2
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < (1 / 2 : ℝ))).1.const_mul A)
  have hi₂ : IntegrableOn w (Ioi R) :=
    (integrableOn_congr_fun hfar measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR).const_mul B)
  have hi : IntegrableOn w (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le]
    exact hi₁.union hi₂
  have hgi : Integrable (fun z : Vec d ↦ g ‖z‖) volume :=
    (integrable_fun_norm_addHaar volume).2 hi
  have hg (z : Vec d) : 0 ≤ g ‖z‖ := by
    dsimp [g]
    split_ifs <;> positivity
  change (∫⁻ z : Vec d, ENNReal.ofReal (g ‖z‖)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg),
    integral_fun_norm_addHaar volume g, hdim, nsmul_eq_mul, smul_eq_mul]
  have hwint : (∫ r in Ioi 0, w r) =
      A * (2 / 3) * R ^ (3 / 2 : ℝ) + B * 2 * R ^ (-(1 / 2 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union (s := Ioc (0 : ℝ) R) (t := Ioi R) (disjoint_left.2 fun r hr₁ hr₂ ↦ (not_le_of_gt hr₂) hr₁.2)
        measurableSet_Ioi hi₁ hi₂,
      setIntegral_congr_fun measurableSet_Ioc hnear, setIntegral_congr_fun measurableSet_Ioi hfar,
      integral_const_mul, integral_const_mul,
      ← intervalIntegral.integral_of_le hR.le,
      integral_rpow (Or.inl (by norm_num : -1 < (1 / 2 : ℝ))),
      integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hR]
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
      Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    ring
  change ENNReal.ofReal ((d : ℝ) * (volume.real (Metric.ball (0 : Vec d) 1) *
    ∫ r in Ioi 0, r ^ (d - 1) • g r)) = _
  have hwint' : (∫ r in Ioi 0, r ^ (d - 1) • g r) =
      A * (2 / 3) * R ^ (3 / 2 : ℝ) + B * 2 * R ^ (-(1 / 2 : ℝ)) := by
    simpa only [w, hdim] using hwint
  rw [hwint']
  congr 1
  ring

private theorem fresh_pair_split {d : ℕ} [NeZero d] {E : Type*}
    [NormedAddCommGroup E] {U : Set (Vec d)} (hvol : volume U ≠ 0)
    (hvol' : volume U ≠ ⊤) (f : Vec d → E) {R A B : ℝ}
    (hR : 0 < R)
    (hLip : ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U,
      ‖f x - f y‖ ≤ A * ‖x - y‖)
    (hb : ∀ᵐ x ∂volume.restrict U, ‖f x‖ ≤ B) :
    (volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (‖f x - f y‖ ^ 2 * euclideanDist x y ^ (-(d : ℝ) - 1 / 2)) ≤
      ENNReal.ofReal ((d : ℝ) * volume.real (Metric.ball (0 : Vec d) 1) *
        (A ^ 2 * (2 / 3) * R ^ (3 / 2 : ℝ) +
          (2 * B) ^ 2 * 2 * R ^ (-(1 / 2 : ℝ)))) := by
  let g (z : Vec d) := ENNReal.ofReal
    (if ‖z‖ ≤ R then A ^ 2 * ‖z‖ ^ (3 / 2 - (d : ℝ))
      else (2 * B) ^ 2 * ‖z‖ ^ (-(d : ℝ) - 1 / 2))
  have hg : Measurable g := by
    unfold g
    apply Measurable.ennreal_ofReal
    apply Measurable.ite (measurableSet_le measurable_norm measurable_const)
    · fun_prop
    · fun_prop
  let D := ENNReal.ofReal ((d : ℝ) * volume.real (Metric.ball (0 : Vec d) 1) *
        (A ^ 2 * (2 / 3) * R ^ (3 / 2 : ℝ) +
          (2 * B) ^ 2 * 2 * R ^ (-(1 / 2 : ℝ))))
  have hinner : ∀ᵐ x ∂volume.restrict U,
      (∫⁻ y in U, ENNReal.ofReal
        (‖f x - f y‖ ^ 2 * euclideanDist x y ^ (-(d : ℝ) - 1 / 2))) ≤ D := by
    filter_upwards [hLip, hb] with x hx hxb
    have hpt : ∀ᵐ y ∂volume.restrict U,
        ENNReal.ofReal (‖f x - f y‖ ^ 2 *
          euclideanDist x y ^ (-(d : ℝ) - 1 / 2)) ≤ g (x - y) := by
      filter_upwards [hx, hb] with y hxy hyb
      by_cases he : x = y
      · subst y
        simp
      have hxypos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have hdxy : ‖x - y‖ ≤ euclideanDist x y := by
        rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
        exact HilbertVec.norm_le_norm_ofVec _
      have hpow : euclideanDist x y ^ (-(d : ℝ) - 1 / 2) ≤
          ‖x - y‖ ^ (-(d : ℝ) - 1 / 2) :=
        Real.rpow_le_rpow_of_nonpos hxypos hdxy (by linarith [Nat.cast_nonneg (α := ℝ) d])
      apply ENNReal.ofReal_le_ofReal
      split_ifs with h
      · calc
          _ ≤ (A * ‖x - y‖) ^ 2 * ‖x - y‖ ^ (-(d : ℝ) - 1 / 2) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hpow
              (Real.rpow_nonneg (euclideanDist_nonneg _ _) _) (sq_nonneg _)
          _ = _ := by
            rw [mul_pow, mul_assoc, ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_add hxypos]
            rw [show ((2 : ℕ) : ℝ) + (-(d : ℝ) - 1 / 2) = 3 / 2 - (d : ℝ) by norm_num; ring]
      · have hbxy : ‖f x - f y‖ ≤ 2 * B := by
          exact (norm_sub_le _ _).trans (by linarith)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbxy 2) hpow
          (Real.rpow_nonneg (euclideanDist_nonneg _ _) _) (sq_nonneg _)
    calc
      _ ≤ ∫⁻ y in U, g (x - y) := lintegral_mono_ae hpt
      _ ≤ ∫⁻ y, g (x - y) ∂volume := setLIntegral_le_lintegral U _
      _ = ∫⁻ z, g z ∂volume := (volume.measurePreserving_sub_left x).lintegral_comp hg
      _ = D := fresh_radial_split d hR (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ (volume U)⁻¹ * ∫⁻ _ in U, D :=
      mul_le_mul' le_rfl (lintegral_mono_ae hinner)
    _ = D := by
      rw [setLIntegral_const, mul_comm D, ← mul_assoc, ENNReal.inv_mul_cancel hvol hvol', one_mul]

private theorem fresh_entry_le_opNorm {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (i : Fin m) (j : Fin d) :
    ‖M i j‖ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
  let e := EuclideanSpace.single j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hentry : (T e) i = M i j := by
    change (Matrix.toEuclideanLin M e) i = _
    rw [Matrix.toLpLin_apply]
    simp [e, Matrix.mulVec, dotProduct, EuclideanSpace.single]
  change ‖M i j‖ ≤ ‖T‖
  calc
    _ = |(T e) i| := by rw [hentry, Real.norm_eq_abs]
    _ ≤ ‖T e‖ := HilbertVec.abs_apply_le_norm _ _
    _ ≤ ‖T‖ := by simpa only [he, mul_one] using T.le_opNorm e

private theorem fresh_memLp_jacobian {d m : ℕ} {U : Set (Vec d)}
    (f : Fin m → W1pFunction U ⊤) :
    MemLp (fun x ↦ LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanLin (fun i j ↦ (f i).grad x j : Matrix (Fin m) (Fin d) ℝ)))
      ⊤ (volume.restrict U) := by
  let T : Matrix (Fin m) (Fin d) ℝ →ₗ[ℝ] (HilbertVec d →L[ℝ] HilbertVec m) :=
    ((Matrix.toEuclideanLin (m := Fin m) (n := Fin d) (𝕜 := ℝ)).trans
      LinearMap.toContinuousLinearMap).toLinearMap
  have hmem : MemLp (fun x ↦ (fun i j ↦ (f i).grad x j : Matrix (Fin m) (Fin d) ℝ))
      ⊤ (volume.restrict U) := memLp_pi_iff.mpr fun i ↦ memLp_pi_iff.mpr (f i).gradMemLp
  change MemLp ((LinearMap.toContinuousLinearMap T) ∘
    (fun x i j ↦ (f i).grad x j)) ⊤ (volume.restrict U)
  exact (LinearMap.toContinuousLinearMap T).comp_memLp' hmem

private theorem fresh_ae_ae_vector_lipschitz {d m : ℕ} {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (hne : U.Nonempty) (f : Fin m → W1pFunction U ⊤)
    {G : ℝ} (hG : 0 ≤ G)
    (hcoord : ∀ i j, eLpNorm (fun x ↦ (f i).grad x j) ⊤ (volume.restrict U) ≤ ENNReal.ofReal G) :
    ∀ᵐ x ∂volume.restrict U, ∀ᵐ y ∂volume.restrict U,
      ‖HilbertVec.ofVec (fun i ↦ f i x) - HilbertVec.ofVec (fun i ↦ f i y)‖ ≤
        ((m : ℝ) * (d * G)) * ‖x - y‖ := by
  have hlip₀ (i : Fin m) := ae_ae_norm_sub_le_of_weak_gradient_bound hU hne (f i)
    (B := G) hG (hcoord i)
  have h : ∀ᵐ x ∂volume.restrict U, ∀ i,
      ∀ᵐ y ∂volume.restrict U, ‖f i x - f i y‖ ≤ d * G * ‖x - y‖ :=
    ae_all_iff.mpr hlip₀
  filter_upwards [h] with x hx
  filter_upwards [ae_all_iff.mpr hx] with y hy
  let v : Vec m := fun i ↦ f i x - f i y
  have hv : ‖v‖ ≤ d * G * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 hy
  calc
    _ = ‖HilbertVec.ofVec v‖ := rfl
    _ ≤ (m : ℝ) * ‖v‖ := HilbertVec.norm_ofVec_le_mul_norm _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hv (by positivity)

/-- Equation (7.15). Splitting the normalized fractional seminorm of a bounded Sobolev function at
distance three to the cutoff scale gives separate gradient and value bounds. The squared seminorm is
written as the extended double integral with only the outer integral normalized, as in Section 2.1.
The finite-dimensional target is represented by its scalar weak Sobolev
coordinates, with the Euclidean norm and the induced operator norm on its
Jacobian (in particular, dimensions one and `d`). -/
theorem exists_fracSeminorm_quarter_sq_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, m ≤ d → ∀ {U : Set (Vec d)} (_ : IsOpenBoundedConvexDomain U)
      (_ : U.Nonempty) (f : Fin m → W1pFunction U ⊤) (L : ℤ),
      let F (x : Vec d) := HilbertVec.ofVec (fun i ↦ f i x)
      let DF (x : Vec d) := LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin (fun i j ↦ (f i).grad x j : Matrix (Fin m) (Fin d) ℝ))
      (volume U)⁻¹ * ∫⁻ x in U, ∫⁻ y in U,
        ENNReal.ofReal (‖F x - F y‖ ^ 2 * euclideanDist x y ^ (-(d : ℝ) - 1 / 2)) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (3 * (L : ℝ) / 2) *
          (eLpNorm DF ⊤ (volume.restrict U)).toReal ^ 2 +
        C * (3 : ℝ) ^ (-(L : ℝ) / 2) *
          (eLpNorm F ⊤ (volume.restrict U)).toReal ^ 2) := by
  let D := (d : ℝ) * volume.real (Metric.ball (0 : Vec d) 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 1 + D * ((d : ℝ) ^ 4 + 8)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m hmd U hU hne f L F DF
  let μ : Measure (Vec d) := volume.restrict U
  have : IsFiniteMeasure μ := hU.isFiniteMeasure_restrict_volume
  have hvol : volume U ≠ 0 := hU.isOpen.measure_ne_zero volume hne
  have hvol' : volume U ≠ ⊤ := by
    have h := measure_lt_top μ univ
    rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top] at h
  let B := (eLpNorm F ⊤ μ).toReal
  let G := (eLpNorm DF ⊤ μ).toReal
  have hFmem : MemLp F ⊤ μ := by
    have hmem : MemLp (fun x i ↦ f i x) ⊤ μ := memLp_pi_iff.mpr fun i ↦ (f i).memLp
    change MemLp ((HilbertVec.ofVecL m) ∘ (fun x i ↦ f i x)) ⊤ μ
    exact (HilbertVec.ofVecL m).comp_memLp' hmem
  have hGmem : MemLp DF ⊤ μ := fresh_memLp_jacobian f
  have hG : ENNReal.ofReal G = eLpNorm DF ⊤ μ :=
    ENNReal.ofReal_toReal hGmem.eLpNorm_ne_top
  have hB : ENNReal.ofReal B = eLpNorm F ⊤ μ :=
    ENNReal.ofReal_toReal hFmem.eLpNorm_ne_top
  have hcoord (i : Fin m) (j : Fin d) :
      eLpNorm (fun x ↦ (f i).grad x j) ⊤ μ ≤ ENNReal.ofReal G := by
    rw [hG]
    exact eLpNorm_mono_ae ((f i).gradMemLp j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ fresh_entry_le_opNorm
        (fun i j ↦ (f i).grad x j) i j)
  have hb : ∀ᵐ x ∂μ, ‖F x‖ ≤ B := by
    have h := ae_le_eLpNormEssSup (f := F) (μ := μ)
    rw [← eLpNorm_exponent_top hFmem.aestronglyMeasurable, ← hB] at h
    filter_upwards [h] with x hx
    simpa [B] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  have hlip := fresh_ae_ae_vector_lipschitz hU hne f ENNReal.toReal_nonneg hcoord
  have h := fresh_pair_split hvol hvol' F
    (R := (3 : ℝ) ^ L) (A := (m : ℝ) * (d * G)) (B := B) (by positivity) hlip hb
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  change D * (((m : ℝ) * (↑d * G)) ^ 2 * (2 / 3) * ((3 : ℝ) ^ L) ^ (3 / 2 : ℝ) +
      (2 * B) ^ 2 * 2 * ((3 : ℝ) ^ L) ^ (-(1 / 2 : ℝ))) ≤
        C * (3 : ℝ) ^ (3 * (L : ℝ) / 2) * G ^ 2 +
        C * (3 : ℝ) ^ (-(L : ℝ) / 2) * B ^ 2
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show (L : ℝ) * (3 / 2) = 3 * (L : ℝ) / 2 by ring,
    show (L : ℝ) * -(1 / 2) = -(L : ℝ) / 2 by ring]
  have hp : ((m : ℝ) * d) ^ 2 ≤ (d : ℝ) ^ 4 := by
    rw [show (d : ℝ) ^ 4 = ((d : ℝ) * d) ^ 2 by ring]
    have hmd' : (m : ℝ) ≤ d := by exact_mod_cast hmd
    gcongr
  have hC₁ : D * ((m : ℝ) * d) ^ 2 * (2 / 3) ≤ C := by
    have hh := mul_le_mul_of_nonneg_left hp hD
    dsimp [C]
    nlinarith [mul_nonneg hD (sq_nonneg ((m : ℝ) * d))]
  have hC₂ : D * 8 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg hD (pow_nonneg (Nat.cast_nonneg (α := ℝ) d) 4)]
  calc
    _ = (D * ((m : ℝ) * d) ^ 2 * (2 / 3)) * (3 : ℝ) ^ (3 * (L : ℝ) / 2) * G ^ 2 +
        (D * 8) * (3 : ℝ) ^ (-(L : ℝ) / 2) * B ^ 2 := by ring
    _ ≤ _ := by gcongr

end AZCondensed.LocalStability
