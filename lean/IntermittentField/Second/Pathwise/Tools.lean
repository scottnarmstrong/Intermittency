module

public import IntermittentField.Second.Compare.Post
import IntermittentField.Second.Compare.Norm
public import IntermittentField.Second.Dirichlet.Proj
public import IntermittentField.Second.Frac.Mul
import AnomalousScaling.TwoLevel.A1.FractionalSum
import IntermittentField.Second.Dirichlet.Linear

/-!
# Tools for the pathwise bound

Integrability of the flux `vecDot (A F) G` for `A` with bounded entries and `F, G ∈ L²(D)`, the
triangle inequality for the intrinsic `H^{1/4}(D)` norm of a vector field (up to the factor `2`), and the
`H^{1/4}(D)` norm of `𝓡 G` (through `socomp_post`).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support

variable {d : ℕ}

/-- The flux `A F · G` is integrable on `D` for `A` with entries in `L^∞(D)` and `F, G ∈ L²(D)`. -/
theorem sopath_integrable_flux {A : Vec d → Mat d}
    (hA : ∀ i j, MemLp (fun x ↦ A x i j) ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    {F G : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    Integrable (fun x ↦ vecDot (matVecMul (A x) (F x)) (G x))
      (volume.restrict (cube (0 : Vec d) 0)) := by
  simp only [vecDot, matVecMul, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have h1 : MemLp (fun x ↦ A x i j * F x j) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hA i j).fun_mul (memLp_pi_iff.1 hF j)
  have h := h1.integrable_mul (memLp_pi_iff.1 hG i)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp [mul_assoc])

/-- `vecNormSq F` is integrable on `D` for `F ∈ L²(D)`. -/
theorem sopath_integrable_normSq {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0))) :
    Integrable (fun x ↦ vecNormSq (F x)) (volume.restrict (cube (0 : Vec d) 0)) :=
  sodir_integrable_vecDot hF hF

/-- The intrinsic `W^{s,2}(D)` norm at the unit cube is the `L²(D)` norm plus the seminorm. -/
theorem sopath_fullNorm_eq (s : ℝ) (ψ : Vec d → Vec d) :
    fracFullNorm s 0 (cube (0 : Vec d) 0) ψ =
      Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (ψ x)) +
        (fracSeminorm s (cube (0 : Vec d) 0) ψ).toReal := by
  unfold fracFullNorm
  simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  rw [socomp_volumeAverage_cube]

/-- Triangle inequality for the intrinsic norm, with the factor `2`. -/
theorem sopath_fullNorm_add_le {s : ℝ} {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hF' : fracSeminorm s (cube (0 : Vec d) 0) F ≠ ⊤)
    (hG' : fracSeminorm s (cube (0 : Vec d) 0) G ≠ ⊤) :
    fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ F x + G x) ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) (fun x ↦ F x + G x) ≤
        2 * (fracFullNorm s 0 (cube (0 : Vec d) 0) F + fracFullNorm s 0 (cube (0 : Vec d) 0) G) := by
  have hsem : fracSeminorm s (cube (0 : Vec d) 0) (fun x ↦ F x + G x) ≤
      fracSeminorm s (cube (0 : Vec d) 0) F + fracSeminorm s (cube (0 : Vec d) 0) G := by
    have h : fracSeminorm s (cube (0 : Vec d) 0) (F + G) ≤
        fracSeminorm s (cube (0 : Vec d) 0) F + fracSeminorm s (cube (0 : Vec d) 0) G := by
      simpa [Fin.sum_univ_two] using TwoLevel.fresh_fracSeminorm_finsetSum_le s
        (cube (0 : Vec d) 0) (Finset.univ : Finset (Fin 2)) ![F, G] (fun i _ ↦ by
          fin_cases i
          · exact hF.aestronglyMeasurable.aemeasurable
          · exact hG.aestronglyMeasurable.aemeasurable)
    exact h
  have hne := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hF', hG'⟩) hsem
  refine ⟨hne, ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF', hG'⟩) hsem
  rw [ENNReal.toReal_add hF' hG'] at h1
  have hA := sopath_integrable_normSq hF
  have hB := sopath_integrable_normSq hG
  have hAB := sopath_integrable_normSq (hF.add hG)
  have hpt : ∀ x, vecNormSq (F x + G x) ≤ 2 * vecNormSq (F x) + 2 * vecNormSq (G x) := fun x ↦ by
    simp only [vecNormSq, vecDot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (F x i - G x i)]
  have hint : ∫ x in cube (0 : Vec d) 0, vecNormSq (F x + G x) ≤
      2 * (∫ x in cube (0 : Vec d) 0, vecNormSq (F x)) +
        2 * ∫ x in cube (0 : Vec d) 0, vecNormSq (G x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul 2) (hB.const_mul 2)]
    exact integral_mono hAB ((hA.const_mul 2).add (hB.const_mul 2)) hpt
  have hA0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) :=
    integral_nonneg fun x ↦ vecNormSq_nonneg (F x)
  have hB0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (G x) :=
    integral_nonneg fun x ↦ vecNormSq_nonneg (G x)
  have hsq : Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (F x + G x)) ≤
      2 * (Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (F x)) +
        Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (G x))) := by
    refine (Real.sqrt_le_sqrt hint).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0, mul_nonneg (Real.sqrt_nonneg
      (∫ x in cube (0 : Vec d) 0, vecNormSq (F x))) (Real.sqrt_nonneg
      (∫ x in cube (0 : Vec d) 0, vecNormSq (G x)))]
  rw [sopath_fullNorm_eq, sopath_fullNorm_eq, sopath_fullNorm_eq]
  linarith [ENNReal.toReal_nonneg (a := fracSeminorm s (cube (0 : Vec d) 0) F),
    ENNReal.toReal_nonneg (a := fracSeminorm s (cube (0 : Vec d) 0) G)]

/-- Cauchy–Schwarz for vector fields in `L²(D)`. -/
theorem sopath_abs_integral_vecDot_le {F G : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (cube (0 : Vec d) 0)))
    (hG : MemLp G 2 (volume.restrict (cube (0 : Vec d) 0))) :
    |∫ x in cube (0 : Vec d) 0, vecDot (F x) (G x)| ≤
      Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (F x)) *
        Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (G x)) := by
  set A := ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) with hA
  set B := ∫ x in cube (0 : Vec d) 0, vecNormSq (G x) with hB
  set I := ∫ x in cube (0 : Vec d) 0, vecDot (F x) (G x) with hI
  have hA0 : 0 ≤ A := integral_nonneg fun x ↦ vecNormSq_nonneg (F x)
  have hq : ∀ t : ℝ, 0 ≤ A * (t * t) + 2 * I * t + B := fun t ↦ by
    have h0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (t • F x + G x) :=
      integral_nonneg fun x ↦ vecNormSq_nonneg _
    have hpt : ∀ x, vecNormSq (t • F x + G x) =
        t * t * vecNormSq (F x) + (2 * t) * vecDot (F x) (G x) + vecNormSq (G x) := fun x ↦ by
      simp only [vecNormSq, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [hpt] at h0
    have i1 : Integrable (fun x ↦ t * t * vecNormSq (F x)) (volume.restrict (cube (0 : Vec d) 0)) :=
      (sopath_integrable_normSq hF).const_mul _
    have i2 : Integrable (fun x ↦ (2 * t) * vecDot (F x) (G x))
        (volume.restrict (cube (0 : Vec d) 0)) := (sodir_integrable_vecDot hF hG).const_mul _
    have i12 : Integrable (fun x ↦ t * t * vecNormSq (F x) + (2 * t) * vecDot (F x) (G x))
        (volume.restrict (cube (0 : Vec d) 0)) := i1.add i2
    rw [integral_add i12 (sopath_integrable_normSq hG), integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  rw [← Real.sqrt_mul hA0]
  exact Real.abs_le_sqrt (by nlinarith)

/-- The `L²(D)` part of the intrinsic norm is bounded by the norm. -/
theorem sopath_sqrt_le_fullNorm (s : ℝ) (ψ : Vec d → Vec d) :
    Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (ψ x)) ≤
      fracFullNorm s 0 (cube (0 : Vec d) 0) ψ := by
  rw [sopath_fullNorm_eq]
  linarith [ENNReal.toReal_nonneg (a := fracSeminorm s (cube (0 : Vec d) 0) ψ)]

/-- **`𝓡 G` in `H^{1/4}(D)`.** For `G ∈ L²(D)` and a unit vector `e`, `(𝓡G) e` has finite Gagliardo
seminorm and `‖(𝓡G) e‖_{H^{1/4}(D)} ≤ K ‖G‖_{L²(D)}`, `K = K(d)`. -/
theorem sopath_R_frac (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ G : Vec d → Vec d,
      MemLp G 2 (volume.restrict (cube (0 : Vec d) 0)) → ∀ e : Vec d, e ⬝ᵥ e = 1 →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦ sodirR G x • e) ≠ ⊤ ∧
      fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ sodirR G x • e) ≤
        K * Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (G x)) := by
  obtain ⟨K0, hK0, HP⟩ := socomp_post d
  obtain ⟨C, hC0, HC⟩ := sodir_h1_bound d
  refine ⟨K0 * Real.sqrt C + 1, by positivity, fun G hG e he ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := sodir_h10 G
  have hH := HC G hG
  set N := Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (G x)) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hG0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (G x) :=
    integral_nonneg fun x ↦ vecNormSq_nonneg (G x)
  have hs1 : 0 ≤ ∫ x in cube (0 : Vec d) 0, (sodirR G x) ^ 2 :=
    integral_nonneg fun x ↦ sq_nonneg _
  have hs2 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad G x) :=
    integral_nonneg fun x ↦ vecNormSq_nonneg _
  have hB : Real.sqrt ((∫ x in cube (0 : Vec d) 0, (sodirR G x) ^ 2) +
      ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad G x)) ≤ Real.sqrt C * N := by
    rw [hN, ← Real.sqrt_mul hC0]
    exact Real.sqrt_le_sqrt hH
  have hzz : ∫ x in cube (0 : Vec d) 0, (z.toH1Function.toFun x) ^ 2 =
      ∫ x in cube (0 : Vec d) 0, (sodirR G x) ^ 2 :=
    integral_congr_ae (by filter_upwards [hz1] with x hx; rw [hx])
  have hgg : ∫ x in cube (0 : Vec d) 0, vecNormSq (z.toH1Function.grad x) =
      ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad G x) :=
    integral_congr_ae (by filter_upwards [hz2] with x hx; rw [hx])
  obtain ⟨H1, H2⟩ := HP z (Real.sqrt C * N) (by positivity) (by
    rw [socomp_norm_toScalarL2, normalizedL2On, socomp_volumeAverage_cube, hzz]
    exact (Real.sqrt_le_sqrt (by linarith)).trans hB) (fun ψ hψ hψ' ↦ by
      rw [socomp_volumeAverage_cube]
      refine (sopath_abs_integral_vecDot_le (memLp_pi_iff.2 z.toH1Function.gradMemL2) hψ).trans ?_
      rw [hgg]
      refine mul_le_mul ((Real.sqrt_le_sqrt (by linarith)).trans hB) ?_ (Real.sqrt_nonneg _)
        (by positivity)
      exact sopath_sqrt_le_fullNorm _ ψ)
  have hae : (fun x ↦ sodirR G x • e) =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun x ↦ z.toH1Function.toFun x • e := by
    filter_upwards [hz1] with x hx; rw [hx]
  obtain ⟨H3, H4⟩ := H1 e he
  rw [sofrac_seminorm_congr hae, sofrac_fullNorm_congr hae]
  refine ⟨H3, H4.trans ?_⟩
  nlinarith [mul_nonneg hK0.le (mul_nonneg (Real.sqrt_nonneg C) hN0)]

end IntermittentField
