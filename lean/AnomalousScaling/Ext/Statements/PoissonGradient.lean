module

public import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLp
public import Homogenization.Sobolev.Fractional.ExactOverlapFinitePAveraging
import AnomalousScaling.Prelim.Shared.ScalarPoisson
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.FiniteLpBelowTwo
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.ScalarPoissonGradientBelowTwo
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.ScalarPoissonHessian
import Homogenization.Sobolev.Foundations.PoincareZeroTrace
import Homogenization.Sobolev.Fractional.ExactOverlapFinitePGlobalBound
import Homogenization.Sobolev.Fractional.ExactOverlapFinitePPoincareDepth

/-!
# The gradient of the solution of the Poisson equation on a cube

For `w ∈ H¹₀(□_m)` with `-Δw = f` and `1 < q < ∞`:
* if `|⨍ f z| ≤ a ‖∇z‖_{L^p}` for all `z ∈ H¹₀(□_m)`, `1/p + 1/q = 1`, then `‖∇w‖_{L^q} ≤ C a`;
* the mean oscillation of `∇w` in `L^q` on the overlapping cubes of scale `m - i` is at most
  `C 3^{m-i} ‖f‖_{L^q}`, and at most `C a`.

These are the estimates used in the proof of the fractional Nečas inequality (C.7) of ABK26. The
constants depend only on `d` and `q`, by the Calderón-Zygmund estimates of the library.
-/

public section

open MeasureTheory Homogenization
open Homogenization.CubeCalderonZygmund.INTERNAL
open Homogenization.CubeCalderonZygmund.ScalarPoissonGradientBelowTwo
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

private theorem normalizedVolume_eq (d : ℕ) (m : ℤ) :
    (centeredCubeDomain d m).normalizedVolume = normalizedCubeMeasure (originCube d m) :=
  cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure _

private theorem normalizedCubeMeasure_eq (Q : TriadicCube d) :
    normalizedCubeMeasure Q =
      ENNReal.ofReal (cubeVolume Q)⁻¹ • volume.restrict (openCubeSet Q) := by
  rw [normalizedCubeMeasure, cubeMeasure, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]

private theorem restrict_eq (Q : TriadicCube d) :
    volume.restrict (openCubeSet Q) =
      ENNReal.ofReal (cubeVolume Q) • normalizedCubeMeasure Q := by
  rw [normalizedCubeMeasure_eq, smul_smul, ← ENNReal.ofReal_mul (cubeVolume_pos Q).le,
    mul_inv_cancel₀ (cubeVolume_pos Q).ne', ENNReal.ofReal_one, one_smul]

theorem holderConjugate_toReal (p : FiniteLpExponent) :
    p.exponent.toReal.HolderConjugate p.conjugate.exponent.toReal := by
  have hr1 : 1 < p.exponent.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num) p.lt_top.ne).2 p.one_lt
  have : ENNReal.HolderConjugate p.exponent p.conjugate.exponent := p.holderConjugate
  exact ENNReal.HolderConjugate.toReal hr1

/-- The gradient of an `H¹₀` function in the Hilbert norm is in `L²`. -/
theorem memLp_two_ofVec_grad {Q : TriadicCube d} (u : H1Function (openCubeSet Q)) :
    MemLp (fun x ↦ HilbertVec.ofVec (u.grad x)) 2 (normalizedCubeMeasure Q) := by
  rw [memLp_piLp_iff]
  intro i
  simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using u.grad_memL2_normalizedCubeMeasure i

/-- Solutions of `-Δw = f` with zero boundary values, in the normalized measure. -/
theorem exists_h10_poisson [NeZero d] (Q : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (normalizedCubeMeasure Q)) :
    ∃ w : H10Function (openCubeSet Q), ∀ z : H10Function (openCubeSet Q),
      ∫ x, vecDot (w.toH1Function.grad x) (z.toH1Function.grad x) ∂normalizedCubeMeasure Q =
        ∫ x, f x * z.toH1Function x ∂normalizedCubeMeasure Q := by
  have hf' : MemScalarL2 (openCubeSet Q) f := by
    have h := hf.smul_measure (c := ENNReal.ofReal (cubeVolume Q)) ENNReal.ofReal_ne_top
    rwa [← restrict_eq] at h
  obtain ⟨w, hw⟩ := Block.Potential.exists_h10_scalar_poisson
    (isOpenBoundedConvexDomain_openCubeSet Q) hf'
  refine ⟨w, fun z ↦ ?_⟩
  rw [normalizedCubeMeasure_eq, integral_smul_measure, integral_smul_measure, hw z]

/-- The Poincaré inequality in `L^p` for zero-trace functions, `1 < p < ∞`. -/
theorem exists_eLpNorm_zeroTrace_le_grad (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (z : H10Function (openCubeSet (originCube d m))),
      eLpNorm (fun x ↦ z.toH1Function x) p.exponent (normalizedCubeMeasure (originCube d m)) ≤
        ENNReal.ofReal (C * cubeScaleFactor (originCube d m)) *
          eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
            (normalizedCubeMeasure (originCube d m)) := by
  obtain ⟨C, hC, h⟩ := W10pFunction.exists_poincare_constant_of_isOpenBoundedConvexDomain
    p.one_lt p.lt_top.ne (isOpenBoundedConvexDomain_openCubeSet (originCube d 0))
  refine ⟨C * d + 1, by positivity, fun m z ↦ ?_⟩
  have hL : 0 < cubeScaleFactor (originCube d m) := zpow_pos (by norm_num) _
  by_cases hz : MemLp (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
      (normalizedCubeMeasure (originCube d m))
  · have h1 := centeredCubeH10_value_eLpNorm_le_scale_mul_grad
      p C hC h m z (by rw [normalizedVolume_eq]; exact hz)
    rw [normalizedVolume_eq] at h1
    refine h1.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    change C * d * cubeScaleFactor (originCube d m) ≤ _
    gcongr
    linarith
  · have htop : eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
        (normalizedCubeMeasure (originCube d m)) = ∞ := not_lt_top_iff.1 hz
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top

/-- Duality: the gradient of the solution is bounded in `L^q` by the norm of `f` as a functional on
the zero-trace functions with gradient in `L^p`. -/
theorem exists_eLpNorm_grad_le_of_pairing (d : ℕ) [NeZero d] (q : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (f : Vec d → ℝ) (w : H10Function (openCubeSet (originCube d m)))
      (a : ℝ≥0∞),
      (∀ z : H10Function (openCubeSet (originCube d m)),
        ∫ x, vecDot (w.toH1Function.grad x) (z.toH1Function.grad x)
            ∂normalizedCubeMeasure (originCube d m) =
          ∫ x, f x * z.toH1Function x ∂normalizedCubeMeasure (originCube d m)) →
      (∀ z : H10Function (openCubeSet (originCube d m)),
        ENNReal.ofReal |∫ x, f x * z.toH1Function x ∂normalizedCubeMeasure (originCube d m)| ≤
          a * eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) q.conjugate.exponent
            (normalizedCubeMeasure (originCube d m))) →
      eLpNorm (fun x ↦ HilbertVec.ofVec (w.toH1Function.grad x)) q.exponent
        (normalizedCubeMeasure (originCube d m)) ≤ ENNReal.ofReal C * a := by
  obtain ⟨C₀, hC₀, h₀⟩ := CubeCalderonZygmund.centeredCubeH10ScalarDivergence_cz d q.conjugate
  have hC₀' : C₀ ≤ ENNReal.ofReal (C₀.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hC₀.ne]
    exact le_self_add
  refine ⟨C₀.toReal + 1, by positivity, fun m f w a hw ha ↦ ?_⟩
  set μ := normalizedCubeMeasure (originCube d m) with hμ
  have hprob : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ (originCube d m)⟩
  have hvol : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d m))) := by
    rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact isFiniteMeasure_restrict.2 (volume_cubeSet_lt_top (originCube d m)).ne
  set r := q.exponent.toReal with hr
  have hr1 : 1 < r := by
    rw [hr, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num) q.lt_top.ne).2 q.one_lt
  have hqr : ENNReal.ofReal r = q.exponent := ENNReal.ofReal_toReal q.lt_top.ne
  set F : Vec d → HilbertVec d := fun x ↦ HilbertVec.ofVec (w.toH1Function.grad x) with hF
  have hFm : AEStronglyMeasurable F μ := (memLp_two_ofVec_grad w.toH1Function).aestronglyMeasurable
  have hFm' : AEStronglyMeasurable F (volumeMeasureOn (openCubeSet (originCube d m))) := by
    rw [volumeMeasureOn, restrict_eq]
    exact hFm.smul_measure _
  rw [← hqr]
  refine eLpNorm_le_of_truncated_cross_bound hr1 hFm fun n ↦ ?_
  set J := ∫⁻ x, truncatedMoment r n F x ∂μ with hJ
  -- the truncated test field
  set h : Vec d → Vec d := vectorRadialTruncation r n w.toH1Function.grad with hh
  have hhp : ∀ t : ℝ≥0∞, MemLp (fun x ↦ HilbertVec.ofVec (h x)) t μ := fun t ↦ by
    simpa only [hh, vectorRadialTruncation, HilbertVec.ofVec_toVec] using
      memLp_hilbertRadialTruncation (p := t) hr1 n hFm
  have hnorm : eLpNorm (fun x ↦ HilbertVec.ofVec (h x)) q.conjugate.exponent μ ^
      q.conjugate.exponent.toReal = J := by
    simpa only [hh, vectorRadialTruncation, HilbertVec.ofVec_toVec] using
      eLpNorm_hilbertRadialTruncation_rpow_conjugate_eq_truncatedMoment q n F hFm
  have hconj : r.HolderConjugate q.conjugate.exponent.toReal := holderConjugate_toReal q
  have hnorm' : eLpNorm (fun x ↦ HilbertVec.ofVec (h x)) q.conjugate.exponent μ =
      J ^ (1 - r⁻¹) := by
    rw [← hnorm, ← ENNReal.rpow_mul, hconj.one_sub_inv, mul_inv_cancel₀ hconj.symm.ne_zero,
      ENNReal.rpow_one]
  have hJtop : J ≠ ∞ := by
    rw [← hnorm]
    exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hhp _).eLpNorm_ne_top
  refine ⟨hJtop, ?_⟩
  -- the solution of the dual problem
  have hhL2 : MemVectorL2 (openCubeSet (originCube d m)) h :=
    memVectorL2_vectorRadialTruncation _ hr1 n _ hFm'
  set z := CubeCalderonZygmund.openCubeSetScalarDivergenceSolution (originCube d m) one_pos h hhL2
  have hz : ∀ ψ : H10Function (openCubeSet (originCube d m)),
      1 * ∫ x, vecDot (z.toH1Function.grad x) (ψ.toH1Function.grad x) ∂μ =
        -∫ x, vecDot (h x) (ψ.toH1Function.grad x) ∂μ := by
    have := openCubeSetScalarDivergenceSolution_normalized_weak m one_pos h hhL2
    simpa only [normalizedVolume_eq] using this
  have hzcz : eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) q.conjugate.exponent μ ≤
      C₀ * eLpNorm (fun x ↦ HilbertVec.ofVec (h x)) q.conjugate.exponent μ := by
    have := h₀ m 1 ⟨⟨h, hhp _⟩, hhp 2⟩ z one_pos (by
      intro ψ
      simp only [normalizedVolume_eq]
      exact hz ψ)
    have hhm : AEStronglyMeasurable (fun x ↦ HilbertVec.ofVec (h x))
        (normalizedCubeMeasure (originCube d m)) := (hhp 2).aestronglyMeasurable
    simpa only [BoundedMeasurableDomain.normalizedEuclideanLpENorm,
      BoundedMeasurableDomain.normalizedLpENorm, normalizedVolume_eq, euclideanNorm_eq_norm_ofVec,
      eLpNorm_norm _ (memLp_two_ofVec_grad z.toH1Function).aestronglyMeasurable,
      eLpNorm_norm _ hhm, ENNReal.ofReal_one, inv_one, mul_one] using this
  have hpair : ∫ x, vecDot (w.toH1Function.grad x) (h x) ∂μ =
      -∫ x, f x * z.toH1Function x ∂μ := by
    have h1 := hz w
    have h2 := hw z
    simp only [vecDot_comm (z.toH1Function.grad _), vecDot_comm (h _), one_mul] at h1
    rw [← h2, h1, neg_neg]
  have hJint : J = ENNReal.ofReal (∫ x, vecDot (w.toH1Function.grad x) (h x) ∂μ) := by
    rw [hJ, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun x ↦ ?_
      exact (ofReal_vecDot_vectorRadialTruncation_eq_truncatedMoment hr1 n _
        x).symm
    · exact memLp_one_iff_integrable.1 ((eLpNorm_vecDot_le_mul (p := 2) (r := 2)
        (memLp_two_ofVec_grad w.toH1Function) (hhp 2)).trans_lt (ENNReal.mul_lt_top
          (memLp_two_ofVec_grad w.toH1Function).eLpNorm_lt_top (hhp 2).eLpNorm_lt_top))
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      simp only [Pi.zero_apply]
      rw [vecDot_comm, hh, vecDot_vectorRadialTruncation_self hr1]
      split_ifs
      · exact Real.rpow_nonneg (euclideanNorm_nonneg _) _
      · exact le_rfl
  calc J ≤ ENNReal.ofReal |∫ x, f x * z.toH1Function x ∂μ| := by
        rw [hJint, hpair]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq (abs_neg _))
    _ ≤ a * (C₀ * J ^ (1 - r⁻¹)) := by
        rw [← hnorm']
        exact (ha z).trans (mul_le_mul_right hzcz _)
    _ ≤ ENNReal.ofReal (C₀.toReal + 1) * a * J ^ (1 - r⁻¹) := by
        rw [← mul_assoc, mul_comm a]
        gcongr

/-- The two bounds for the oscillations of the gradient of the solution on the overlapping cubes of
depth `i`: with the Hessian, and with the gradient itself. -/
theorem exists_overlapDepth_grad_le (d : ℕ) [NeZero d] (q : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (f : Vec d → ℝ) (w : H10Function (openCubeSet (originCube d m))),
      MemLp f 2 (normalizedCubeMeasure (originCube d m)) →
      MemLp f q.exponent (normalizedCubeMeasure (originCube d m)) →
      (∀ z : H10Function (openCubeSet (originCube d m)),
        ∫ x, vecDot (w.toH1Function.grad x) (z.toH1Function.grad x)
            ∂normalizedCubeMeasure (originCube d m) =
          ∫ x, f x * z.toH1Function x ∂normalizedCubeMeasure (originCube d m)) →
      MemLp (fun x ↦ HilbertVec.ofVec (w.toH1Function.grad x)) q.exponent
          (normalizedCubeMeasure (originCube d m)) ∧
        ∀ i : ℕ,
          cubeEuclideanPositiveBesovOverlapDepthENorm (originCube d m) q w.toH1Function.grad i ≤
              ENNReal.ofReal (C * (cubeScaleFactor (originCube d m) / 3 ^ i)) *
                eLpNorm f q.exponent (normalizedCubeMeasure (originCube d m)) ∧
            cubeEuclideanPositiveBesovOverlapDepthENorm (originCube d m) q w.toH1Function.grad i ≤
              ENNReal.ofReal C * eLpNorm (fun x ↦ HilbertVec.ofVec (w.toH1Function.grad x))
                q.exponent (normalizedCubeMeasure (originCube d m)) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    CubeCalderonZygmund.exists_scalarPoisson_hessianHilbertMat_normalizedCubeMeasure_le d q
  obtain ⟨C₂, hC₂, h₂⟩ := exists_cubeEuclideanPositiveBesovOverlapDepthENorm_rpow_le (d := d) q
  obtain ⟨C₃, hC₃, h₃⟩ := exists_eLpNorm_grad_le_of_pairing d q
  obtain ⟨C₄, hC₄, h₄⟩ := exists_eLpNorm_zeroTrace_le_grad d q.conjugate
  have hr : 0 < q.exponent.toReal := ENNReal.toReal_pos (zero_lt_one.trans q.one_lt).ne' q.lt_top.ne
  set K := C₂ ^ q.exponent.toReal⁻¹ * C₁ with hK
  have hKtop : K ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₂) hC₁.ne
  refine ⟨K.toReal + 2 * 3 ^ d, by positivity, fun m f w hf2 hfq hw ↦ ?_⟩
  set μ := normalizedCubeMeasure (originCube d m) with hμ
  have hL : 0 < cubeScaleFactor (originCube d m) := zpow_pos (by norm_num) _
  have hgrad : MemLp (fun x ↦ HilbertVec.ofVec (w.toH1Function.grad x)) q.exponent μ := by
    have h := h₃ m f w
      (eLpNorm f q.exponent μ * ENNReal.ofReal (C₄ * cubeScaleFactor (originCube d m))) hw
      fun z ↦ ?_
    · exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hfq.eLpNorm_lt_top ENNReal.ofReal_lt_top))
    · rw [mul_assoc]
      refine le_trans ?_ (mul_le_mul_right (h₄ m z) _)
      have : ENNReal.HolderConjugate q.exponent q.conjugate.exponent := q.holderConjugate
      have hzm : AEStronglyMeasurable (fun x ↦ z.toH1Function x) μ := by
        rw [hμ, normalizedCubeMeasure_eq]
        exact z.toH1Function.memL2.aestronglyMeasurable.smul_measure _
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      refine (eLpNorm_one_eq_lintegral_enorm (hfq.aestronglyMeasurable.mul hzm)).ge.trans ?_
      exact eLpNorm_smul_le_mul_eLpNorm (p := q.exponent)
        (q := q.conjugate.exponent) (r := 1)
        hfq.aestronglyMeasurable hzm
  have hwp : CubeDirichletWeakPoissonProblem (originCube d m) w f := by
    intro z
    have h := hw z
    rw [hμ, normalizedCubeMeasure_eq, integral_smul_measure, integral_smul_measure] at h
    refine smul_right_injective ℝ ?_ h
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (cubeVolume_pos (originCube d m)).le)]
    exact inv_ne_zero (cubeVolume_pos (originCube d m)).ne'
  obtain ⟨H, hHm, hH⟩ := h₁ m f hf2 hfq w hwp
  have hcoord : ∀ {g : Vec d → ℝ}, MemLp g q.exponent μ →
      MemLpOn (openCubeSet (originCube d m)) q.exponent g := by
    intro g hg
    rw [MemLpOn, restrict_eq]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  let V : CubeVectorW1pFunction (originCube d m) q :=
    ⟨fun i ↦ ⟨fun x ↦ w.toH1Function.grad x i, fun x j ↦ H.hess i j x,
      hcoord (by
        simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using hgrad.eval_piLp i),
      fun j ↦ hcoord (by
        have h := (hHm.eval_piLp i).eval_piLp j
        simpa only [HilbertMat.ofMat, PiLp.toLp_apply] using h),
      fun j ↦ H.weak_second i j⟩⟩
  refine ⟨hgrad, fun i ↦ ⟨?_, ?_⟩⟩
  · have h := ENNReal.rpow_le_rpow (h₂ (originCube d m) i V) (inv_nonneg.2 hr.le)
    rw [ENNReal.rpow_rpow_inv hr.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ENNReal.rpow_rpow_inv hr.ne',
      ENNReal.rpow_rpow_inv hr.ne'] at h
    refine h.trans ((mul_le_mul_right hH _).trans ?_)
    calc _ = K * ENNReal.ofReal (cubeScaleFactor (originCube d m) / 3 ^ i) *
          eLpNorm f q.exponent μ := by
          rw [hK]
          ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hKtop]
          exact le_self_add
  · refine (cubeEuclideanPositiveBesovOverlapDepthENorm_le_global (originCube d m) q _ i
      hgrad).trans ?_
    refine mul_le_mul' ?_ le_rfl
    rw [exactOverlapDepthGlobalBoundConstant, ENNReal.ofReal_add ENNReal.toReal_nonneg
      (by positivity), ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_pow (by norm_num)]
    norm_num

end AnomalousScaling
