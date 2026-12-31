module

public import AnomalousScaling.Ext.Statements.BesovProduct
public import Homogenization.Sobolev.FiniteLpExponent
public import Homogenization.Sobolev.H1.Definitions
import AnomalousScaling.Ext.Statements.GradientProduct
import AnomalousScaling.Ext.Statements.PoissonGradient
import AnomalousScaling.Ext.Statements.ScaleSynthesis
import AnomalousScaling.Ext.Statements.TruncatedPower
import Homogenization.Besov.Positive.ExactOverlapEuclideanLpCoordinateBridge
import Homogenization.Sobolev.Fractional.ExactOverlapFinitePPoincareDepth
import Homogenization.Sobolev.Fractional.ShellGeometry

/-!
# The dual function of the oscillations at one scale

Let `1 < p < ∞`, `1/p + 1/q = 1`, and let `A` be the mean over the overlapping cubes `S` of the
scale `ℓ = 3^{m-j}` in `□_m` of `⨍_S min(|u - (u)_S|, M)^p`. There is a bounded function `f` with
`A ≤ ⨍ f u`, `‖f‖_{L^q} ≤ C A^{1/q}` and `|⨍ f z| ≤ C ℓ A^{1/q} ‖∇z‖_{L^p}` for `z ∈ H¹₀(□_m)`.
-/

public section

open MeasureTheory Homogenization
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The mean over the overlapping cubes `S` of depth `j` of `⨍_S min(|u - (u)_S|, M)^p`. -/
@[expose] noncomputable def truncatedOscillationMean (Q : TriadicCube d) (j : ℕ) (p M : ℝ)
    (u : Vec d → ℝ) : ℝ≥0∞ :=
  ((ScalarOverlap.centersAtDepth Q j).card : ℝ≥0∞)⁻¹ * ∑ S ∈ ScalarOverlap.centersAtDepth Q j,
    ∫⁻ x, ENNReal.ofReal (min |u x - ∫ y, u y ∂ScalarOverlap.normalizedCubeMeasure S| M) ^ p
      ∂ScalarOverlap.normalizedCubeMeasure S

theorem truncatedOscillationMean_ne_top (Q : TriadicCube d) (j : ℕ) {p : ℝ} (hp : 0 ≤ p) (M : ℝ)
    (u : Vec d → ℝ) : truncatedOscillationMean Q j p M u ≠ ∞ := by
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2
    (Finset.card_pos.2 (ScalarOverlap.centersAtDepth_nonempty Q j)).ne'))
    (ENNReal.sum_ne_top.2 fun S _ ↦ ?_)
  have := normalizedCubeMeasure_isProbability S
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal M ^ p)
    (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top) ?_
  refine (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hp).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The Poincaré inequality for the oscillations of a zero-trace function at one scale. -/
private theorem exists_finsetMeanNorm_oscillation_le (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (j : ℕ) (z : H10Function (openCubeSet (originCube d m))),
      finsetMeanNorm (ScalarOverlap.centersAtDepth (originCube d m) j) p.exponent
          (fun S ↦ overlapOscillation S p.exponent fun x ↦ z.toH1Function x) ≤
        ENNReal.ofReal (C * (cubeScaleFactor (originCube d m) / 3 ^ j)) *
          eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
            (normalizedCubeMeasure (originCube d m)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_cubeEuclideanPositiveBesovOverlapDepthENorm_rpow_le (d := d) p
  obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_zeroTrace_le_grad d p
  have hr : 0 < p.exponent.toReal := ENNReal.toReal_pos (zero_lt_one.trans p.one_lt).ne' p.lt_top.ne
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ C₁ ^ p.exponent.toReal⁻¹ = ENNReal.ofReal K :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hr.le) hC₁)).symm⟩
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨K * d + 1, by positivity, fun m j z ↦ ?_⟩
  have hL := Gagliardo.cubeScaleFactor_pos' (originCube d m)
  by_cases hz : MemLp (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
      (normalizedCubeMeasure (originCube d m))
  swap
  · have htop : eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
        (normalizedCubeMeasure (originCube d m)) = ∞ := not_lt_top_iff.1 hz
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  have hrestr : ∀ {g : Vec d → ℝ}, MemLp g p.exponent (normalizedCubeMeasure (originCube d m)) →
      MemLpOn (openCubeSet (originCube d m)) p.exponent g := by
    intro g hg
    have h := hg.smul_measure (c := ENNReal.ofReal (cubeVolume (originCube d m)))
      ENNReal.ofReal_ne_top
    rwa [normalizedCubeMeasure, cubeMeasure, smul_smul, ← ENNReal.ofReal_mul (cubeVolume_pos _).le,
      mul_inv_cancel₀ (cubeVolume_pos _).ne', ENNReal.ofReal_one, one_smul,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet] at h
  have hzp : MemLp (fun x ↦ z.toH1Function x) p.exponent
      (normalizedCubeMeasure (originCube d m)) :=
    (h₂ m z).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz.eLpNorm_lt_top)
  let V : CubeVectorW1pFunction (originCube d m) p :=
    ⟨fun _ ↦ ⟨fun x ↦ z.toH1Function x, z.toH1Function.grad, hrestr hzp, fun i ↦ hrestr (by
      simpa only [HilbertVec.ofVec, PiLp.toLp_apply] using hz.eval_piLp i),
      z.toH1Function.hasWeakGradient⟩⟩
  -- the oscillation of `z` is at most the one of the field `(z, …, z)`
  have h3 : finsetMeanNorm (ScalarOverlap.centersAtDepth (originCube d m) j) p.exponent
      (fun S ↦ overlapOscillation S p.exponent fun x ↦ z.toH1Function x) ≤
        cubeEuclideanPositiveBesovOverlapDepthENorm (originCube d m) p V.toField j := by
    rw [depthENorm_eq]
    refine finsetMeanNorm_mono _ fun S hS ↦ ?_
    have hzS : MemLp (fun x ↦ z.toH1Function x) p.exponent
        (ScalarOverlap.normalizedCubeMeasure S) := by
      refine MemLp.smul_measure ?_ ENNReal.ofReal_ne_top
      have h4 := hrestr hzp
      rw [MemLpOn, ← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet] at h4
      exact h4.mono_measure (Measure.restrict_mono
        (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS) le_rfl)
    refine eLpNorm_mono (hzS.aestronglyMeasurable.sub aestronglyMeasurable_const) fun x ↦ ?_
    have h5 := PiLp.norm_apply_le (HilbertVec.ofVec
      (V.toField x - ScalarOverlap.cubeAverageVec S V.toField)) (⟨0, hd⟩ : Fin d)
    simp only [HilbertVec.ofVec, Pi.sub_apply,
      ScalarOverlap.cubeAverageVec_apply_eq_cubeAverage,
      ScalarOverlap.cubeAverage_eq_integral_normalizedCubeMeasure] at h5
    exact h5
  -- the Jacobian
  have h4 : eLpNorm (fun x ↦ HilbertMat.ofMat (V.jacobian x)) p.exponent
      (normalizedCubeMeasure (originCube d m)) ≤ ENNReal.ofReal d *
        eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
          (normalizedCubeMeasure (originCube d m)) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul V.jacobianHilbertMemLp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_) _
    have h6 : ‖HilbertMat.ofMat (V.jacobian x)‖ =
        √(∑ _i : Fin d, ‖HilbertVec.ofVec (z.toH1Function.grad x)‖ ^ 2) := PiLp.norm_eq_of_L2 _
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
    rw [h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow]
    gcongr
    nlinarith
  have h5 := ENNReal.rpow_le_rpow (h₁ (originCube d m) j V) (inv_nonneg.2 hr.le)
  rw [ENNReal.rpow_rpow_inv hr.ne', ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le), ENNReal.rpow_rpow_inv hr.ne',
    ENNReal.rpow_rpow_inv hr.ne'] at h5
  refine h3.trans (h5.trans ((mul_le_mul_right h4 _).trans ?_))
  rw [hK, ← mul_assoc, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have : 0 < cubeScaleFactor (originCube d m) / 3 ^ j := by positivity
  linarith

/-- The pairing of `g - (g)` with `z` for a probability measure. -/
private theorem integral_fluctuation_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g z : α → ℝ} (hg : Integrable g ν) (hz : Integrable z ν)
    (hgz : Integrable (fun x ↦ g x * z x) ν) :
    ∫ x, (g x - ∫ y, g y ∂ν) * z x ∂ν = ∫ x, g x * (z x - ∫ y, z y ∂ν) ∂ν := by
  simp only [sub_mul, mul_sub]
  rw [integral_sub hgz (hz.const_mul _), integral_sub hgz (hg.mul_const _), integral_const_mul,
    integral_mul_const]

/-- The dual function on a general cube, with the oscillations of the test function on the right. -/
private theorem exists_scaleDatum_aux [NeZero d] (p : FiniteLpExponent) (Q : TriadicCube d) (j : ℕ)
    {u : Vec d → ℝ} (hu : Integrable u (normalizedCubeMeasure Q)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ f : Vec d → ℝ, (∀ t, MemLp f t (normalizedCubeMeasure Q)) ∧
      truncatedOscillationMean Q j p.exponent.toReal M u ≤
        ENNReal.ofReal (∫ x, f x * u x ∂normalizedCubeMeasure Q) ∧
      0 ≤ ∫ x, f x * u x ∂normalizedCubeMeasure Q ∧
      eLpNorm f p.conjugate.exponent (normalizedCubeMeasure Q) ≤ 2 * 3 ^ d *
        truncatedOscillationMean Q j p.exponent.toReal M u ^ p.conjugate.exponent.toReal⁻¹ ∧
      ∀ z : Vec d → ℝ, Integrable z (normalizedCubeMeasure Q) →
        ENNReal.ofReal |∫ x, f x * z x ∂normalizedCubeMeasure Q| ≤
          truncatedOscillationMean Q j p.exponent.toReal M u ^ p.conjugate.exponent.toReal⁻¹ *
            finsetMeanNorm (ScalarOverlap.centersAtDepth Q j) p.exponent
              fun S ↦ overlapOscillation S p.exponent z := by
  have hr1 : 1 < p.exponent.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by norm_num) p.lt_top.ne).2 p.one_lt
  have hconj := holderConjugate_toReal p
  have hpr : ENNReal.ofReal p.exponent.toReal = p.exponent := ENNReal.ofReal_toReal p.lt_top.ne
  have hpr' : ENNReal.ofReal p.conjugate.exponent.toReal = p.conjugate.exponent :=
    ENNReal.ofReal_toReal p.conjugate.lt_top.ne
  set r := p.exponent.toReal
  set r' := p.conjugate.exponent.toReal
  set μ := normalizedCubeMeasure Q with hμ
  have hprob : IsProbabilityMeasure μ := ⟨normalizedCubeMeasure_apply_univ Q⟩
  set D := ScalarOverlap.centersAtDepth Q j with hD
  set ν : TriadicCube d → Measure (Vec d) := ScalarOverlap.normalizedCubeMeasure with hν
  have hνp : ∀ S, IsProbabilityMeasure (ν S) := normalizedCubeMeasure_isProbability
  set A := truncatedOscillationMean Q j r M u with hA
  have hc : (0 : ℝ) < D.card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (ScalarOverlap.centersAtDepth_nonempty Q j))
  have hVQ := cubeVolume_pos Q
  have hVS := fun S : TriadicCube d ↦ ScalarOverlap.cubeVolume_pos S
  -- transfer of integrability
  have hQ : ∀ {h : Vec d → ℝ}, Integrable h μ → IntegrableOn h (cubeSet Q) := by
    intro h hh
    have h2 := hh.smul_measure (c := ENNReal.ofReal (cubeVolume Q)) ENNReal.ofReal_ne_top
    rwa [hμ, normalizedCubeMeasure, cubeMeasure, smul_smul, ← ENNReal.ofReal_mul hVQ.le,
      mul_inv_cancel₀ hVQ.ne', ENNReal.ofReal_one, one_smul] at h2
  have hS : ∀ {h : Vec d → ℝ}, Integrable h μ → ∀ S ∈ D, Integrable h (ν S) := by
    intro h hh S hS
    exact Integrable.smul_measure (IntegrableOn.mono_set (hQ hh)
      (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS)) ENNReal.ofReal_ne_top
  have hac : ∀ S ∈ D, ∀ {h : Vec d → ℝ}, AEStronglyMeasurable h (volume.restrict (cubeSet Q)) →
      AEStronglyMeasurable h (ν S) := fun S hS h hh ↦
    (hh.mono_measure (Measure.restrict_mono
      (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hS) le_rfl)).smul_measure _
  set g : TriadicCube d → Vec d → ℝ := fun S x ↦ truncatedPower r M (u x - ∫ y, u y ∂ν S) with hg
  have hgm : ∀ S, AEStronglyMeasurable (g S) (volume.restrict (cubeSet Q)) := fun S ↦
    ((measurable_truncatedPower r M).comp_aemeasurable
      ((hQ hu).1.aemeasurable.sub_const _)).aestronglyMeasurable
  have hgM : ∀ S x, |g S x| ≤ M ^ (r - 1) := fun S x ↦ abs_truncatedPower_le hr1 hM _
  set B := M ^ (r - 1) with hB
  have hB0 : 0 ≤ B := Real.rpow_nonneg hM _
  have hgi : ∀ S ∈ D, Integrable (g S) (ν S) := fun S hS ↦
    Integrable.of_bound (hac S hS (hgm S)) B (Filter.Eventually.of_forall (hgM S))
  have hgavg : ∀ S, |∫ y, g S y ∂ν S| ≤ B := fun S ↦
    (norm_integral_le_of_norm_le_const (f := g S) (μ := ν S) (C := B)
      (Filter.Eventually.of_forall (hgM S))).trans_eq
      (by rw [probReal_univ, mul_one])
  set F : TriadicCube d → Vec d → ℝ := fun S x ↦ g S x - ∫ y, g S y ∂ν S with hF
  have hFM : ∀ S x, |F S x| ≤ 2 * B := fun S x ↦
    (abs_sub _ _).trans (by linarith [hgM S x, hgavg S])
  have hFm : ∀ S, AEStronglyMeasurable (F S) (volume.restrict (cubeSet Q)) := fun S ↦
    (hgm S).sub aestronglyMeasurable_const
  set ρ : TriadicCube d → ℝ := fun S ↦ cubeVolume Q / ScalarOverlap.cubeVolume S with hρ
  have hρ0 : ∀ S, 0 < ρ S := fun S ↦ div_pos hVQ (hVS S)
  set f : Vec d → ℝ := fun x ↦ (D.card : ℝ)⁻¹ * ∑ S ∈ D,
    ρ S * (ScalarOverlap.cubeSet S).indicator (F S) x with hf
  set M' := (D.card : ℝ)⁻¹ * ∑ S ∈ D, ρ S * (2 * B) with hM'
  have hM'0 : 0 ≤ M' := mul_nonneg (inv_nonneg.2 hc.le)
    (Finset.sum_nonneg fun S _ ↦ mul_nonneg (hρ0 S).le (by positivity))
  have hfM : ∀ x, |f x| ≤ M' := by
    intro x
    rw [hf, abs_mul, abs_of_pos (inv_pos.2 hc)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun S _ ↦ ?_)) (inv_nonneg.2 hc.le)
    rw [abs_mul, abs_of_pos (hρ0 S)]
    refine mul_le_mul_of_nonneg_left ?_ (hρ0 S).le
    by_cases hx : x ∈ ScalarOverlap.cubeSet S
    · rw [Set.indicator_of_mem hx]
      exact hFM S x
    · rw [Set.indicator_of_notMem hx, abs_zero]
      positivity
  have hFim : ∀ S, AEStronglyMeasurable ((ScalarOverlap.cubeSet S).indicator (F S)) μ := fun S ↦
    ((hFm S).indicator (ScalarOverlap.measurableSet_cubeSet S)).smul_measure _
  have hfm : AEStronglyMeasurable f μ :=
    (Finset.aestronglyMeasurable_fun_sum D fun S _ ↦ (hFim S).const_mul (ρ S)).const_mul _
  have hfb : ∀ t, MemLp f t μ := fun t ↦
    MemLp.of_bound hfm M' (Filter.Eventually.of_forall hfM)
  -- the pairing with an integrable function
  have hpair : ∀ z : Vec d → ℝ, Integrable z μ → ∫ x, f x * z x ∂μ =
      (D.card : ℝ)⁻¹ * ∑ S ∈ D, ∫ x, g S x * (z x - ∫ y, z y ∂ν S) ∂ν S := by
    intro z hz
    have h1 : ∀ S ∈ D, Integrable (fun x ↦ (ScalarOverlap.cubeSet S).indicator (F S) x * z x) μ :=
      fun S _ ↦ hz.bdd_mul (c := 2 * B) (hFim S) (Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ ScalarOverlap.cubeSet S
        · rw [Set.indicator_of_mem hx]
          exact hFM S x
        · rw [Set.indicator_of_notMem hx, norm_zero]
          positivity)
    have h2 : ∀ x, f x * z x = (D.card : ℝ)⁻¹ * ∑ S ∈ D,
        ρ S * ((ScalarOverlap.cubeSet S).indicator (F S) x * z x) := fun x ↦ by
      simp only [hf, mul_assoc, Finset.sum_mul]
    simp only [h2]
    rw [integral_const_mul, integral_finsetSum _ fun S hS ↦ (h1 S hS).const_mul _]
    refine congrArg _ (Finset.sum_congr rfl fun S hSD ↦ ?_)
    have hzS := hS hz S hSD
    have hgz : Integrable (fun x ↦ g S x * z x) (ν S) :=
      hzS.bdd_mul (c := B) (hac S hSD (hgm S)) (Filter.Eventually.of_forall (hgM S))
    rw [← integral_fluctuation_mul (hgi S hSD) hzS hgz, integral_const_mul]
    have h3 : ∀ x, (ScalarOverlap.cubeSet S).indicator (F S) x * z x =
        (ScalarOverlap.cubeSet S).indicator (fun x ↦ F S x * z x) x := fun x ↦ by
      by_cases hx : x ∈ ScalarOverlap.cubeSet S
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    simp only [h3]
    rw [hμ, hν, normalizedCubeMeasure, cubeMeasure, ScalarOverlap.normalizedCubeMeasure,
      ScalarOverlap.cubeMeasure, integral_smul_measure, integral_smul_measure,
      setIntegral_indicator (ScalarOverlap.measurableSet_cubeSet S),
      Set.inter_eq_self_of_subset_right
        (ScalarOverlap.cubeSet_subset_cubeSet_of_mem_centersAtDepth hSD),
      ENNReal.toReal_ofReal (inv_nonneg.2 hVQ.le), ENNReal.toReal_ofReal (inv_nonneg.2 (hVS S).le),
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [hρ]
    field_simp
  -- the bound of the pairing
  have hAeq : (D.card : ℝ≥0∞)⁻¹ * ∑ S ∈ D, ∫⁻ x, ‖g S x‖ₑ ^ r' ∂ν S = A := by
    rw [hA, truncatedOscillationMean]
    refine congrArg _ (Finset.sum_congr rfl fun S _ ↦ lintegral_congr fun x ↦ ?_)
    exact enorm_truncatedPower_rpow hconj hM _
  have hbound : ∀ z : Vec d → ℝ, Integrable z μ → ENNReal.ofReal |∫ x, f x * z x ∂μ| ≤
      A ^ r'⁻¹ * finsetMeanNorm D p.exponent fun S ↦ overlapOscillation S p.exponent z := by
    intro z hz
    have hzm : ∀ S ∈ D, AEStronglyMeasurable (fun x ↦ z x - ∫ y, z y ∂ν S) (ν S) := fun S hSD ↦
      (hS hz S hSD).1.sub aestronglyMeasurable_const
    have h1 := ofReal_abs_mean_integral_mul_le D ν hconj g (fun S x ↦ z x - ∫ y, z y ∂ν S)
      (fun S hSD ↦ hac S hSD (hgm S)) hzm
    rw [← hpair z hz, hAeq] at h1
    refine h1.trans (le_of_eq (congrArg _ ?_))
    rw [finsetMeanNorm, ite_eq_right p.lt_top.ne]
    refine congrArg (fun a ↦ (_ * a) ^ _) (Finset.sum_congr rfl fun S hSD ↦ ?_)
    rw [overlapOscillation, eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans p.one_lt).ne'
      p.lt_top.ne (hzm S hSD), one_div, ENNReal.rpow_inv_rpow hconj.ne_zero]
  have hpos : ∀ S x, 0 ≤ g S x * (u x - ∫ y, u y ∂ν S) := fun S x ↦
    (Real.rpow_nonneg (le_min (abs_nonneg _) hM) _).trans
      (rpow_min_le_truncatedPower_mul hr1 hM _)
  refine ⟨f, hfb, ?_, ?_, ?_, hbound⟩
  · rw [hpair u hu, hA, truncatedOscillationMean, ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
      ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_sum_of_nonneg fun S _ ↦ integral_nonneg (hpos S)]
    refine mul_le_mul_right (Finset.sum_le_sum fun S hSD ↦ ?_) _
    have hint : Integrable (fun x ↦ g S x * (u x - ∫ y, u y ∂ν S)) (ν S) :=
      ((hS hu S hSD).sub (integrable_const _)).bdd_mul (c := B) (hac S hSD (hgm S))
        (Filter.Eventually.of_forall (hgM S))
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hpos S))]
    refine lintegral_mono fun x ↦ ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (le_min (abs_nonneg _) hM) hconj.nonneg]
    exact ENNReal.ofReal_le_ofReal (rpow_min_le_truncatedPower_mul hr1 hM _)
  · rw [hpair u hu]
    exact mul_nonneg (inv_nonneg.2 hc.le)
      (Finset.sum_nonneg fun S _ ↦ integral_nonneg (hpos S))
  · rw [← hpr']
    refine eLpNorm_le_of_abs_integral_mul_le hconj hM'0 hfm hfM fun z hzm hzM ↦ ?_
    have hz : Integrable z μ := Integrable.of_bound hzm _ (Filter.Eventually.of_forall hzM)
    refine (hbound z hz).trans ?_
    rw [hpr]
    have h1 : finsetMeanNorm D p.exponent (fun S ↦ overlapOscillation S p.exponent z) ≤
        2 * (3 ^ d * eLpNorm z p.exponent μ) := by
      refine (finsetMeanNorm_mono _ fun S _ ↦
        overlapOscillation_le_two_mul S p.one_lt.le z).trans ?_
      rw [finsetMeanNorm_const_mul D (zero_lt_one.trans p.one_lt).ne']
      exact mul_le_mul_right (finsetMeanNorm_eLpNorm_overlap_le Q j p.one_lt.le p.lt_top.ne
        (hQ hz).1) _
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    ring

/-- The dual function of the truncated oscillations at the scale `3^{m-j}`. -/
theorem exists_scaleDatum (d : ℕ) [NeZero d] (p : FiniteLpExponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (j : ℕ) (u : H1Function (openCubeSet (originCube d m))) (M : ℝ),
      0 ≤ M → ∃ f : Vec d → ℝ,
        (∀ t, MemLp f t (normalizedCubeMeasure (originCube d m))) ∧
        truncatedOscillationMean (originCube d m) j p.exponent.toReal M (fun x ↦ u x) ≤
          ENNReal.ofReal (∫ x, f x * u x ∂normalizedCubeMeasure (originCube d m)) ∧
        0 ≤ ∫ x, f x * u x ∂normalizedCubeMeasure (originCube d m) ∧
        eLpNorm f p.conjugate.exponent (normalizedCubeMeasure (originCube d m)) ≤
          ENNReal.ofReal C * truncatedOscillationMean (originCube d m) j p.exponent.toReal M
            (fun x ↦ u x) ^ p.conjugate.exponent.toReal⁻¹ ∧
        ∀ z : H10Function (openCubeSet (originCube d m)),
          ENNReal.ofReal |∫ x, f x * z.toH1Function x ∂normalizedCubeMeasure (originCube d m)| ≤
            ENNReal.ofReal (C * (cubeScaleFactor (originCube d m) / 3 ^ j)) *
              truncatedOscillationMean (originCube d m) j p.exponent.toReal M (fun x ↦ u x) ^
                p.conjugate.exponent.toReal⁻¹ *
              eLpNorm (fun x ↦ HilbertVec.ofVec (z.toH1Function.grad x)) p.exponent
                (normalizedCubeMeasure (originCube d m)) := by
  obtain ⟨C, hC, hP⟩ := exists_finsetMeanNorm_oscillation_le d p
  refine ⟨C + 2 * 3 ^ d, by positivity, fun m j u M hM ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedCubeMeasure (originCube d m)) :=
    ⟨normalizedCubeMeasure_apply_univ _⟩
  have hint : ∀ v : H1Function (openCubeSet (originCube d m)),
      Integrable (fun x ↦ v x) (normalizedCubeMeasure (originCube d m)) := by
    intro v
    have h : MemLp (fun x ↦ v x) 2 (normalizedCubeMeasure (originCube d m)) := by
      rw [normalizedCubeMeasure, cubeMeasure,
        volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      exact v.memL2.smul_measure ENNReal.ofReal_ne_top
    exact h.integrable (by norm_num)
  obtain ⟨f, h1, h2, h0, h3, h4⟩ := exists_scaleDatum_aux p (originCube d m) j (hint u) hM
  refine ⟨f, h1, h2, h0, h3.trans (mul_le_mul' ?_ le_rfl), fun z ↦ ?_⟩
  · rw [ENNReal.ofReal_add hC.le (by positivity), ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_pow (by norm_num)]
    norm_num
  · refine (h4 _ (hint z.toH1Function)).trans ((mul_le_mul_right (hP m j z) _).trans ?_)
    rw [← mul_assoc, mul_comm (_ ^ _) (ENNReal.ofReal _)]
    have hl : 0 < cubeScaleFactor (originCube d m) / 3 ^ j :=
      div_pos (Gagliardo.cubeScaleFactor_pos' _) (by positivity)
    gcongr
    linarith [show (0 : ℝ) < 2 * 3 ^ d by positivity]

end AnomalousScaling
