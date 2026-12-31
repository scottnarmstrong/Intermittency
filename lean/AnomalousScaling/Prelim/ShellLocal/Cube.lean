module

public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import AnomalousScaling.Prelim.ShellLocal.Bounds
import AnomalousScaling.Prelim.ShellLocal.Fold
import AnomalousScaling.Prelim.ShellDet.Reflection
import Homogenization.Sobolev.Foundations.CubePoisson.Solver
import Homogenization.Sobolev.Foundations.CoerciveH1Dilation
import Homogenization.Sobolev.Foundations.CoerciveH1Translation
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.AxisCubeHarmonicCovariance

/-!
# The local gradient estimate on a cube

(e.pre.local), `05-preliminaries.tex:489–498`: for `v ∈ H¹₀(W)` with `-Δv = f ∈ L^∞(W)` on a cube
`W`, the gradient has a continuous representative `G` on `W` with the value and log-Lipschitz
bounds, and where `f` vanishes the derivatives of `v` of order one and two are pairings of `∇v`
with localized weights.  The proof pulls `v` back to the unit cube, reflects it oddly to the cube of side
three, applies the interior estimate there and folds the weights back.
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology ENNReal Pointwise

namespace AnomalousScaling.Prelim.ShellLocal

variable {d : ℕ}

/-- (e.pre.local) and the weight representation of `05-preliminaries.tex:498`, for one constant
depending on the dimension.  `G` is the continuous representative of `∇v` on the cube; two such
representatives agree everywhere on the cube. -/
theorem exists_poissonGradient_local (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Vec d) (S : ℝ), 0 < S →
      ∀ (v : H10Function (axisCube b S)) (f : Vec d → ℝ) (M : ℝ),
        AEStronglyMeasurable f (volume.restrict (axisCube b S)) →
        (∀ᵐ y ∂volume.restrict (axisCube b S), |f y| ≤ M) →
        WeakPoissonEquationOn (axisCube b S) v.toH1Function f →
        ∃ G : Vec d → Vec d, ContinuousOn G (axisCube b S) ∧
          G =ᵐ[volume.restrict (axisCube b S)] v.toH1Function.grad ∧
          ∀ x ∈ axisCube b S, ∀ t : ℝ, 0 < t → t ≤ C⁻¹ * S →
            ‖HilbertVec.ofVec (G x)‖ ≤ C * (t ^ (-(d : ℝ) / 2) *
                (eLpNorm (fun y => HilbertVec.ofVec (v.toH1Function.grad y)) 2
                  (volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)))).toReal + t * M) ∧
            (∀ x' ∈ axisCube b S, 0 < ‖HilbertVec.ofVec (x - x')‖ →
              ‖HilbertVec.ofVec (x - x')‖ ≤ t / 2 →
              ‖HilbertVec.ofVec (G x - G x')‖ ≤ C * ‖HilbertVec.ofVec (x - x')‖ *
                (t ^ (-1 - (d : ℝ) / 2) *
                  (eLpNorm (fun y => HilbertVec.ofVec (v.toH1Function.grad y)) 2
                    (volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)))).toReal +
                  (1 + Real.log (t / ‖HilbertVec.ofVec (x - x')‖)) * M)) ∧
            ((∀ᵐ y ∂volume.restrict (axisCube b S ∩ euclideanBall x (2 * t)), f y = 0) →
              ∀ i : Fin d,
                (∃ η : Vec d → Vec d, MemLp (fun y => HilbertVec.ofVec (η y)) 2 volume ∧
                  (∀ y ∉ axisCube b S ∩ euclideanBall x (2 * t), η y = 0) ∧
                  (eLpNorm (fun y => HilbertVec.ofVec (η y)) 2 volume).toReal ≤
                    C * t ^ (-(d : ℝ) / 2) ∧
                  G x i = ∫ y in axisCube b S, vecDot (η y) (v.toH1Function.grad y)) ∧
                DifferentiableAt ℝ (fun z => G z i) x ∧
                ∀ j : Fin d, ∃ η : Vec d → Vec d,
                  MemLp (fun y => HilbertVec.ofVec (η y)) 2 volume ∧
                  (∀ y ∉ axisCube b S ∩ euclideanBall x (2 * t), η y = 0) ∧
                  (eLpNorm (fun y => HilbertVec.ofVec (η y)) 2 volume).toReal ≤
                    C * t ^ (-1 - (d : ℝ) / 2) ∧
                  fderiv ℝ (fun z => G z i) x (basisVec j) =
                    ∫ y in axisCube b S, vecDot (η y) (v.toH1Function.grad y)) := by
  obtain ⟨C₁, hC₁, hbounds⟩ := exists_shellRep_bounds d
  have hK := contDiff_shellKernel (d := d)
  have hKs : ∀ z : Vec d, 1 ≤ vecNormSq z → shellKernel d z = 0 :=
    fun _ h => shellKernel_eq_zero h
  obtain ⟨BK, hBK⟩ := hK.continuous.bounded_above_of_compact_support
    (hasCompactSupport_of_eq_zero_of_one_le hKs)
  have hBK0 : 0 ≤ BK := (norm_nonneg _).trans (hBK 0)
  have hD : ∀ j : Fin d, ∃ B, ∀ z, ‖derivKernel d j z‖ ≤ B := fun j =>
    (contDiff_derivKernel j).continuous.bounded_above_of_compact_support
      (hasCompactSupport_of_eq_zero_of_one_le fun _ h => derivKernel_eq_zero j h)
  choose BD hBD using hD
  have hBD0 : ∀ j, 0 ≤ BD j := fun j => (norm_nonneg _).trans (hBD j 0)
  set θ : ℝ := ((3 : ℝ) ^ d) ^ (1 / 2 : ℝ) with hθ
  have hθ1 : 1 ≤ θ := Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by norm_num)
  set Bsum : ℝ := BK + ∑ j, BD j with hBsum
  have hsumD : 0 ≤ ∑ j, BD j := Finset.sum_nonneg fun j _ => hBD0 j
  set C : ℝ := 4 + C₁ * θ + 3 ^ d * Bsum * 2 ^ d with hC
  have hBsum0 : 0 ≤ Bsum := add_nonneg hBK0 hsumD
  have hrest : 0 ≤ 3 ^ d * Bsum * 2 ^ d := by positivity
  have hC₁θ : 0 ≤ C₁ * θ := mul_nonneg hC₁.le (zero_le_one.trans hθ1)
  have hC4 : 4 ≤ C := by linarith only [hC, hrest, hC₁θ]
  have hCθ : C₁ * θ ≤ C := by linarith only [hC, hrest]
  have hC₁C : C₁ ≤ C := le_trans (le_mul_of_one_le_right hC₁.le hθ1) hCθ
  have hCB : ∀ B, 0 ≤ B → B ≤ Bsum → 3 ^ d * B * 2 ^ d ≤ C := fun B _ hB => by
    have : 3 ^ d * B * 2 ^ d ≤ 3 ^ d * Bsum * 2 ^ d := by gcongr
    linarith only [hC, this, hC₁θ]
  refine ⟨C, by linarith only [hC4], fun b S hS => ?_⟩
  -- geometry of the pull-back
  obtain ⟨W, hW⟩ : ∃ W, axisCube b S = W := ⟨_, rfl⟩
  rw [hW]
  intro v f M hf hfM heq
  set c : Vec d := CubeCalderonZygmund.axisCubeCenter b S with hc
  set W₀ := openCubeSet (originCube d 0) with hW₀
  set U := openCubeSet (originCube d (0 + 1)) with hU
  have hUo : IsOpen U := isOpen_openCubeSet _
  have hW₀o : IsOpen W₀ := isOpen_openCubeSet _
  have hWo : IsOpen W := hW ▸ isOpen_axisCube _ _
  have hWT : W = translateSet c (S • W₀) :=
    hW.symm.trans
      (CubeCalderonZygmund.axisCube_eq_translateSet_smul_openCubeSet_originCube_zero b S hS)
  let Φ : Vec d → Vec d := fun y => S • y + c
  let Ψ : Vec d → Vec d := fun z => S⁻¹ • (z - c)
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z => by
    simp [Φ, Ψ, smul_inv_smul₀ hS.ne']
  have hΨΦ : ∀ y, Ψ (Φ y) = y := fun y => by
    simp [Φ, Ψ, inv_smul_smul₀ hS.ne']
  have hΨmem : ∀ z, Ψ z ∈ W₀ ↔ z ∈ W := fun z => by
    rw [hWT, mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hS.ne']
  have hpre : Φ ⁻¹' W = W₀ := by
    ext y
    rw [mem_preimage, ← hΨmem, hΨΦ]
  have hsq : ∀ y z : Vec d, euclideanSqDist (Φ y) z = S ^ 2 * euclideanSqDist y (Ψ z) := by
    intro y z
    conv_lhs => rw [← hΦΨ z]
    simp only [euclideanSqDist, vecNormSq, vecDot, Φ, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpreB : ∀ (z : Vec d) (R : ℝ),
      Φ ⁻¹' (W ∩ euclideanBall z R) = W₀ ∩ euclideanBall (Ψ z) (R / S) := by
    intro z R
    rw [preimage_inter, hpre]
    congr 1
    ext y
    change euclideanSqDist (Φ y) z < R ^ 2 ↔ euclideanSqDist y (Ψ z) < (R / S) ^ 2
    rw [hsq, div_pow, lt_div_iff₀' (by positivity)]
  have hemb : MeasurableEmbedding Φ := (map_affine_restrict hS c univ).1
  have hmap : ∀ A, Measure.map Φ (volume.restrict (Φ ⁻¹' A)) =
      ENNReal.ofReal ((S ^ d)⁻¹) • volume.restrict A := fun A => (map_affine_restrict hS c A).2
  have hscalar0 : ENNReal.ofReal ((S ^ d)⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have haeΦ : ∀ (A : Set (Vec d)) (p : Vec d → Prop), (∀ᵐ z ∂volume.restrict A, p z) →
      ∀ᵐ y ∂volume.restrict (Φ ⁻¹' A), p (Φ y) := by
    intro A p h
    rw [← hemb.ae_map_iff, hmap]
    exact (Measure.ae_ennreal_smul_measure_iff hscalar0).2 h
  have hintΦ : ∀ h : Vec d → ℝ, ∫ z in W, h z = S ^ d * ∫ y in W₀, h (Φ y) := by
    intro h
    rw [← hpre, ← hemb.integral_map, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      mul_inv_cancel_left₀ (pow_ne_zero _ hS.ne')]
  -- pull back the solution
  obtain ⟨w, hwg⟩ : ∃ w : H10Function W₀, w.toH1Function.grad =
      fun y => S • v.toH1Function.grad (Φ y) := by
    have key : ∀ W', W' = translateSet c (S • W₀) → ∀ v' : H10Function W',
        ∃ w : H10Function W₀, w.toH1Function.grad =
          fun y => S • v'.toH1Function.grad (Φ y) := by
      rintro W' rfl v'
      exact ⟨(H10Function.untranslate c v').unscale hS, rfl⟩
    exact key W hWT v
  -- a bounded measurable representative of the forcing
  have hM : 0 ≤ M := by
    have hne : (volume.restrict W) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]
      refine (hWo.measure_pos volume ?_).ne'
      exact ⟨c, (hΨmem c).1 (by
        simp only [Ψ, sub_self, smul_zero, hW₀, mem_openCubeSet_originCube_iff]
        intro i
        norm_num)⟩
    have : (ae (volume.restrict W)).NeBot := ae_neBot.2 hne
    obtain ⟨y, hy⟩ := hfM.exists
    exact (abs_nonneg _).trans hy
  let f₂ : Vec d → ℝ := fun y => max (-M) (min M (hf.mk f y))
  have hf₂m : Measurable f₂ :=
    measurable_const.max (measurable_const.min hf.stronglyMeasurable_mk.measurable)
  have hf₂M : ∀ y, |f₂ y| ≤ M := fun y =>
    abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  have hf₂ae : f₂ =ᵐ[volume.restrict W] f := by
    filter_upwards [hfM, hf.ae_eq_mk] with y hy he
    rw [abs_le, he] at hy
    simp only [f₂, min_eq_right hy.2, max_eq_right hy.1, he]
  let F : Vec d → ℝ := fun y => S ^ 2 * f₂ (Φ y)
  have hFm : Measurable F :=
    (hf₂m.comp ((measurable_const_smul S).add_const c)).const_mul _
  have hFM : ∀ y, |F y| ≤ S ^ 2 * M := fun y => by
    rw [abs_mul, abs_of_nonneg (sq_nonneg S)]
    exact mul_le_mul_of_nonneg_left (hf₂M _) (sq_nonneg S)
  -- the pulled-back equation
  have hweq : WeakPoissonEquationOn W₀ w.toH1Function F := by
    intro φ hφ hφc hφs
    let ψ : Vec d → ℝ := fun z => φ (Ψ z)
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp ((contDiff_id.sub contDiff_const).const_smul S⁻¹)
    let e : Vec d ≃ₜ Vec d :=
      (Homeomorph.addRight (-c)).trans (Homeomorph.smulOfNeZero S⁻¹ (inv_ne_zero hS.ne'))
    have heψ : ψ = φ ∘ e := by
      funext z
      simp [ψ, Ψ, e, sub_eq_add_neg]
    have hψc : HasCompactSupport ψ := heψ ▸ hφc.comp_homeomorph e
    have hψs : tsupport ψ ⊆ W := by
      intro z hz
      rw [heψ, tsupport_comp_eq_preimage] at hz
      have : e z = Ψ z := by simp [e, Ψ, sub_eq_add_neg]
      exact (hΨmem z).1 (this ▸ hφs hz)
    have htest := heq ψ hψ hψc hψs
    have hgrad : ∀ y, euclideanGradient ψ (Φ y) = S⁻¹ • euclideanGradient φ y := by
      intro y
      funext i
      have h := ((hφ.differentiable (by simp) (Ψ (Φ y))).hasFDerivAt).comp (Φ y)
        (((hasFDerivAt_id (Φ y)).sub_const c).const_smul S⁻¹)
      change fderiv ℝ ψ (Φ y) (basisVec i) = S⁻¹ * fderiv ℝ φ y (basisVec i)
      rw [show fderiv ℝ ψ (Φ y) = _ from h.fderiv, hΨΦ]
      simp
    have hψΦ : ∀ y, ψ (Φ y) = φ y := fun y => by simp only [ψ, hΨΦ]
    rw [hintΦ, hintΦ] at htest
    replace htest := mul_left_cancel₀ (pow_ne_zero d hS.ne') htest
    simp only [hgrad, hψΦ, vecDot_smul_right, integral_const_mul] at htest
    have hae : ∫ y in W₀, f (Φ y) * φ y = ∫ y in W₀, f₂ (Φ y) * φ y := by
      refine integral_congr_ae ?_
      have h := haeΦ W _ hf₂ae
      rw [hpre] at h
      filter_upwards [h] with y hy
      rw [hy]
    rw [hae, inv_mul_eq_iff_eq_mul₀ hS.ne'] at htest
    simp only [hwg, vecDot_smul_left, integral_const_mul, F, mul_assoc, htest]
    ring
  -- odd reflection
  have hfin : IsFiniteMeasure (volume.restrict W₀) :=
    isFiniteMeasure_restrict.2 (ne_of_lt
      (isOpenBoundedConvexDomain_openCubeSet _).isBoundedDomain.isBounded.measure_lt_top)
  have hF2 : MemScalarL2 W₀ F :=
    MemLp.of_bound hFm.aestronglyMeasurable (S ^ 2 * M) (.of_forall hFM)
  have hweak : CubeDirichletWeakPoissonProblem (originCube d 0) w F := hweq.h10 hW₀o hF2
  have hFn : MemLp F 2 (normalizedCubeMeasure (originCube d 0)) :=
    MemLp.of_bound hFm.aestronglyMeasurable (S ^ 2 * M) (.of_forall hFM)
  obtain ⟨uP, -, hPg, hPeq⟩ :=
    hweak.exists_cubeDirichletOddReflectionParent_weakPoissonEquationOn_originCube hFn
  set g := cubeDirichletOddReflectionScalar (originCube d 0) F with hg
  have hgm : Measurable g :=
    (measurable_cubeDirichletOddReflectionSign _).mul (hFm.comp (measurable_cubeCoordinateFold _))
  have hgM : ∀ y, |g y| ≤ S ^ 2 * M := fun y => by
    rw [hg, cubeDirichletOddReflectionScalar_apply, abs_mul, abs_cubeDirichletOddReflectionSign,
      one_mul]
    exact hFM _
  have hball : ∀ y ∈ W₀, Metric.closedBall y (1 / 2) ⊆ U := by
    intro y hy z hz
    rw [hW₀, mem_openCubeSet_originCube_iff] at hy
    rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by norm_num)] at hz
    rw [hU, mem_openCubeSet_originCube_iff]
    intro i
    have h1 := hy i
    have h2 := abs_le.1 (hz i)
    rw [Pi.sub_apply] at h2
    norm_num at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hball4 : ∀ y ∈ W₀, Metric.closedBall y (1 / 4) ⊆ U := fun y hy =>
    (Metric.closedBall_subset_closedBall (by norm_num)).trans (hball y hy)
  set Gr := shellRep uP g (1 / 4) with hGr
  refine ⟨fun z => S⁻¹ • Gr (Ψ z), ?_, ?_, ?_⟩
  · exact (((continuous_shellRep hUo uP hgm hgM (by norm_num)).comp
      (by fun_prop : Continuous Ψ)).const_smul S⁻¹).continuousOn
  · have h1 := ae_shellRep_eq_grad hUo hPeq hgm hgM (ρ := 1 / 4) (by norm_num)
    have h2 : ∀ᵐ y ∂volume.restrict W₀, S⁻¹ • Gr y = v.toH1Function.grad (Φ y) := by
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hW₀o.measurableSet] with y hy hyW
      rw [hGr, hy (hball4 y hyW), hPg,
        cubeDirichletOddReflectionVectorField_eq_self_of_mem_openCubeSet _ _ hyW, hwg,
        inv_smul_smul₀ hS.ne']
    have h3 : ∀ᵐ z ∂Measure.map Φ (volume.restrict (Φ ⁻¹' W)),
        S⁻¹ • Gr (Ψ z) = v.toH1Function.grad z := by
      rw [hemb.ae_map_iff, hpre]
      filter_upwards [h2] with y hy
      rw [hΨΦ, hy]
    rw [hmap] at h3
    exact (Measure.ae_ennreal_smul_measure_iff hscalar0).1 h3
  intro x hx t ht htS
  have hx₀ : Ψ x ∈ W₀ := (hΨmem x).2 hx
  set τ : ℝ := t / S with hτ
  have hτ0 : 0 < τ := div_pos ht hS
  have hτ4 : τ ≤ 1 / 4 := by
    rw [hτ, div_le_iff₀ hS]
    refine htS.trans (mul_le_mul_of_nonneg_right ?_ hS.le)
    rw [one_div]
    exact inv_anti₀ (by norm_num) hC4
  have hBU : ∀ y ∈ W₀, euclideanBall y (2 * τ) ⊆ U := fun y hy =>
    ((euclideanBall_subset_metricBall (by positivity)).trans Metric.ball_subset_closedBall).trans
      ((Metric.closedBall_subset_closedBall (by linarith only [hτ4])).trans (hball y hy))
  have hGrτ : ∀ y ∈ W₀, Gr y = shellRep uP g τ y := fun y hy =>
    shellRep_eq_of_le hUo hPeq hgm hgM hτ0 hτ4 (hball4 y hy)
  set N : ℝ := (eLpNorm (fun y => HilbertVec.ofVec (v.toH1Function.grad y)) 2
    (volume.restrict (W ∩ euclideanBall x (2 * t)))).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have h2τ : 2 * t / S = 2 * τ := by rw [hτ, mul_div_assoc]
  -- the energy of the reflected solution
  set N' : ℝ := (eLpNorm (fun y => HilbertVec.ofVec (uP.grad y)) 2
    (volume.restrict (euclideanBall (Ψ x) (2 * τ)))).toReal with hN'
  have hN'N : N' ≤ θ * (S * ((S ^ d)⁻¹) ^ (1 / 2 : ℝ)) * N := by
    have hrefl := AnomalousScaling.Prelim.ShellDet.eLpNorm_oddReflection_on_ball_le (m := 0)
      w.toH1Function.grad hx₀ (hBU _ hx₀)
    have hpull : eLpNorm (fun y => HilbertVec.ofVec (w.toH1Function.grad y)) 2
        (volume.restrict (W₀ ∩ euclideanBall (Ψ x) (2 * τ))) =
        ENNReal.ofReal S * (ENNReal.ofReal ((S ^ d)⁻¹) ^ (1 / 2 : ℝ) *
          eLpNorm (fun y => HilbertVec.ofVec (v.toH1Function.grad y)) 2
            (volume.restrict (W ∩ euclideanBall x (2 * t)))) := by
      have hfun : (fun y => HilbertVec.ofVec (w.toH1Function.grad y)) =
          S • ((fun z => HilbertVec.ofVec (v.toH1Function.grad z)) ∘ Φ) := by
        funext y
        rw [hwg]
        rfl
      rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hS.le, ← h2τ, ← hpreB,
        ← hemb.eLpNorm_map_measure, hmap, eLpNorm_smul_measure_of_ne_zero hscalar0,
        smul_eq_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hfinN : eLpNorm (fun y => HilbertVec.ofVec (v.toH1Function.grad y)) 2
        (volume.restrict (W ∩ euclideanBall x (2 * t))) ≠ ⊤ :=
      ((memHilbertVectorL2_hilbertifyVecField v.toH1Function.grad_memVectorL2).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)).eLpNorm_ne_top
    rw [hpull] at hrefl
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hfinN))) hrefl
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hS.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (S ^ d)⁻¹)] at h
    rw [hN', hPg]
    refine h.trans_eq ?_
    rw [hθ, hN]
    ring
  have hscale : τ ^ (-(d : ℝ) / 2) * (S * ((S ^ d)⁻¹) ^ (1 / 2 : ℝ)) =
      S * t ^ (-(d : ℝ) / 2) := by
    have h : ((S ^ d)⁻¹) ^ (1 / 2 : ℝ) = S ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg hS.le, ← Real.rpow_mul hS.le]
      congr 1
      ring
    have hne : S ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    rw [h, hτ, Real.div_rpow ht.le hS.le]
    field_simp
  have hA : τ ^ (-(d : ℝ) / 2) * N' ≤ S * (θ * (t ^ (-(d : ℝ) / 2) * N)) := by
    refine (mul_le_mul_of_nonneg_left hN'N (Real.rpow_nonneg hτ0.le _)).trans_eq ?_
    linear_combination θ * N * hscale
  have hnormS : ∀ V : Vec d, ‖HilbertVec.ofVec (S⁻¹ • V)‖ = S⁻¹ * ‖HilbertVec.ofVec V‖ := by
    intro V
    change ‖S⁻¹ • HilbertVec.ofVec V‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS.le)]
  have hX : 0 ≤ t ^ (-(d : ℝ) / 2) * N := mul_nonneg (Real.rpow_nonneg ht.le _) hN0
  refine ⟨?_, fun x' hx' hr hrt => ?_, fun h0 i => ?_⟩
  · have h := (hbounds U hUo uP g _ hgm hgM τ hτ0 (Ψ x) (hBU _ hx₀)).1
    rw [← hGrτ _ hx₀, ← hN'] at h
    rw [hnormS, inv_mul_le_iff₀ hS]
    have h2 : τ * (S ^ 2 * M) = S * (t * M) := by
      rw [hτ]
      field_simp
    refine h.trans ?_
    rw [h2]
    refine (mul_le_mul_of_nonneg_left (add_le_add hA le_rfl) hC₁.le).trans ?_
    have h3 : C₁ * θ * (t ^ (-(d : ℝ) / 2) * N) ≤ C * (t ^ (-(d : ℝ) / 2) * N) :=
      mul_le_mul_of_nonneg_right hCθ hX
    have h4 : C₁ * (t * M) ≤ C * (t * M) :=
      mul_le_mul_of_nonneg_right hC₁C (mul_nonneg ht.le hM)
    calc
      _ = S * (C₁ * θ * (t ^ (-(d : ℝ) / 2) * N) + C₁ * (t * M)) := by ring
      _ ≤ S * (C * (t ^ (-(d : ℝ) / 2) * N) + C * (t * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) hS.le
      _ = _ := by ring
  · have hx'₀ : Ψ x' ∈ W₀ := (hΨmem x').2 hx'
    set r : ℝ := ‖HilbertVec.ofVec (x - x')‖ with hrdef
    have hr' : ‖HilbertVec.ofVec (Ψ x - Ψ x')‖ = r / S := by
      have : Ψ x - Ψ x' = S⁻¹ • (x - x') := by
        simp only [Ψ]
        rw [← smul_sub, sub_sub_sub_cancel_right]
      rw [this, hnormS, ← hrdef, inv_mul_eq_div]
    have hrτ : r / S ≤ τ / 2 := by
      rw [hτ, div_right_comm]
      exact div_le_div_of_nonneg_right hrt hS.le
    have h := (hbounds U hUo uP g _ hgm hgM τ hτ0 (Ψ x) (hBU _ hx₀)).2 (Ψ x')
      (hr' ▸ div_pos hr hS) (hr' ▸ hrτ)
    rw [← hGrτ _ hx₀, ← hGrτ _ hx'₀, ← hN', hr',
      show τ / (r / S) = t / r by rw [hτ]; field_simp] at h
    rw [← smul_sub, hnormS, inv_mul_le_iff₀ hS]
    have hlog : 0 ≤ Real.log (t / r) :=
      Real.log_nonneg ((one_le_div hr).2 (hrt.trans (by linarith)))
    have hpow : ∀ s : ℝ, 0 < s → s ^ (-1 - (d : ℝ) / 2) = s⁻¹ * s ^ (-(d : ℝ) / 2) := by
      intro s hs
      rw [← Real.rpow_neg_one, ← Real.rpow_add hs]
      congr 1
      ring
    have hA' : τ ^ (-1 - (d : ℝ) / 2) * N' ≤ S ^ 2 * (θ * (t ^ (-1 - (d : ℝ) / 2) * N)) := by
      rw [hpow τ hτ0, hpow t ht, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hA (inv_nonneg.2 hτ0.le)).trans_eq ?_
      rw [hτ]
      field_simp
    refine h.trans ?_
    have hY : 0 ≤ t ^ (-1 - (d : ℝ) / 2) * N := mul_nonneg (Real.rpow_nonneg ht.le _) hN0
    have hZ : 0 ≤ (1 + Real.log (t / r)) * M := mul_nonneg (by linarith) hM
    have h3 : C₁ * θ * (t ^ (-1 - (d : ℝ) / 2) * N) ≤ C * (t ^ (-1 - (d : ℝ) / 2) * N) :=
      mul_le_mul_of_nonneg_right hCθ hY
    have h4 : C₁ * ((1 + Real.log (t / r)) * M) ≤ C * ((1 + Real.log (t / r)) * M) :=
      mul_le_mul_of_nonneg_right hC₁C hZ
    have hrS : 0 ≤ r / S := (div_pos hr hS).le
    calc
      _ ≤ C₁ * (r / S) * (S ^ 2 * (θ * (t ^ (-1 - (d : ℝ) / 2) * N)) +
            (1 + Real.log (t / r)) * (S ^ 2 * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA' le_rfl) (mul_nonneg hC₁.le hrS)
      _ = S * r * (C₁ * θ * (t ^ (-1 - (d : ℝ) / 2) * N) +
            C₁ * ((1 + Real.log (t / r)) * M)) := by
        field_simp
      _ ≤ S * r * (C * (t ^ (-1 - (d : ℝ) / 2) * N) + C * ((1 + Real.log (t / r)) * M)) :=
        mul_le_mul_of_nonneg_left (add_le_add h3 h4) (mul_nonneg hS.le hr.le)
      _ = _ := by ring
  · -- the forcing vanishes near `x`
    have hg0 : ∀ᵐ y : Vec d, y ∈ euclideanBall (Ψ x) (2 * τ) → g y = 0 := by
      refine ae_oddReflectionScalar_eq_zero hx₀ (hBU _ hx₀) ?_
      have h1 : ∀ᵐ z ∂volume.restrict (W ∩ euclideanBall x (2 * t)), f₂ z = 0 := by
        filter_upwards [h0, ae_restrict_of_ae_restrict_of_subset inter_subset_left hf₂ae]
          with z hz he
        rw [he, hz]
      have h2 := haeΦ _ _ h1
      rw [hpreB, h2τ] at h2
      filter_upwards [h2] with y hy
      simp only [F, hy, mul_zero]
    obtain ⟨hval, hdiff, hder⟩ := shellRep_of_forcing_eq_zero hUo uP hτ0 hg0 i
    have hpair : ∀ (φ : Vec d → ℝ), (∀ z : Vec d, 1 ≤ vecNormSq z → φ z = 0) →
        scaleAvg φ (gradExt uP i) τ (Ψ x) =
          ∫ y in U, (τ ^ d)⁻¹ * φ (τ⁻¹ • (y - Ψ x)) *
            cubeDirichletOddReflectionVectorField (originCube d 0) w.toH1Function.grad y i := by
      intro φ _
      rw [← integral_indicator hUo.measurableSet]
      refine integral_congr_ae (.of_forall fun y => ?_)
      change (τ ^ d)⁻¹ * φ (τ⁻¹ • (y - Ψ x)) * U.indicator (fun y => uP.grad y i) y =
        U.indicator (fun y => (τ ^ d)⁻¹ * φ (τ⁻¹ • (y - Ψ x)) *
          cubeDirichletOddReflectionVectorField (originCube d 0) w.toH1Function.grad y i) y
      by_cases hy : y ∈ U
      · rw [indicator_of_mem hy, indicator_of_mem hy, hPg]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    -- the weights, pulled forward to the cube
    have hweight : ∀ (φ : Vec d → ℝ), Continuous φ →
        (∀ z : Vec d, 1 ≤ vecNormSq z → φ z = 0) → ∀ B : ℝ, (∀ z, ‖φ z‖ ≤ B) → B ≤ Bsum →
        ∀ lam : ℝ, ∃ η : Vec d → Vec d,
          MemLp (fun y => HilbertVec.ofVec (η y)) 2 volume ∧
          (∀ y ∉ W ∩ euclideanBall x (2 * t), η y = 0) ∧
          (eLpNorm (fun y => HilbertVec.ofVec (η y)) 2 volume).toReal ≤
            |lam| * S ^ d * C * t ^ (-(d : ℝ) / 2) ∧
          ∫ y in W, vecDot (η y) (v.toH1Function.grad y) =
            lam * S ^ d * S⁻¹ * scaleAvg φ (gradExt uP i) τ (Ψ x) := by
      intro φ hφ hφs B hB hBB lam
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      have hτd : 0 ≤ (τ ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hτ0.le _)
      obtain ⟨η₀, hm, hn, hz, hint⟩ := exists_foldedWeight (R := τ) (β := (τ ^ d)⁻¹ * B) hx₀
        (k := fun y => (τ ^ d)⁻¹ * φ (τ⁻¹ • (y - Ψ x)))
        ((hφ.comp (by fun_prop : Continuous fun y : Vec d => τ⁻¹ • (y - Ψ x))).measurable.const_mul
          _)
        (fun y => by
          rw [abs_mul, abs_of_nonneg hτd]
          exact mul_le_mul_of_nonneg_left (hB _) hτd)
        (fun y hy => mem_euclideanBall_of_ne_zero hφs hτ0 (right_ne_zero_of_mul hy)) i
      set E := W ∩ euclideanBall x (2 * t) with hE
      have hEm : MeasurableSet E :=
        hWo.measurableSet.inter (isOpen_euclideanBall _ _).measurableSet
      set η : Vec d → Vec d := E.indicator fun z => lam • η₀ (Ψ z) with hη
      set P : ℝ := |lam| * (3 ^ d * ((τ ^ d)⁻¹ * B)) with hP
      have hP0 : 0 ≤ P :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (mul_nonneg hτd hB0))
      have hηm : Measurable η :=
        ((hm.comp (by fun_prop : Continuous Ψ).measurable).const_smul lam).indicator hEm
      have hηle : ∀ y, ‖HilbertVec.ofVec (η y)‖ ≤
          (Metric.closedBall x (2 * t)).indicator (fun _ => P) y := by
        intro y
        by_cases hy : y ∈ E
        · rw [indicator_of_mem (Metric.ball_subset_closedBall
              (euclideanBall_subset_metricBall (by positivity) hy.2)), hη,
            indicator_of_mem hy]
          change ‖lam • HilbertVec.ofVec (η₀ (Ψ y))‖ ≤ P
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hn _) (abs_nonneg _)
        · rw [hη, indicator_of_notMem hy]
          change ‖(0 : HilbertVec d)‖ ≤ _
          rw [norm_zero]
          exact indicator_nonneg (fun _ _ => hP0) _
      have hηm' : AEStronglyMeasurable (fun y => HilbertVec.ofVec (η y)) volume :=
        ((PiLp.continuous_toLp 2 _).measurable.comp hηm).aestronglyMeasurable
      have hind : MemLp ((Metric.closedBall x (2 * t)).indicator fun _ => P) 2 volume :=
        memLp_indicator_const 2 Metric.isClosed_closedBall.measurableSet P
          (Or.inr measure_closedBall_lt_top.ne)
      have hηLp : MemLp (fun y => HilbertVec.ofVec (η y)) 2 volume :=
        hind.mono' hηm' (.of_forall hηle)
      refine ⟨η, hηLp, fun y hy => indicator_of_notMem hy _, ?_, ?_⟩
      · have h := ENNReal.toReal_mono hind.eLpNorm_ne_top
          (eLpNorm_mono_ae_real (p := 2) hηm' (.of_forall hηle))
        rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
          two_ne_zero ENNReal.ofNat_ne_top, Real.volume_pi_closedBall x (by positivity),
          ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
          Real.enorm_eq_ofReal hP0, ENNReal.toReal_ofReal hP0, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ENNReal.toReal_ofNat,
          mul_one_div] at h
        refine h.trans ?_
        have hPt : P = |lam| * S ^ d * (3 ^ d * B) * (t ^ d)⁻¹ := by
          rw [hP, hτ, div_pow, inv_div]
          ring
        have h4 := inv_pow_mul_rpow_four_mul d ht
        have h5 : 0 ≤ |lam| * S ^ d := mul_nonneg (abs_nonneg _) (pow_nonneg hS.le _)
        have h6 : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht.le _
        calc
          _ = |lam| * S ^ d * (3 ^ d * B) *
              ((t ^ d)⁻¹ * (2 * (2 * t)) ^ ((d : ℝ) / 2)) := by rw [hPt]; ring
          _ = |lam| * S ^ d * (3 ^ d * B * 2 ^ d) * t ^ (-(d : ℝ) / 2) := by rw [h4]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hCB B hB0 hBB) h5) h6
      · have hpt : ∀ y ∈ W₀, vecDot (η (Φ y)) (v.toH1Function.grad (Φ y)) =
            lam * S⁻¹ * vecDot (η₀ y) (w.toH1Function.grad y) := by
          intro y hy
          have hηΦ : η (Φ y) = lam • η₀ y := by
            by_cases hE' : Φ y ∈ E
            · rw [hη, indicator_of_mem hE', hΨΦ]
            · rw [hη, indicator_of_notMem hE']
              have hyB : y ∉ euclideanBall (Ψ x) τ := by
                intro hc'
                refine hE' ?_
                have hmem : y ∈ Φ ⁻¹' E := by
                  rw [hE, hpreB, h2τ]
                  refine ⟨hy, ?_⟩
                  change euclideanSqDist y (Ψ x) < (2 * τ) ^ 2
                  exact lt_of_lt_of_le hc' (pow_le_pow_left₀ hτ0.le (by linarith) 2)
                exact hmem
              rw [hz y hy hyB, smul_zero]
          rw [hηΦ, hwg, vecDot_smul_left, vecDot_smul_right]
          field_simp
        rw [hintΦ, setIntegral_congr_fun hW₀o.measurableSet hpt, integral_const_mul,
          hint _ w.toH1Function.grad_memVectorL2, ← hpair φ hφs]
        ring
    have hSd : (S ^ d) ≠ 0 := pow_ne_zero _ hS.ne'
    have hBKB : BK ≤ Bsum := le_add_of_nonneg_right hsumD
    have hBDB : ∀ j, BD j ≤ Bsum := fun j =>
      (Finset.single_le_sum (fun k _ => hBD0 k) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left hBK0)
    have hGi : (fun z => (S⁻¹ • Gr (Ψ z)) i) =ᶠ[𝓝 x]
        fun z => S⁻¹ * shellRep uP g τ (Ψ z) i := by
      filter_upwards [hWo.mem_nhds hx] with z hz
      rw [hGrτ _ ((hΨmem z).2 hz)]
      rfl
    have hchain := ((hdiff.hasFDerivAt.comp x
      (((hasFDerivAt_id x).sub_const c).const_smul S⁻¹ :
        HasFDerivAt Ψ (S⁻¹ • ContinuousLinearMap.id ℝ (Vec d)) x)).const_mul S⁻¹)
    have hfull := hchain.congr_of_eventuallyEq hGi
    refine ⟨?_, hfull.differentiableAt, fun j => ?_⟩
    · obtain ⟨η, h1, h2, h3, h4⟩ := hweight _ hK.continuous hKs BK hBK hBKB (S ^ d)⁻¹
      refine ⟨η, h1, h2, ?_, ?_⟩
      · rw [abs_of_nonneg (inv_nonneg.2 (pow_nonneg hS.le _)), inv_mul_cancel₀ hSd, one_mul] at h3
        exact h3
      · rw [h4, inv_mul_cancel₀ hSd, one_mul, ← hval, ← hGrτ _ hx₀]
        rfl
    · obtain ⟨η, h1, h2, h3, h4⟩ := hweight _ (contDiff_derivKernel j).continuous
        (fun _ h => derivKernel_eq_zero j h) (BD j) (hBD j) (hBDB j) (-((S ^ d)⁻¹ * t⁻¹))
      refine ⟨η, h1, h2, ?_, ?_⟩
      · have hpow : t ^ (-1 - (d : ℝ) / 2) = t⁻¹ * t ^ (-(d : ℝ) / 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht]
          congr 1
          ring
        have hlam : |-((S ^ d)⁻¹ * t⁻¹)| * S ^ d = t⁻¹ := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg hS.le _))
            (inv_nonneg.2 ht.le))]
          field_simp
        rw [hlam] at h3
        refine h3.trans_eq ?_
        rw [hpow]
        ring
      · rw [hfull.fderiv, h4]
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          map_smul, smul_eq_mul]
        rw [hder j, hτ]
        field_simp

end AnomalousScaling.Prelim.ShellLocal
