module

public import AnomalousScaling.Frozen.Defs.solutionZeroTrace
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Prelim.Compare.Flux
public import SpontaneousStochasticity.Newton.NewtonianField
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.Ellipticity
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import Mathlib.LinearAlgebra.Pi
import AnomalousScaling.Weighted.Basic.Homogeneity
import SpontaneousStochasticity.Classical.CubeGeometry
import SpontaneousStochasticity.Resolvent.Killed.FluxTests

/-! # The adjoint Dirichlet solution driven by a bounded scalar load -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open DivergenceFormProcess.Form
open SpontaneousStochasticity SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The AZ unit cube is the SS open cube of side one. -/
theorem ivpre_cube_eq_openCube : cube (0 : Vec d) 0 = openCube 0 1 := by
  rw [Classical.openCube_eq_supBall 0 (by norm_num : (0 : ℝ) < 1)]
  ext x
  simpa only [Metric.mem_ball, dist_eq_norm, sub_zero, zpow_zero, one_mul] using
    (mem_cube_iff_norm_sub_lt (c := (0 : Vec d)) (y := x) (l := 0))

/-- The Newtonian divergence lift of a bounded load on the unit cube is square integrable. -/
theorem ivpre_newton_memL2 (hd : 2 ≤ d) {g : Vec d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    MemVectorL2 (cube (0 : Vec d) 0) (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) := by
  rw [ivpre_cube_eq_openCube] at hg ⊢
  let : IsFiniteMeasure (volume.restrict (openCube (0 : Vec d) 1)) :=
    isFiniteMeasure_restrict.2 (by rw [Classical.volume_openCube_side 0 one_pos]; simp)
  obtain ⟨C, -, h⟩ := newtonian_field d hd
  have H := h 0 0 g
  simp only [zpow_zero] at H
  exact ((H hg).2.1.mono_exponent le_top).continuousLinearMap_comp
    (HilbertVec.continuousLinearEquivVec d).toContinuousLinearMap

/-- The Newtonian lift of a bounded load has divergence the load, tested against `H¹₀`. -/
theorem ivpre_newton_test (hd : 2 ≤ d) {g : Vec d → ℝ}
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (φ : H10Function (cube (0 : Vec d) 0)) :
    (∫ x in cube (0 : Vec d) 0, vecDot (WithLp.ofLp (newtonField 0 1 g x)) (φ.toH1Function.grad x)) =
      -(∫ x in cube (0 : Vec d) 0, g x * φ.toH1Function.toFun x) := by
  let D := cube (0 : Vec d) 0
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2
    ((cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top).ne
  have hL2 := ivpre_newton_memL2 hd hg
  have hdiv := newton_field_weak_divergence (d := d) (by omega : 0 < d)
    (by norm_num : (0 : ℝ) < 1) (z := (0 : Vec d)) (b := g)
  have hg' : MemLp g ⊤ (volume.restrict (openCube (0 : Vec d) 1)) := ivpre_cube_eq_openCube ▸ hg
  have ht := Resolvent.killed_flux_weak_of_smooth (fun j ↦ hL2.eval j)
    ((hg.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).neg) (by
      intro ψ hs hc hsub
      have h := hdiv hg' (φ := ψ) (hs.of_le (by simp)) hc (ivpre_cube_eq_openCube ▸ hsub)
      rw [← ivpre_cube_eq_openCube] at h
      simpa only [Pi.neg_apply, neg_mul, integral_neg] using
        (show (∫ x in D, vecDot (WithLp.ofLp (newtonField 0 1 g x)) (euclideanGradient ψ x))
              = -(∫ x in D, g x * ψ x) by
          refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans h
          let F : Vec d := WithLp.ofLp (newtonField 0 1 g x)
          change vecDot F (euclideanGradient ψ x) = fderiv ℝ ψ x F
          conv_rhs => rw [← LinearMap.sum_single_apply (φ := fun _ : Fin d ↦ ℝ) F, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change F i • fderiv ℝ ψ x (basisVec i) = _
            rw [← map_smul]
            congr 1
            ext j
            simp [basisVec, Pi.single_apply, mul_ite])) φ
  simpa only [Pi.neg_apply, neg_mul, integral_neg] using ht

/-- The adjoint zero-trace solution with scalar load `g`, represented using its Newtonian
divergence lift and AZ's Dirichlet solution operator. -/
@[expose] noncomputable def ivpre_adj [NeZero d] (hd : 2 ≤ d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (g : Vec d → ℝ)
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    ZeroTraceSobolev (cube (0 : Vec d) 0) :=
  solutionZeroTrace (cube 0 0) (cube_isDomain 0 0)
    (adjointCoeffField (coeffField ν.1 0 ω).toFun)
    (compare_isUniformlyElliptic_adjoint
      (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1))
    0 (toVectorL2 (ivpre_newton_memL2 hd hg))

/-- The adjoint solution's weak equation tested against any zero-trace Sobolev function. -/
theorem ivpre_adj_weak [NeZero d] (hd : 2 ≤ d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (g : Vec d → ℝ)
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))) :
    let D := cube (0 : Vec d) 0
    ∃ v : H10Function D, ZeroTraceSobolev.ofH10Function v = ivpre_adj hd ν ω g hg ∧
      ∀ φ : H10Function D,
        (∫ x in D, vecDot (matVecMul (adjointCoeffField (coeffField ν.1 0 ω).toFun x)
          (v.toH1Function.grad x)) (φ.toH1Function.grad x)) =
        ∫ x in D, g x * φ.toH1Function.toFun x := by
  intro D
  have hD : IsOpenBoundedConvexDomain D := by
    change IsOpenBoundedConvexDomain (cube (0 : Vec d) 0)
    rw [← compare_rotCube_one]
    exact isOpenBoundedConvexDomain_rotCube (one_mem _) 0 0
  let a := adjointCoeffField (coeffField ν.1 0 ω).toFun
  have ha := compare_isUniformlyElliptic_adjoint
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
  let G := fun x ↦ WithLp.ofLp (newtonField (0 : Vec d) 1 g x)
  let G₂ := toVectorL2 (ivpre_newton_memL2 hd hg)
  let w := ivpre_adj hd ν ω g hg
  have hw : IsWeakSolution D a 0 G₂ w := (eq_solution_iff D (cube_isDomain 0 0) a ha 0 G₂ w).1 rfl
  obtain ⟨v, hval, hgrad⟩ := ZeroTraceSobolev.exists_h10Function hD w
  have hrep : ZeroTraceSobolev.ofH10Function v = w := by
    exact ZeroTraceSobolev.ext hval hgrad
  refine ⟨v, hrep, fun φ ↦ ?_⟩
  have hc (z : H10Function D) :
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function z))
        =ᵐ[volume.restrict D] z.toH1Function.grad := by
    rw [ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 z.toH1Function.gradToHilbertVectorL2,
      z.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hx'
    rw [hx, hx']
    rfl
  rw [← hrep] at hw
  have he := hw (ZeroTraceSobolev.ofH10Function φ)
  have hG : G₂ =ᵐ[volume.restrict D] G := (ivpre_newton_memL2 hd hg).coeFn_toLp
  calc
    _ = _ := integral_congr_ae (by
      filter_upwards [hc v, hc φ] with x hx hy
      rw [zero_add, hx, hy])
    _ = _ := he
    _ = -(∫ x in D, vecDot (G x) (φ.toH1Function.grad x)) := by
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hG, hc φ] with x hx hy
      rw [hx, hy]
    _ = _ := by rw [ivpre_newton_test hd hg φ, neg_neg]

/-- Testing the adjoint solution against itself gives the energy bound in Lemma 7.1(iii). -/
theorem ivpre_adjointEnergy [NeZero d] (hd : 2 ≤ d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (g : Vec d → ℝ)
    (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)))
    (hg₁ : lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1) :
    let D := cube (0 : Vec d) 0
    let w := ivpre_adj hd ν ω g hg
    let p := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
    IntegrableOn (fun x ↦ vecNormSq (p x)) D ∧
      ENNReal.ofReal (ν.1 * (∫ x in D, vecNormSq (p x))) ≤
        eLpNorm (ZeroTraceSobolev.toL2 w) ⊤ (volume.restrict D) := by
  intro D w p
  obtain ⟨v, hrep, hweak⟩ := ivpre_adj_weak hd ν ω g hg
  change ZeroTraceSobolev.ofH10Function v = w at hrep
  have hp : p =ᵐ[volume.restrict D] v.toH1Function.grad := by
    change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) =ᵐ[_] _
    rw [← hrep, ZeroTraceSobolev.gradient_ofH10Function]
    filter_upwards [coeFn_hilbertVectorL2ToVectorL2 v.toH1Function.gradToHilbertVectorL2,
      v.toH1Function.coeFn_gradToHilbertVectorL2] with x hx hy
    rw [hx, hy]
    rfl
  refine ⟨(integrableOn_vecNormSq_h1Grad v.toH1Function).congr (hp.symm.mono fun _ hx ↦ congrArg vecNormSq hx), ?_⟩
  have hv : ZeroTraceSobolev.toL2 w =ᵐ[volume.restrict D] v.toH1Function.toFun := by
    rw [← hrep, ZeroTraceSobolev.toL2_ofH10Function]
    exact v.toH1Function.coeFn_toScalarL2
  rw [eLpNorm_congr_ae hv]
  let T := eLpNorm v.toH1Function.toFun ⊤ (volume.restrict D)
  change _ ≤ T
  by_cases hT : T = ⊤
  · rw [hT]
    exact le_top
  have hvTop : MemLp v.toH1Function.toFun ⊤ (volume.restrict D) := by
    change T < ⊤
    exact lt_of_le_of_ne le_top hT
  have hs (x : Vec d) : symmPart (adjointCoeffField (coeffField ν.1 0 ω).toFun x) =
      ν.1 • (1 : Mat d) := by
    rw [← FirstOrder.osa_symmPart_coeffField ν.1 0 ω x]
    ext i j
    simp [symmPart, adjointCoeffField, matTranspose, add_comm]
  have henergy : ν.1 * (∫ x in D, vecNormSq (p x)) = ∫ x in D, g x * v.toH1Function.toFun x := by
    rw [← hweak v, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hp] with x hx
    rw [hx, vecDot_comm, ← vecDot_matVecMul_symmPart, hs,
      show matVecMul (ν.1 • (1 : Mat d)) (v.toH1Function.grad x) = ν.1 • v.toH1Function.grad x
        from (Matrix.smul_mulVec _ _ _).trans (by rw [Matrix.one_mulVec]), vecDot_comm,
      vecDot_smul_left]
    rfl
  have hgabs : ∀ᵐ x ∂volume.restrict D, |g x| ≤ 1 := by
    have hgT : eLpNormEssSup g (volume.restrict D) < ⊤ := by
      rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact hg.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict D) (f := g)] with x hx
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hg.aestronglyMeasurable] at hg₁
    exact (by simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hgT.ne hx : |g x| ≤ _).trans hg₁
  have hvabs : ∀ᵐ x ∂volume.restrict D, |v.toH1Function.toFun x| ≤ T.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict D) (f := v.toH1Function.toFun)] with x hx
    rw [← eLpNorm_exponent_top hvTop.aestronglyMeasurable] at hx
    simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hT hx
  have hvol : (volume D).toReal = 1 := by
    change (volume (cube (0 : Vec d) 0)).toReal = 1
    rw [← compare_rotCube_one, volume_toReal_rotCube (one_mem _)]
    simp
  have hi : IntegrableOn (fun x ↦ g x * v.toH1Function.toFun x) D := by
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2
      ((cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top).ne
    exact (hg.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)).integrable_mul
      v.toH1Function.memL2
  have hconst : Integrable (fun _ : Vec d ↦ T.toReal) (volume.restrict D) := by
    let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2
      ((cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top).ne
    exact integrable_const _
  have hb : (∫ x in D, g x * v.toH1Function.toFun x) ≤ T.toReal := by
    calc
      _ ≤ ∫ _ in D, T.toReal := by
        apply integral_mono_ae hi hconst
        filter_upwards [hgabs, hvabs] with x hx hy
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hx |>.trans hy
      _ = T.toReal := by rw [setIntegral_const, Measure.real, hvol, smul_eq_mul, one_mul]
  rw [henergy, ← ENNReal.ofReal_toReal hT]
  exact ENNReal.ofReal_le_ofReal hb

end IntermittentField
