module

public import IntermittentField.Inviscid.PreA.Dirichlet
public import IntermittentField.Inviscid.PreA.AdjointField
public import IntermittentField.Inviscid.PreA.NewtonHolder
public import IntermittentField.Inviscid.PreA.Poisson
public import IntermittentField.Inviscid.PreA.EMoment
public import SpontaneousStochasticity.Frozen.Defs.OpenCube
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Pullback.Field

/-! # The sup bound for the adjoint solution (Lemma 7.1(iii), first estimate) -/

public section

open MeasureTheory AnomalousScaling Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section5.Support DivergenceFormProcess.Form SpontaneousStochasticity
open SpontaneousStochasticity.Newton
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The unit cubes of AZ and of ABK coincide. -/
theorem ivpre_cube_eq_cubeSetAt : cube (0 : Vec d) 0 = cubeSetAt 0 0 :=
  (cube_zero_eq 0).trans (cubeSetAt_zero_eq_openCubeSet 0).symm

/-- A weak solution on a cube equal to the ABK cube is an ABK Dirichlet solution. -/
theorem ivpre_isDirichletSolutionAt {U : Set (Vec d)} (e : U = cubeSetAt 0 0) {a : CoeffField d}
    {G : Vec d → Vec d} (v : H10Function U) (h : IsDivFormWeakSolutionOn a U v.toH1Function G) :
    IsDirichletSolutionAt a 0 0 (castH10 e v).toH1Function G := by
  subst e
  exact ⟨⟨v, fun _ ↦ rfl, fun _ ↦ rfl⟩, h⟩

/-- The AZ and ABK half-Hölder seminorms of the Newtonian lift of a load bounded by one. -/
theorem ivpre_newton_holderSeminormOn (hd : 2 ≤ d) : ∃ K : ℝ, 0 < K ∧ ∀ g : Vec d → ℝ,
    MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0)) →
    lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
    holderSeminormOn (cubeSetAt (0 : Vec d) 0) (1 / 2) (fun x ↦ WithLp.ofLp (newtonField 0 1 g x))
      ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, h⟩ := ivpre_newton_holder hd
  replace h := h (1 / 2) (by norm_num) (by norm_num)
  set K : ℝ := C / (1 - 1 / 2)
  have hK : 0 < K := div_pos hC (by norm_num)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨K * d, by positivity, fun g hg hg1 ↦ ?_⟩
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun hxz ↦ ?_
  rw [← ivpre_cube_eq_cubeSetAt, ivpre_cube_eq_openCube] at hx hz
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).2 ?_)
  have h1 := h g hg hg1 x (subset_closure hx) z (subset_closure hz)
  have h2 : euclideanDist x z ≤ d * ‖x - z‖ := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_ofVec_le_mul_norm _
  have h3 : euclideanDist x z ^ (1 / 2 : ℝ) ≤ d * ‖x - z‖ ^ (1 / 2 : ℝ) :=
    calc _ ≤ ((d : ℝ) * ‖x - z‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (euclideanDist_nonneg _ _) h2 (by norm_num)
      _ = (d : ℝ) ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := Real.mul_rpow (by positivity) hpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
            (Real.rpow_one _)) (Real.rpow_nonneg hpos.le _)
  have h4 : ‖(fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) x - (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) z‖ ≤
      euclideanDist (WithLp.ofLp (newtonField 0 1 g x)) (WithLp.ofLp (newtonField 0 1 g z)) := by
    rw [euclideanDist, euclideanNorm_eq_norm_ofVec]
    exact HilbertVec.norm_le_norm_ofVec _
  calc _ ≤ _ := h4
    _ ≤ _ := h1
    _ ≤ K * (d * ‖x - z‖ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h3 hK.le
    _ = _ := by ring

/-- Lemma 7.1(iii), first bound: `σ̄₀ |v| ≤ 1/8 + C E_ν` almost everywhere, for the `H¹₀`
representative `v` of the adjoint solution. -/
theorem ivpre_adj_sup [NeZero d] (hd : 2 ≤ d) : ∃ K : ℝ, 0 < K ∧
    ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ivpre_E M ν ω ≠ ⊤ → ∀ (g : Vec d → ℝ) (hg : MemLp g ⊤ (volume.restrict (cube (0 : Vec d) 0))),
    lpNorm g ⊤ (volume.restrict (cube (0 : Vec d) 0)) ≤ 1 →
    ∃ v : H10Function (cube (0 : Vec d) 0),
      ZeroTraceSobolev.ofH10Function v = ivpre_adj hd ν ω g hg ∧
      IsDivFormWeakSolutionOn (adjointCoeffField (coeffField ν.1 0 ω).toFun) (cube (0 : Vec d) 0)
        v.toH1Function (fun x ↦ WithLp.ofLp (newtonField 0 1 g x)) ∧
      ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * |v.toH1Function.toFun x| ≤
          1 / 8 + K * (ivpre_E M ν ω).toReal := by
  obtain ⟨K, hK, hH⟩ := ivpre_newton_holderSeminormOn hd
  refine ⟨K, hK, fun M ν ω hω hE g hg hg1 ↦ ?_⟩
  let Mν : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
  let σ : ℝ := sigmaBar Mν 0
  have hσ : 0 < σ := (Annealed.sigmaBar Mν 0).2
  let G : Vec d → Vec d := fun x ↦ WithLp.ofLp (newtonField 0 1 g x)
  have ha := compare_isUniformlyElliptic_adjoint
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1)
  obtain ⟨v, hv, hvweak⟩ := ivpre_dirichlet hd hg ha
  obtain ⟨u, hu, huweak⟩ := ivpre_dirichlet hd hg (AnomalousScaling.const_isUniformlyElliptic hσ (cube (0 : Vec d) 0))
  refine ⟨v, hv, hvweak, ?_⟩
  -- the comparator is bounded by the Poisson barrier
  have hgabs : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), |g x| ≤ 1 := by
    have hT : eLpNormEssSup g (volume.restrict (cube (0 : Vec d) 0)) < ⊤ := by
      rw [← eLpNorm_exponent_top hg.aestronglyMeasurable]
      exact hg.eLpNorm_lt_top
    filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict (cube (0 : Vec d) 0)) (f := g)] with x hx
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hg.aestronglyMeasurable] at hg1
    exact (by simpa only [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hT.ne hx : |g x| ≤ _).trans hg1
  have hu1 : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), σ * |u.toH1Function.toFun x| ≤ 1 / 8 := by
    have P : ∀ U : Set (Vec d), U = openCube 0 1 → ∀ w : H10Function U,
        IsScalarForcedWeakSolution (fun _ => σ • (1 : Mat d)) U g w.toH1Function →
        (∀ᵐ x ∂volume.restrict U, |g x| ≤ 1) →
        ∀ᵐ x ∂volume.restrict U, σ * |w.toH1Function.toFun x| ≤ 1 / 8 := by
      intro U e
      subst e
      exact fun w hw hg ↦ ivpre_poisson_smul_abs_le hσ hw hg
    refine P _ ivpre_cube_eq_openCube u ⟨?_, fun φ ↦ ?_⟩ hgabs
    · let : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) 0)) := isFiniteMeasure_restrict.2
        ((cube_isDomain (0 : Vec d) 0).2.1.measure_lt_top).ne
      exact hg.mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
    · rw [huweak φ, ivpre_newton_test hd hg φ, neg_neg]
  have hcompare : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
      σ * |v.toH1Function.toFun x - u.toH1Function.toFun x| ≤ K * (ivpre_E M ν ω).toReal := by
    let ω' := Cutoff.negateCutoffSample ⟨ω, hω⟩
    have hEq : ivpre_E M ν ω = Algsuperdiff.Section5.Support.localizedError Mν 0 0 ω' :=
      Subtype.val_injective.extend_apply (Algsuperdiff.Section5.Support.localizedError Mν 0 0) _ ω'
    have hfield : adjointCoeffField (coeffField ν.1 0 ω).toFun =
        (Cutoff.coefficientCutoff Mν.nu 0 ω').toCoeffField :=
      funext (ivpre_adjointField ν.1 ω hω)
    have hvA := ivpre_isDirichletSolutionAt ivpre_cube_eq_cubeSetAt v (hfield ▸ hvweak)
    have hvB := ivpre_isDirichletSolutionAt ivpre_cube_eq_cubeSetAt u huweak
    have hG0 := hH g hg hg1
    have key := Algsuperdiff.Section5.Provider.eLpNorm_top_sub_le_localizedError Mν 0 0 ω'
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG0) hvA hvB
    simp only [Real.rpow_eq_pow, Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one,
      ENNReal.ofReal_one, castH10_toFun] at key
    rw [← hEq, ← ENNReal.ofReal_toReal hE] at key
    have hN : ENNReal.ofReal σ * eLpNorm (fun x ↦ v.toH1Function.toFun x - u.toH1Function.toFun x) ⊤
        (volume.restrict (cubeSetAt (0 : Vec d) 0)) ≤ ENNReal.ofReal ((ivpre_E M ν ω).toReal * K) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      exact key.trans (mul_le_mul_right hG0 _)
    rw [show volume.restrict (cube (0 : Vec d) 0) = volume.restrict (cubeSetAt (0 : Vec d) 0) from
      congrArg _ ivpre_cube_eq_cubeSetAt]
    filter_upwards [ae_le_eLpNormEssSup (μ := volume.restrict (cubeSetAt (0 : Vec d) 0))
      (f := fun x ↦ v.toH1Function.toFun x - u.toH1Function.toFun x)] with x hx
    have h := (mul_le_mul_right (hx.trans eLpNormEssSup_le_eLpNorm_top) (ENNReal.ofReal σ)).trans hN
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hσ.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hK.le)] at h
    linarith only [h]
  filter_upwards [hu1, hcompare] with x h1 h2
  have habs : |v.toH1Function.toFun x| ≤ |u.toH1Function.toFun x| +
      |v.toH1Function.toFun x - u.toH1Function.toFun x| := by
    have := abs_add_le (u.toH1Function.toFun x) (v.toH1Function.toFun x - u.toH1Function.toFun x)
    simpa using this
  show σ * |v.toH1Function.toFun x| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left habs hσ.le]

end IntermittentField
