module

public import IntermittentField.Inviscid.PreB.Affine
public import AnomalousScaling.Exports.ABKTheoremBP3
public import IntermittentField.Frozen.Defs.gradMatrix
import AnomalousScaling.Prelim.HomogDet.Transport

/-! # The finite-cutoff energy of the affine problem from ABK Theorem B

ABK26 Theorem B (energy clause, `L = m = 0`) for zero forcing and the datum `ℓ_e`, for which the
homogenized solution is `ℓ_e` itself: with `A_ν := ∫_D (J^ν_0)ᵗ J^ν_0`, almost surely
`|ν A_ν[e,e] - σ̄M| ≤ 𝓔 σ̄M` (07:284). Together with the comparison of `σ̄M` with `σ̄` and the first
moment of `𝓔`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem ivpropB_affine_const {σ : ℝ} {h : H1Function (openCubeSet (originCube d 0))}
    {ξ : Vec d} (hg : ∀ x, h.grad x = ξ) :
    IsDirichletSolutionOn (fun _ ↦ σ • (1 : Mat d)) (originCube d 0) h h 0 := by
  refine ⟨⟨0, fun x ↦ (add_zero _).symm, fun x ↦ (add_zero _).symm⟩, fun φ ↦ ?_⟩
  have := Algsuperdiff.Section4.Provider.ExcessDecay.isWeaklyHarmonicOn_of_grad_const hg φ
  have hm : matVecMul (σ • (1 : Mat d)) ξ = σ • ξ := funext fun i ↦ by
    simp [matVecMul, Matrix.one_apply]
  simp only [hg, hm, Pi.zero_apply, vecDot, Pi.smul_apply, smul_eq_mul, zero_mul,
    Finset.sum_const_zero, integral_zero, neg_zero, mul_assoc, ← Finset.mul_sum] at this ⊢
  rw [integral_const_mul, this, mul_zero]

/-- **Theorem B at `L = m = 0` for the affine problem.** There are constants `γ₀, C, C'` and, for
every model `M` with `γ ≤ γ₀`, a scalar `σM > 0` which is `C'√γ|log γ|`-close to `σ̄(M, 0)`, and a
random error `𝓔` with `E 𝓔 ≤ C(1+√|log γ|)√γ|log γ|³` when `Cγ|log γ| ≤ 1`, such that almost surely
`|ν ∫_D (JᵗJ)_{aa} - σM| ≤ 𝓔 σM` for every `a`. -/
theorem ivpropB_pathwise (d : ℕ) [NeZero d] (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ C C' : ℝ, 0 < γ₀ ∧ 0 < C ∧ 0 < C' ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar →
      M.gamma ≤ γ₀ → ∃ σM : ℝ, 0 < σM ∧
        |σM - sigmaBar M 0| ≤ C' * Real.sqrt M.gamma * |Real.log M.gamma| * (σM + sigmaBar M 0) ∧
        ∃ EB : Cutoff.CutoffSample d → ℝ, (∀ ω, 0 ≤ EB ω) ∧ Measurable EB ∧
          (1 ≤ |Real.log M.gamma| → C * M.gamma * |Real.log M.gamma| ≤ 1 →
            ∫⁻ ω, ENNReal.ofReal (EB ω) ∂(Cutoff.cutoffSampleLaw M).toMeasure ≤
              ENNReal.ofReal (C * (1 + Real.sqrt |Real.log M.gamma|) * Real.sqrt M.gamma *
                |Real.log M.gamma| ^ (3 : ℕ))) ∧
          ∀ᵐ ω ∂(Cutoff.cutoffSampleLaw M).toMeasure, ∀ a : Fin d,
            |M.nu * (∫ x in cube 0 0,
                ((gradMatrix M.nu_pos 0 ω.1 x).transpose * gradMatrix M.nu_pos 0 ω.1 x) a a) - σM| ≤
              EB ω * σM := by
  obtain ⟨γB, CB, hγB, hCB, hB⟩ := Algsuperdiff.Frozen.Section4.generator_renormalization d cstar hc
  obtain ⟨γS, Cind, hγS, hCind, hS⟩ :=
    Algsuperdiff.Section5.Support.generatorSigmaBar_close_to_sigmaBar_of_approx d cstar hc
  refine ⟨min γB γS, CB, max CB (Cind * (cstar⁻¹) ^ 2), lt_min hγB hγS, hCB,
    lt_max_of_lt_left hCB, fun M hM hγ ↦ ?_⟩
  obtain ⟨σM, hσ, happ, EB, hEB0, hEBm, hmom, hae⟩ :=
    hB M hM (hγ.trans (min_le_left _ _)) 0
  have hγpos : 0 < M.gamma := M.shellPrefix.gamma_pos
  refine ⟨σM, hσ, ?_, EB, hEB0, hEBm, fun hlog hsmall ↦ ?_, ?_⟩
  · have := hS M hM (hγ.trans (min_le_right _ _)) 0 CB σM hCB hσ happ
    exact this
  · have h1 := hmom 1 le_rfl (by
      rw [← mul_inv, ← mul_inv, one_le_inv₀ (by positivity)]
      exact hsmall)
    simpa only [ENNReal.rpow_one, Real.sqrt_one] using h1
  · filter_upwards [hae] with ω hω a
    have hω0 := hω 0 le_rfl
    obtain ⟨u, h, hsol, -, hξ, hclass, -, hgrad⟩ :=
      ivpre_affineDirichlet ⟨M.nu, M.nu_pos⟩ ω.1 (Pi.single a 1)
    have hsol' : IsDirichletSolutionOn (Cutoff.coefficientCutoff M.nu 0 ω).toCoeffField
        (originCube d 0) u h 0 := by
      have ha : (coeffField M.nu 0 ω.1).toFun = (Cutoff.coefficientCutoff M.nu 0 ω).toCoeffField := by
        unfold coeffField
        rw [dite_eq_left ω.2]
        rfl
      exact ha ▸ hsol
    have hn1 : vecNormSq (Pi.single a 1 : Vec d) = 1 := by
      simp [vecNormSq, vecDot, Pi.single_apply]
    have hn2 : Book.Ch02.vecNorm (Pi.single a 1 : Vec d) = 1 := by
      have := Book.Ch02.vecNorm_sq_eq_vecNormSq (Pi.single a 1 : Vec d)
      rw [hn1] at this
      exact (pow_eq_one_iff_of_nonneg (Book.Ch02.vecNorm_nonneg _) two_ne_zero).1 this
    have h2 := (hω0 u h h 0 0 0 1 hsol' (ivpropB_affine_const hξ)
      (holderSeminormBoundOn_zero _ _ le_rfl)
      (fun y _ z _ ↦ by rw [hξ, hξ]; simp) (fun x _ ↦ by
        rw [hξ]
        exact (HilbertVec.norm_le_norm_ofVec _).trans hn2.le) hclass).2
    have hvol : volume (openCubeSet (originCube d 0)) = 1 := by simp
    have hcu := cube_zero_eq (d := d) 0
    have hA : volumeAverage (openCubeSet (originCube d 0)) (fun y ↦ M.nu * vecNormSq (u.grad y)) =
        M.nu * ∫ x in cube 0 0,
          ((gradMatrix M.nu_pos 0 ω.1 x).transpose * gradMatrix M.nu_pos 0 ω.1 x) a a := by
      rw [volumeAverage, hvol, integral_const_mul, ENNReal.toReal_one, inv_one, one_mul]
      congr 1
      refine (integral_congr_ae (hgrad.mono fun x hx ↦ by rw [hx])).trans ?_
      refine (setIntegral_congr_set (Filter.EventuallyEq.of_eq hcu.symm)).trans ?_
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [Matrix.mul_apply, gradMatrix, vecNormSq, vecDot]
    have hB : volumeAverage (openCubeSet (originCube d 0)) (fun y ↦ σM * vecNormSq (h.grad y)) =
        σM := by
      simp [volumeAverage, hvol, hξ, hn1, measureReal_def]
    rw [hA, hB] at h2
    simpa only [Int.cast_zero, zero_div, Real.rpow_zero, mul_zero, zero_add, mul_one,
      hn2, add_zero, mul_pow, Real.sq_sqrt hσ.le, one_pow, one_mul, mul_comm σM] using h2

end IntermittentField
