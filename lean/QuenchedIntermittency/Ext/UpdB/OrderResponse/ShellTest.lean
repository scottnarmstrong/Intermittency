module

public import AnomalousScaling.Fresh.Shell.Concentration
public import AnomalousScaling.Prelim.Shell.Solution

/-! # Concentration of the shell against a Dirichlet test gradient -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.SubGaussian
open scoped ENNReal InnerProductSpace

namespace QuenchedIntermittency

variable {d : ℕ} [NeZero d]

/-- With a unit direction, the shell concentration scale of a weak forcing
pairing is controlled by the (L^2) norm of the test gradient. -/
theorem qordShellTest :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (k : ℤ) (ξ : Vec d), vecNorm ξ = 1 →
      ∀ {U : Set (Vec d)}, MeasurableSet U → Bornology.IsBounded U →
      ∀ v : H1Function U,
      let Y := fun ω : ℤ → ShellField d ↦ ∫ z in U, vecDot (matVecMul (ω k z) ξ) (v.grad z)
      Measurable Y ∧ psi2Norm Y M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (γ * (k : ℝ)) * (3 : ℝ) ^ ((k : ℝ) * d / 2) *
          ‖v.gradToHilbertVectorL2‖) := by
  obtain ⟨C, hC, hpair⟩ := Fresh.exists_psi2Norm_shellPairing_le d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM k ξ hξ U hU hUb v Y
  let χ (i j : Fin d) : Vec d → ℝ := U.indicator (fun z ↦ ξ j * v.grad z i)
  have hχ (i j : Fin d) : MemLp (χ i j) 2 volume :=
    (memLp_indicator_iff_restrict hU).2 ((v.gradMemL2 i).const_mul _)
  have hzero (i j : Fin d) (z : Vec d) (hz : z ∉ U) : χ i j z = 0 :=
    Set.indicator_of_notMem hz _
  have hY : Y = fun ω ↦ Fresh.shellPairing χ (ω k) := by
    funext ω
    dsimp only [Y]
    rw [Fresh.shellPairing, ← integral_indicator hU]
    apply congrArg (fun f : Vec d → ℝ ↦ ∫ z, f z)
    funext z
    by_cases hz : z ∈ U
    · simp only [Set.indicator_of_mem hz, χ, vecDot, matVecMul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [Set.indicator_of_notMem hz, hzero _ _ _ hz, zero_mul, Finset.sum_const_zero]
  have hnorm :
      (∑ i, ∑ j, ∫ z, χ i j z ^ 2) = ‖v.gradToHilbertVectorL2‖ ^ 2 := by
    have hχsq (i j : Fin d) :
        (∫ z, χ i j z ^ 2) = (∫ z in U, (v.grad z i) ^ 2) * ξ j ^ 2 := by
      have he : (fun z ↦ χ i j z ^ 2) = U.indicator (fun z ↦ (v.grad z i) ^ 2 * ξ j ^ 2) := by
        funext z
        by_cases hz : z ∈ U
        · simp only [χ, Set.indicator_of_mem hz, mul_pow, mul_comm]
        · simp only [hzero i j z hz, zero_pow (by decide : 2 ≠ 0), Set.indicator_of_notMem hz]
      rw [he, integral_indicator hU, integral_mul_const]
    have hξsq : (∑ j, ξ j ^ 2) = 1 := by
      rw [show (∑ j, ξ j ^ 2) = vecNormSq ξ from by simp [vecNormSq, vecDot, pow_two],
        ← vecNorm_sq_eq_vecNormSq, hξ, one_pow]
    simp_rw [hχsq, ← Finset.mul_sum, hξsq, mul_one]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← integral_finsetSum Finset.univ (fun i _ ↦ (v.gradMemL2 i).integrable_sq)]
    apply integral_congr_ae
    filter_upwards [v.coeFn_gradToHilbertVectorL2] with z hz
    rw [hz, HilbertVec.inner_def]
    simp only [hilbertifyVecField, vecDot, pow_two]
  rw [hY]
  refine ⟨(Fresh.measurable_shellPairing hχ).comp (measurable_pi_apply k), ?_⟩
  have hb := hpair M γ cstar hM k χ hχ U hUb hzero
  rwa [hnorm, Real.sqrt_sq (norm_nonneg _)] at hb

end QuenchedIntermittency
