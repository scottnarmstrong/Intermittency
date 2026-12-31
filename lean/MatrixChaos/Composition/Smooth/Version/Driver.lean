module

public import MatrixChaos.Composition.Smooth.Moments.Driver
public import MatrixChaos.Composition.Instance.Driver
import MatrixChaos.Composition.Instance.Covariance
import MatrixChaos.Composition.Instance.Moments
import MatrixChaos.Composition.Smooth.Moments.Faa

/-! # The composition noise is a `IsFlowDriverK k` for every `k`

The coordinates of the jets of an increment `W_{u'} - W_u` are centred Gaussian variables, whose
moments are diffusive of every order (`IsCompNoise.increment_moment_le`). With the centring of the
jets, `-W` is a `C^{k+2}` flow driver of order `k` (`sections/07-pf-composition.tex:3`, Kun86 Cor
2.4.5).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The jets of every temporal increment are centred. -/
theorem IsCompNoise.integral_iteratedFDeriv_increment_eq_zero (hW : IsCompNoise P W Q)
    (u u' : ℝ≥0) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x ∂P = 0 := by
  by_cases hint : Integrable (fun ω => iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x) P
  swap
  · exact integral_undef hint
  have hco (a : Fin n → Fin d) : Integrable (fun ω =>
      iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x (basisTuple a)) P :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (basisTuple a)).integrable_comp hint
  have hbasis (a : Fin n → Fin d) : (∫ ω, iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x
      (basisTuple a) ∂P) = 0 := by
    ext i
    change EuclideanSpace.proj i (∫ ω, iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x
      (basisTuple a) ∂P) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) (hco a)]
    have hcomp (ω : Ω) : EuclideanSpace.proj i (iteratedFDeriv ℝ n
        (fun z => W u' ω z - W u ω z) x (basisTuple a)) =
        iteratedFDeriv ℝ n (fun z => (W u' ω z - W u ω z) i) x (basisTuple a) := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).iteratedFDeriv_comp_left
        (f := fun z => W u' ω z - W u ω z) (x := x) (i := n)
        (((hW.smooth u' ω).sub (hW.smooth u ω)).contDiffAt) (by simp)
      exact (congrArg (fun L => L (basisTuple a)) h).symm
    simp only [hcomp]
    exact (hW.gaussian_iteratedFDeriv_increment u u' n i x (basisTuple a)).2
  have hb (a : Fin n → Fin d) : (∫ ω, iteratedFDeriv ℝ n (fun z => W u' ω z - W u ω z) x ∂P)
      (basisTuple a) = 0 := by
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) (basisTuple a)).integral_comp_comm hint
    simp only [ContinuousMultilinearMap.apply_apply] at h
    rw [← h]
    exact hbasis a
  refine ContinuousMultilinearMap.ext fun w => ?_
  rw [flowJet_expand]
  simp [hb]

/-- The negative of the composition noise is a flow driver of every order `k`. -/
theorem IsCompNoise.isFlowDriverK_forward (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (k : ℕ) (s Λ : ℝ≥0) :
    IsFlowDriverK k P (compSigma P W s) s Λ (fun u ω y => -W u ω y) := by
  have hN (u u' : ℝ≥0) (ω : Ω) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ n (fun y => -W u' ω y - -W u ω y) x =
        -iteratedFDeriv ℝ n (fun y => W u' ω y - W u ω y) x := by
    rw [show (fun y => -W u' ω y - -W u ω y) = fun y => -(W u' ω y - W u ω y) from
      funext fun y => by abel]
    exact iteratedFDeriv_neg_apply
  have hmom : ∀ q : ℕ, ∃ C : ℝ, ∀ n ≤ k + 2, ∀ u u' x, s ≤ u → u ≤ u' → u' ≤ Λ →
      Integrable (fun ω => ‖iteratedFDeriv ℝ n (fun y => -W u' ω y - -W u ω y) x‖ ^ q) P ∧
      ∫ ω, ‖iteratedFDeriv ℝ n (fun y => -W u' ω y - -W u ω y) x‖ ^ q ∂P ≤
        C * ((u' - u : ℝ≥0) : ℝ) ^ ((q : ℝ) / 2) := fun q => by
    obtain ⟨C, hC⟩ := hW.increment_moment_le hQ Λ q (k + 2)
    exact ⟨C, fun n hn u u' x _ huu' hu' => by
      simpa only [hN, norm_neg] using hC n hn huu' hu' x⟩
  refine ⟨hW.isFlowDriver_forward hd hQ s Λ, fun u ω => ((hW.smooth u ω).of_le (by simp)).neg,
    hmom, fun n _ u u' x _ _ _ => ?_⟩
  rw [integral_congr_ae (.of_forall fun ω => hN u u' ω n x), integral_neg,
    hW.integral_iteratedFDeriv_increment_eq_zero, neg_zero]

end MatrixChaos
