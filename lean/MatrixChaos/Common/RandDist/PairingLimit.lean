module

public import MatrixChaos.Common.RandDist.Test
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.matPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.Sobolev.Basic.Test
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! Local Sobolev bounds and mean-square convergence for matrix distribution pairings. -/

public section

open MeasureTheory Matrix Filter
open scoped ENNReal Topology

namespace MatrixChaos.RandDist

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A cutoff equal to one on the support of the test suffices to bound the pairing error. -/
theorem enorm_funPairing_sub_matPairing_le_sobolev {n : ℕ}
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hΦ : ∀ i j, tsupport (Φ i j) ⊆ RandDist.supportBall d n) (s : ℝ)
    (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (m : Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤) :
    ‖funPairing (testMatrix Φ) F - matPairing Φ m‖ₑ ≤ sobolevNormSq s Φ ^ (1 / 2 : ℝ) *
      sobolevNegNorm s (fun Ψ => funPairing (testMatrix (testSmul (RandDist.cutoff d n) Ψ)) F -
        matPairing (testSmul (RandDist.cutoff d n) Ψ) m) := by
  let χ := RandDist.cutoff d n
  let L (Ψ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :=
    funPairing (testMatrix (testSmul χ Ψ)) F - matPairing (testSmul χ Ψ) m
  have hhom (c : ℝ) (Ψ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
      L (c • Ψ) = c * L Ψ := by
    simp only [L, RandDist.testSmul_smul, RandDist.matPairing_smul, mul_sub]
    congr 1
    unfold funPairing
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [frob_eq_sum_entries, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  simpa only [L, χ, RandDist.testSmul_cutoff_eq n Φ hΦ] using
    (enorm_le_sobolevNegNorm (s := s) hhom Φ)

/-- Mean-square local Sobolev convergence implies convergence in the (L^2) seminorm
against each matrix test function. -/
theorem tendsto_eLpNorm_funPairing_sub_matPairing_of_sobolev {ι : Type*} {l : Filter ι}
    {F : ι → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ t, Measurable (Function.uncurry (F t)))
    {M : Ω → Distribution (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
      (Matrix (Fin d) (Fin d) ℝ) ⊤} (hM : IsRandomDistribution M) {s₀ : ℝ}
    (hconv : ∀ (χ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
      (s : ℝ), s₀ < s → Tendsto (fun t => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
          funPairing (testMatrix (testSmul χ Φ)) (F t ω) - matPairing (testSmul χ Φ) (M ω))
            ^ 2 ∂P) l (𝓝 0))
    (Φ : Fin d → Fin d →
      TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤) :
    Tendsto (fun t => eLpNorm
      (fun ω => funPairing (testMatrix Φ) (F t ω) - matPairing Φ (M ω)) 2 P) l (𝓝 0) := by
  obtain ⟨n, hn⟩ := RandDist.matrix_test_supportBall Φ
  let χ := RandDist.cutoff d n
  let s := s₀ + 1
  have hsq : Tendsto (fun t => ∫⁻ ω, ‖funPairing (testMatrix Φ) (F t ω) -
      matPairing Φ (M ω)‖ₑ ^ 2 ∂P) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (hconv χ s (lt_add_one _))
      (Or.inr (sobolevNormSq_lt_top s Φ).ne)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun t => ?_
    rw [← lintegral_const_mul' _ _ (sobolevNormSq_lt_top s Φ).ne]
    refine lintegral_mono fun ω => (pow_le_pow_left'
      (enorm_funPairing_sub_matPairing_le_sobolev Φ hn s (F t ω) (M ω)) 2).trans_eq ?_
    dsimp only [χ]
    rw [mul_pow, ← ENNReal.rpow_mul_natCast]
    norm_num
  have h := hsq.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
  refine h.congr fun t => ?_
  have hm : AEStronglyMeasurable (fun ω => funPairing (testMatrix Φ) (F t ω) -
      matPairing Φ (M ω)) P :=
    ((RandDist.measurable_funPairing (hF t) Φ).sub (hM Φ)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  norm_num

end MatrixChaos.RandDist
