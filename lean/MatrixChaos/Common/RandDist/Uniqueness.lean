module

public import MatrixChaos.Common.RandDist.Test
import MatrixChaos.Common.Sobolev.Basic.Test

/-! Almost-sure uniqueness of localized mean-square Sobolev limits. -/

public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem randDist_add_sq_bound (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  calc
    (a + b) ^ 2 ≤ (2 * max a b) ^ 2 :=
      pow_le_pow_left' (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)) 2
    _ ≤ 4 * (a ^ 2 + b ^ 2) := by
      rw [mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]
      apply mul_le_mul' le_rfl
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        exact le_add_self
      · rw [max_eq_left hba]
        exact le_self_add

open RandDist in
/-- Two localized mean-square Sobolev limits of a jointly measurable field coincide almost surely. -/
theorem ae_eq_of_tendsto_sobolevNegNorm {s : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hu : ∀ t, Measurable (Function.uncurry (u t)))
    {M M' : Ω → Distribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (Matrix (Fin d) (Fin d) ℝ) ⊤}
    (hM : IsRandomDistribution M) (hM' : IsRandomDistribution M')
    (h : ∀ χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Tendsto (fun t => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
        funPairing (testMatrix (testSmul χ Φ)) (u t ω) - matPairing (testSmul χ Φ) (M ω)) ^ 2 ∂P)
        l (𝓝 0))
    (h' : ∀ χ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤,
      Tendsto (fun t => ∫⁻ ω, sobolevNegNorm s (fun Φ =>
        funPairing (testMatrix (testSmul χ Φ)) (u t ω) - matPairing (testSmul χ Φ) (M' ω)) ^ 2 ∂P)
        l (𝓝 0)) :
    ∀ᵐ ω ∂P, M ω = M' ω := by
  obtain ⟨B, hB, hunit, hnorm⟩ := exists_countable_sobolev_tests (d := d) s
  let := hB.to_subtype
  have htest (n : ℕ) (Φ : B) : ∀ᵐ ω ∂P,
      matPairing (testSmul (cutoff d n) Φ.val) (M ω) =
        matPairing (testSmul (cutoff d n) Φ.val) (M' ω) := by
    let χ := cutoff d n
    let Ψ := testSmul χ Φ.val
    let F (t : ι) (ω : Ω) := funPairing (testMatrix Ψ) (u t ω)
    let A (ω : Ω) := matPairing Ψ (M ω)
    let A' (ω : Ω) := matPairing Ψ (M' ω)
    have hF (t : ι) : Measurable (F t) := measurable_funPairing (hu t) Ψ
    have hA : Measurable A := hM Ψ
    have hA' : Measurable A' := hM' Ψ
    have hb (t : ι) :
        (∫⁻ ω, ‖A ω - A' ω‖ₑ ^ 2 ∂P) ≤
          4 * ((∫⁻ ω, sobolevNegNorm s (fun Ξ =>
            funPairing (testMatrix (testSmul χ Ξ)) (u t ω) - matPairing (testSmul χ Ξ) (M ω)) ^ 2 ∂P) +
          (∫⁻ ω, sobolevNegNorm s (fun Ξ =>
            funPairing (testMatrix (testSmul χ Ξ)) (u t ω) - matPairing (testSmul χ Ξ) (M' ω)) ^ 2 ∂P)) := by
      have h₁ : Measurable (fun ω => ‖F t ω - A ω‖ₑ ^ 2) := ((hF t).sub hA).enorm.pow_const _
      have h₂ : Measurable (fun ω => ‖F t ω - A' ω‖ₑ ^ 2) := ((hF t).sub hA').enorm.pow_const _
      calc
        (∫⁻ ω, ‖A ω - A' ω‖ₑ ^ 2 ∂P) ≤
            ∫⁻ ω, 4 * (‖F t ω - A ω‖ₑ ^ 2 + ‖F t ω - A' ω‖ₑ ^ 2) ∂P := by
          apply lintegral_mono
          intro ω
          have he : A ω - A' ω = (F t ω - A' ω) - (F t ω - A ω) := by ring
          dsimp only
          rw [he]
          exact (pow_le_pow_left' enorm_sub_le 2).trans
            (by rw [add_comm]; exact randDist_add_sq_bound _ _)
        _ = 4 * ((∫⁻ ω, ‖F t ω - A ω‖ₑ ^ 2 ∂P) + ∫⁻ ω, ‖F t ω - A' ω‖ₑ ^ 2 ∂P) := by
          exact (lintegral_const_mul 4 (h₁.add h₂)).trans
            (congrArg (4 * ·) (lintegral_add_left h₁ _))
        _ ≤ _ := by
          apply mul_le_mul' le_rfl
          refine add_le_add (lintegral_mono fun ω => ?_) (lintegral_mono fun ω => ?_)
          all_goals
            dsimp only
            apply pow_le_pow_left' (i := 2)
            unfold sobolevNegNorm
            apply le_iSup_of_le Φ.val
            apply le_iSup_of_le (hunit Φ.val Φ.property)
            exact le_rfl
    have ht := (h χ).add (h' χ)
    have ht' := ENNReal.Tendsto.const_mul ht (a := 4) (by simp)
    simp only [add_zero, mul_zero] at ht'
    have hz : (∫⁻ ω, ‖A ω - A' ω‖ₑ ^ 2 ∂P) = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht' (.of_forall hb)) bot_le
    have he := (lintegral_eq_zero_iff ((hA.sub hA').enorm.pow_const 2)).mp hz
    exact he.mono fun ω hω => by simpa [sub_eq_zero] using hω
  have hall := ae_all_iff.mpr (fun n => ae_all_iff.mpr (htest n))
  filter_upwards [hall] with ω hω
  ext φ i j
  let Φ : Fin d → Fin d → TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤ :=
    Pi.single i (Pi.single j φ)
  obtain ⟨n, hn⟩ := matrix_test_supportBall Φ
  let χ := cutoff d n
  let L Ξ := matPairing (testSmul χ Ξ) (M ω) - matPairing (testSmul χ Ξ) (M' ω)
  have hc : Continuous L :=
    ((continuous_matPairing _).comp (continuous_testSmul χ)).sub
      ((continuous_matPairing _).comp (continuous_testSmul χ))
  have hz : sobolevNegNorm s L = 0 := by
    rw [hnorm L hc]
    exact le_antisymm (iSup_le fun Ξ => by simp only [L, χ, hω n, sub_self, enorm_zero, le_refl]) bot_le
  have hval := enorm_le_sobolevNegNorm (s := s) (L := L) (fun c Ξ => by
    simp only [L, testSmul_smul, matPairing_smul, mul_sub]) Φ
  rw [hz, mul_zero, nonpos_iff_eq_zero] at hval
  simpa only [L, χ, testSmul_cutoff_eq n Φ hn, Φ, matPairing_single, enorm_eq_zero, sub_eq_zero] using hval

end MatrixChaos
