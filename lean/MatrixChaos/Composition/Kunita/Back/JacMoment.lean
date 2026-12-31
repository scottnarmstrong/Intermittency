module

public import MatrixChaos.Composition.Backward.Moments
public import MatrixChaos.Frozen.Defs.compE
public import MatrixChaos.Frozen.Defs.IsCompFlow
import MatrixChaos.Composition.Backward.Freezing
import MatrixChaos.Composition.Kunita.Strat.Fatou
import MatrixChaos.Composition.NvJacobian.Entry
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # Moments of the Jacobian of `Y` (the true flow)

`E_{s,u}(x) = (D Y_{s,u}(x))ᵀ` is the `L²` limit of the transposed Jacobians of the backward Euler
compositions (`tendsto_compEulerBack`), whose moments are bounded uniformly in the partition
(`backFlow_euler_moments`). Fatou's lemma (`lintegral_enorm_pow_le_of_tendsto_eLpNorm`) passes them
to the limit: for `s ≤ u ≤ T`, every `x` and every entry `(k, l)`,
`E |(E_{s,u}(x) - 1)_{kl}|⁴ ≤ C (u - s)²` and `E |(E_{s,u}(x))_{kl}|⁸ ≤ C`
(`sections/01-statements.tex:243-245`, the θ = 1/2 Jacobian clause of Proposition 3.3(ii)).
-/

public section

open MeasureTheory Filter Topology Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Fatou for an entry of `E_{s,u}(x) - a` against the Euler Jacobians (`a` a fixed matrix). -/
private theorem compFlow_lintegral_compE_entry_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {s u : ℝ≥0}
    (hsu : s ≤ u) (x : EuclideanSpace ℝ (Fin d)) (a : Matrix (Fin d) (Fin d) ℝ) (k l : Fin d)
    (q : ℕ) (M : ℝ≥0∞)
    (hM : ∀ N : ℕ, 0 < N → ∫⁻ ω, ‖((jacobian (fun y => (compEulerBack W g s u N ω y : Fin d → ℝ))
      x)ᵀ - a) k l‖ₑ ^ q ∂P ≤ M) :
    ∫⁻ ω, ‖(compE φ s u ω x - a) k l‖ₑ ^ q ∂P ≤ M := by
  refine lintegral_enorm_pow_le_of_tendsto_eLpNorm (q := q)
    (F := fun n ω => ((jacobian (fun y => (compEulerBack W g s u (2 ^ n) ω y : Fin d → ℝ))
      x)ᵀ - a) k l) (fun n => ?_) ?_ (fun n => hM _ (pow_pos two_pos n))
  · have hm : Measurable fun ω => fderiv ℝ (compEulerBack W g s u (2 ^ n) ω) x :=
      (backFlow_measurable_euler hW hsu (pow_pos two_pos n) x).2.mono
        (backFlow_compSigma_le hW s u) le_rfl
    have := ((EuclideanSpace.proj (𝕜 := ℝ) l).continuous.measurable.comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single k 1)).continuous.measurable.comp hm)).sub_const (a k l)
    refine this.aestronglyMeasurable.congr (ae_of_all _ fun ω => ?_)
    simp only [Matrix.sub_apply, nvJac_apply_fderiv]
    rfl
  · refine ((tendsto_compEulerBack hd hQ hW hg hφ hsu x).2.2 k l).congr fun n => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply, Matrix.sub_apply]
    ring_nf

/-- An entry of the transposed Jacobian of `A` against the operator norm of `D A - c`. -/
private theorem compFlow_enorm_entry_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (k l : Fin d) : ‖L (EuclideanSpace.single k 1) l‖ₑ ≤ ‖L‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖L (EuclideanSpace.single k 1) l‖ ≤ ‖L (EuclideanSpace.single k 1)‖ :=
        PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖(EuclideanSpace.single k (1 : ℝ))‖ := L.le_opNorm _
    _ = ‖L‖ := by simp

/-- **The Jacobian of `Y` near the identity.** For `s ≤ u ≤ T`, every `x` and every entry,
`E |(E_{s,u}(x) - 1)_{kl}|⁴ ≤ C (u - s)²`, uniformly in `x`, `s`, `u`. -/
theorem compFlow_exists_lintegral_compE_sub_one_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {s u : ℝ≥0}, s ≤ u → u ≤ T → ∀ (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d),
      ∫⁻ ω, ‖(compE φ s u ω x - 1) k l‖ₑ ^ 4 ∂P ≤ C * edist s u ^ 2 := by
  obtain ⟨C, -, hC⟩ := backFlow_euler_moments hd hQ hW hg T (q := 4) (by norm_num)
  refine ⟨C, fun {s u} hsu huT x k l => ?_⟩
  refine compFlow_lintegral_compE_entry_le hd hQ hW hg hφ hsu x 1 k l 4 _ fun N hN => ?_
  refine (lintegral_mono fun ω => ?_).trans ((hC hsu huT hN x x).2.2.1.trans_eq ?_)
  · refine pow_le_pow_left₀ zero_le ((le_of_eq ?_).trans
      (compFlow_enorm_entry_le (fderiv ℝ (compEulerBack W g s u N ω) x - 1) k l)) 4
    rw [Matrix.sub_apply, nvJac_apply_fderiv]
    simp [PiLp.single_apply, Matrix.one_apply, eq_comm]
  · norm_num [ENNReal.rpow_ofNat]

/-- **The Jacobian of `Y` is bounded in `L⁸`.** For `s ≤ u ≤ T`, every `x` and every entry,
`E |(E_{s,u}(x))_{kl}|⁸ ≤ C`, uniformly in `x`, `s`, `u`. -/
theorem compFlow_exists_lintegral_compE_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (T : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {s u : ℝ≥0}, s ≤ u → u ≤ T → ∀ (x : EuclideanSpace ℝ (Fin d)) (k l : Fin d),
      ∫⁻ ω, ‖compE φ s u ω x k l‖ₑ ^ 8 ∂P ≤ C := by
  obtain ⟨C, -, hC⟩ := backFlow_euler_moments hd hQ hW hg T (q := 8) (by norm_num)
  refine ⟨C, fun {s u} hsu huT x k l => ?_⟩
  simpa using compFlow_lintegral_compE_entry_le hd hQ hW hg hφ hsu x 0 k l 8 _ fun N hN => by
    refine (lintegral_mono fun ω => ?_).trans (hC hsu huT hN x x).2.2.2.2
    refine pow_le_pow_left₀ zero_le ((le_of_eq ?_).trans
      (compFlow_enorm_entry_le (fderiv ℝ (compEulerBack W g s u N ω) x) k l)) 8
    rw [Matrix.sub_apply, nvJac_apply_fderiv]
    simp

end MatrixChaos
