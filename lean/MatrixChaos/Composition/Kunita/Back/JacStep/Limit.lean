module

public import MatrixChaos.Composition.Kunita.Back.JacStep.Step
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compE
import MatrixChaos.Composition.Kunita.Back.StepLimit
import MatrixChaos.Composition.Kunita.Strat.Fatou
import MatrixChaos.Composition.NvJacobian.Entry
import MatrixChaos.Frozen.tendsto_compEulerBack

/-! # The one-step error of the Jacobian of `Y`

`E_{u',u}(y) = (D Y_{u',u}(y))ᵀ` is the `L²` limit of the transposed Jacobians of the backward Euler
compositions (`tendsto_compEulerBack`), so the bound of `Back/JacStep/Step.lean` passes to it by
Fatou's lemma: for `u' ≤ u ≤ t`, every `y` and every entry `(i, j)`,
`E |(E_{u',u}(y) - 1)_{ij} - √g(u') (D(W_u - W_{u'})(y) e_i)_j|² ≤ C (δ + η²) δ`
(`sections/07-pf-composition.tex:3`; the θ = 1/2 Jacobian clause of Proposition 3.3(ii),
`sections/01-statements.tex:243-245`).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The one-step error of the Jacobian of `Y`.** -/
theorem compFlow_exists_back_jac_step_sq_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) (t : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u' u : ℝ≥0}, u' ≤ u → u ≤ t → ∀ {η : ℝ},
      (∀ a ∈ Set.Icc u' u, ∀ b ∈ Set.Icc u' u, |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η) →
      ∀ (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      ∫⁻ ω, ‖(compE φ u' u ω y - 1) i j - Real.sqrt (g u') *
          fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (C * (((u - u' : ℝ≥0) : ℝ) + η ^ 2) * ((u - u' : ℝ≥0) : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := compEulerBack_exists_jac_step_sq_le hd hQ hW hg t
  refine ⟨C, hC0, fun {u' u} hu'u hut {η} hη y i j => ?_⟩
  have hR (N : ℕ) (hN : 0 < N) := hC hu'u hut hη hN y (EuclideanSpace.single i 1)
  refine lintegral_enorm_pow_le_of_tendsto_eLpNorm (q := 2)
    (F := fun n ω => ((fderiv ℝ (compEulerBack W g u' u (2 ^ n) ω) y (EuclideanSpace.single i 1) -
      EuclideanSpace.single i 1 - Real.sqrt (g u') •
        fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) :
          EuclideanSpace ℝ (Fin d)) j))
    (G := fun ω => (compE φ u' u ω y - 1) i j - Real.sqrt (g u') *
          fderiv ℝ (fun z => W u ω z - W u' ω z) y (EuclideanSpace.single i 1) j)
    (fun n => ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp_aemeasurable
      (hR _ (pow_pos two_pos n)).1.aemeasurable).aestronglyMeasurable) ?_ (fun n => ?_)
  · refine ((tendsto_compEulerBack hd hQ hW hg hφ hu'u y).2.2 i j).congr fun n => ?_
    congr 1
    funext ω
    simp only [Pi.sub_apply, nvJac_apply_fderiv, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.one_apply, PiLp.single_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  · have h := kunitaBack_lintegral_enorm_pow_le two_ne_zero (hR _ (pow_pos two_pos n)).1
      (hR _ (pow_pos two_pos n)).2
    simp only [PiLp.norm_single, norm_one, one_pow, mul_one] at h
    refine le_trans (lintegral_mono fun ω => ?_) h
    exact pow_le_pow_left₀ zero_le (PiLp.enorm_apply_le _ _) 2

end MatrixChaos
