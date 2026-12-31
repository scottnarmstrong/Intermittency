module

public import MatrixChaos.Composition.Law.Jacobian.Limit
import MatrixChaos.Frozen.exists_isSlBrownian

/-! # Lengths and moments of the limit of the backward Jacobian schemes

The statement of `hasLaw_log_norm_compE` for any `L²` limit `L` of the transposed Jacobians of the
dyadic backward Euler schemes of `[s, t]` (`E_{s,t}(x)`, by `tendsto_compEulerBack`), with the time
`γ (t - s)` as in the text.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- **Lengths and moments.** For an `L²` limit `L` of the transposed Jacobians of the dyadic
backward Euler schemes of `[s, t]` for `g ≡ γ`, `log |L e|` has the law
`𝒩(a γ (t - s), b γ (t - s))` and `E[|L e|^p] = exp (γ A_d(p) (t - s))`. -/
theorem hasLaw_log_norm_of_tendstoInL2_jacobian (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q)
    (hC : ∀ i j k l : Fin d, -fderiv ℝ (fun z => fderiv ℝ (fun w => Q w i k) z
      (EuclideanSpace.single l 1)) 0 (EuclideanSpace.single j 1) = chat d i j k l)
    {γ : ℝ} (hγ : 0 < γ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d))
    {L : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hL : TendstoInL2 P (fun (n : ℕ) ω =>
      (jacobian (fun y => (compEulerBack W (fun _ => γ) s t (2 ^ n) ω y : Fin d → ℝ)) x)ᵀ) atTop L)
    {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) :
    HasLaw (fun ω => Real.log (euclidNorm (L ω *ᵥ e)))
        (gaussianReal (aHat d * (γ * ((t : ℝ) - s))) (Real.toNNReal (bHat d * (γ * ((t : ℝ) - s)))))
        P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (L ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (L ω *ᵥ e) ^ p ∂P = Real.exp (γ * chatAExp d p * ((t : ℝ) - s)) := by
  obtain ⟨Ω', _, P', G', hP', hG'⟩ := exists_isSlBrownian (d := d) hd (σS2 := 1 / 2) (σΩ2 := 1 / 2)
    (by norm_num) (by norm_num)
  have hT : ((Real.toNNReal γ * (t - s) : ℝ≥0) : ℝ) = γ * ((t : ℝ) - s) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hγ.le, NNReal.coe_sub hst]
  obtain ⟨hlaw, hmom⟩ := hasLaw_log_norm_of_identDistrib_brownianSL hd hG'
    (identDistrib_brownianSL_of_tendstoInL2_jacobian hd hQ hW hC hγ.le hst x hL hG') he
  rw [hT] at hlaw hmom
  refine ⟨hlaw, fun p => ?_⟩
  obtain ⟨hint, hval⟩ := hmom p
  exact ⟨hint, hval.trans (congrArg Real.exp (by ring))⟩

end MatrixChaos
