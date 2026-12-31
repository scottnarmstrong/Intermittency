module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Commutator.Sym.Exponential
import MatrixChaos.Commutator.Sym.Gaussian
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! Proof of `MatrixChaos.map_smul_exp_mul_exp_ne`: Proposition 5.2, last sentence: for `β ≠ 0` and `c ≠ 0` the law of
`c e^{β X₁} e^{β X₀}` differs from that of `e^{β (X₁ + X₀)}`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 5.2, last sentence: for `β ≠ 0` and every number `c ≠ 0`, the law of
`c e^{β X₁} e^{β X₀}` differs from that of `e^{β (X₁ + X₀)}`. -/
theorem map_smul_exp_mul_exp_ne (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2) (hκ₀ : 0 < κ₀)
    (hG₀ : HasGaussianLaw X₀ P) (hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) {β : ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    P.map (fun ω => c • (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω))) ≠
      P.map (fun ω => NormedSpace.exp (β • (X₁ ω + X₀ ω))) := by
  let F : Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun ω => c • (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω))
  let G : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => NormedSpace.exp (β • (X₁ ω + X₀ ω))
  change P.map F ≠ P.map G
  let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hexp : Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _) :=
    open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous
  have hme (Y : Ω → Matrix (Fin d) (Fin d) ℝ) (hY : AEMeasurable Y P) :
      AEMeasurable (fun ω => NormedSpace.exp (β • Y ω)) P :=
    hexp.measurable.comp_aemeasurable (hY.const_smul β)
  have hF : AEMeasurable F P :=
    ((hme X₁ hG₁.aemeasurable).mul (hme X₀ hG₀.aemeasurable)).const_smul c
  have hG : AEMeasurable G P := hme _ (hG₁.aemeasurable.add hG₀.aemeasurable)
  have hs : MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | ¬ M.IsSymm} := by
    change MeasurableSet {M : Matrix (Fin d) (Fin d) ℝ | Mᵀ ≠ M}
    exact (isClosed_eq (by fun_prop) continuous_id).isOpen_compl.measurableSet
  have hnot : ∀ᵐ ω ∂P, ¬ (F ω).IsSymm := by
    filter_upwards [Commutator.ae_not_commute_of_hasCov_isoTensor hd hS hκ₀ hG₀ hG₁ hc₀ hc₁ hind]
      with ω hω hsymm
    let : Invertible c := invertibleOfNonzero hc
    change (c • (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω))).IsSymm at hsymm
    rw [isSymm_smul_iff] at hsymm
    have h := Commutator.commute_of_isSymm_exp_mul
      (IsSymm.smul (hp₁ ω).1 β) (IsSymm.smul (hp₀ ω).1 β) hsymm
    exact hω ((Commute.smul_left_iff₀ hβ).mp ((Commute.smul_right_iff₀ hβ).mp h))
  intro heq
  have hmap := (ae_map_iff hF hs).mpr hnot
  rw [heq] at hmap
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [(ae_map_iff hG hs).mp hmap] with ω hω
    exact hω (((IsSymm.add (hp₁ ω).1 (hp₀ ω).1).smul β).exp)
  obtain ⟨_, h⟩ := hfalse.exists
  exact h

end MatrixChaos.Provider
