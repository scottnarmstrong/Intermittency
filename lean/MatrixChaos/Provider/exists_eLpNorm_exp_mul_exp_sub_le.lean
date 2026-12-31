module

public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Commutator.Taylor.Remainder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Function.L2Space

/-! Proof of `MatrixChaos.exists_eLpNorm_exp_mul_exp_sub_le`: Proposition 5.2, (e.cmp.comm) first part: the `L²` bound
`C |β|³` for `e^{β X₁} e^{β X₀} - e^{β (X₁ + X₀)} - (β²/2) [X₁, X₀]`, from the marginal Gaussian law. -/

/-! The cubic pointwise estimate is bounded in `L²` using the marginal Gaussian law. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos.Provider

open Gaussian

variable {d : ℕ}

private theorem continuous_frobNorm_for_taylor :
    Continuous (frobNorm (d := d)) := by
  unfold frobNorm frob
  exact ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace).sqrt

private theorem commutator_envelope_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ 3 * Real.exp (a + b) ≤ 6 * (Real.exp (4 * a) + Real.exp (4 * b)) := by
  have hp := Real.pow_div_factorial_le_exp (a + b) (add_nonneg ha hb) 3
  norm_num [Nat.factorial] at hp
  have hp' : (a + b) ^ 3 ≤ 6 * Real.exp (a + b) := by linarith only [hp]
  have he : Real.exp (2 * (a + b)) ≤ Real.exp (4 * a) + Real.exp (4 * b) := by
    rcases le_total a b with hab | hba
    · exact (Real.exp_le_exp.mpr (by linarith only [hab])).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))
    · exact (Real.exp_le_exp.mpr (by linarith only [hba])).trans
        (le_add_of_nonneg_right (Real.exp_nonneg _))
  calc
    _ ≤ (6 * Real.exp (a + b)) * Real.exp (a + b) :=
      mul_le_mul_of_nonneg_right hp' (Real.exp_nonneg _)
    _ = 6 * Real.exp (2 * (a + b)) := by rw [mul_assoc, ← Real.exp_add, two_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by norm_num)

private theorem commutator_covariance (hd : 2 ≤ d) {σS2 κ₀ : ℝ}
    (hS : 0 ≤ σS2) (hκ₀ : 0 ≤ κ₀) :
    IsCovTensor (κ₀ • isoTensor d σS2 0) := by
  obtain ⟨hsymm, hpos⟩ := isCovTensor_isoTensor hd hS (le_refl 0)
  constructor
  · intro i j k l
    change κ₀ * isoTensor d σS2 0 i j k l = κ₀ * isoTensor d σS2 0 k l i j
    rw [hsymm]
  · intro M
    have hterm (i j k l : Fin d) :
        M i j * M k l * (κ₀ • isoTensor d σS2 0) i j k l =
        κ₀ * (M i j * M k l * isoTensor d σS2 0 i j k l) := by
      change M i j * M k l * (κ₀ * isoTensor d σS2 0 i j k l) = _
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_nonneg hκ₀ (hpos M)

/-- Proposition 5.2, (e.cmp.comm) first part: there is `C = C(d, κ₀, σ_S) < ∞` such that
`‖e^{β X₁} e^{β X₀} - e^{β (X₁ + X₀)} - (β²/2) [X₁, X₀]‖_{L²(P)} ≤ C |β|³` for `|β| ≤ 1`
(the norm of a matrix is `|·|_F`). -/
theorem exists_eLpNorm_exp_mul_exp_sub_le (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ),
      HasGaussianLaw X₀ P → HasGaussianLaw X₁ P →
      HasCov P X₀ (κ₀ • isoTensor d σS2 0) → HasCov P X₁ (κ₀ • isoTensor d σS2 0) →
      IndepFun X₀ X₁ P →
      (∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0) → (∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) →
      ∀ β : ℝ, |β| ≤ 1 →
        eLpNorm (fun ω => frobNorm (NormedSpace.exp (β • X₁ ω) * NormedSpace.exp (β • X₀ ω)
            - NormedSpace.exp (β • (X₁ ω + X₀ ω))
            - (β ^ 2 / 2) • (X₁ ω * X₀ ω - X₀ ω * X₁ ω))) 2 P ≤ ENNReal.ofReal (C * |β| ^ 3) :=
  by
    let T := κ₀ • isoTensor d σS2 0
    let Q := gaussianMatrix T
    let F (A : Matrix (Fin d) (Fin d) ℝ) := Real.exp (4 * frobNorm A)
    have hT : IsCovTensor T := commutator_covariance hd hS.le hκ₀.le
    have hG := hasGaussianLaw_gaussianMatrix hT
    have hF : Continuous F :=
      Real.continuous_exp.comp (continuous_const.mul continuous_frobNorm_for_taylor)
    have hF₂ : MemLp F 2 Q := by
      refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr ?_
      convert hG.integrable_exp_frobNorm 8 using 1
      ext A
      change Real.exp (4 * frobNorm A) ^ 2 = Real.exp (8 * frobNorm A)
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    let m := eLpNorm F 2 Q
    have hm : m ≠ ⊤ := hF₂.eLpNorm_ne_top
    let k := max 1 (frobNorm (1 : Matrix (Fin d) (Fin d) ℝ))
    let c := (k ^ 2 + k) * 6
    have hk : 0 ≤ k ^ 2 + k :=
      add_nonneg (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    have hc : 0 ≤ c := mul_nonneg hk (by norm_num)
    refine ⟨c * (m + m).toReal, ?_⟩
    intro Ω _ P _ X₀ X₁ h₀ h₁ h₀c h₁c _ _ _ β hβ
    have marginal {X : Ω → Matrix (Fin d) (Fin d) ℝ} (h : HasGaussianLaw X P)
        (hcov : HasCov P X T) : eLpNorm (fun ω => F (X ω)) 2 P = m :=
      ((identDistrib_of_hasCov h hG hcov (hasCov_gaussianMatrix hT)).comp hF.measurable).eLpNorm_eq 2
    let g₀ := F ∘ X₀
    let g₁ := F ∘ X₁
    let R (A B : Matrix (Fin d) (Fin d) ℝ) :=
      NormedSpace.exp (β • A) * NormedSpace.exp (β • B) - NormedSpace.exp (β • (A + B)) -
        (β ^ 2 / 2) • (A * B - B * A)
    let f (ω : Ω) := frobNorm (R (X₁ ω) (X₀ ω))
    have hExp : Continuous (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _) := by
      open scoped Matrix.Norms.Frobenius in
      have h := NormedSpace.exp_continuous (𝔸 := Matrix (Fin d) (Fin d) ℝ)
      exact h
    have hR : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
        R p.1 p.2) := by
      dsimp only [R]
      fun_prop
    let : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    have hf : AEStronglyMeasurable f P :=
      ((continuous_frobNorm_for_taylor.comp hR).measurable.comp_aemeasurable
        (h₁.aemeasurable.prodMk h₀.aemeasurable)).aestronglyMeasurable
    let q := c * |β| ^ 3
    have hq : 0 ≤ q := mul_nonneg hc (pow_nonneg (abs_nonneg _) _)
    change eLpNorm f 2 P ≤ _
    calc
      _ ≤ eLpNorm (q • (g₀ + g₁)) 2 P := by
        apply eLpNorm_mono_real hf
        intro ω
        rw [show ‖f ω‖ = f ω from Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hbound := Commutator.frobNorm_exp_mul_exp_sub_commutator_le (X₁ ω) (X₀ ω) β hβ
        refine hbound.trans ?_
        change (k ^ 2 + k) * |β| ^ 3 * _ ≤ q * (F (X₀ ω) + F (X₁ ω))
        have h := commutator_envelope_le (frobNorm (X₁ ω)) (frobNorm (X₀ ω))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hkβ : 0 ≤ (k ^ 2 + k) * |β| ^ 3 :=
          mul_nonneg hk (pow_nonneg (abs_nonneg _) _)
        refine (mul_le_mul_of_nonneg_left h hkβ).trans_eq ?_
        dsimp only [q, c, F]
        ring
      _ = ENNReal.ofReal q * eLpNorm (g₀ + g₁) 2 P := by
        rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hq]
      _ ≤ ENNReal.ofReal q * (m + m) := by
        gcongr
        exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq
          (congrArg₂ (· + ·) (marginal h₀ h₀c) (marginal h₁ h₁c))
      _ = _ := by
        have hfinite := ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hm, hm⟩)
        calc
          ENNReal.ofReal q * (m + m) = ENNReal.ofReal q * ENNReal.ofReal (m + m).toReal := by
            rw [hfinite]
          _ = _ := (ENNReal.ofReal_mul hq).symm.trans ?_
        congr 1
        dsimp only [q]
        ring

end MatrixChaos.Provider
