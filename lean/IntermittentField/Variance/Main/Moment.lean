module

public import IntermittentField.Variance.Main.Child
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
import IntermittentField.Variance.Main.Fine
import IntermittentField.Genealogy.Descent.Moment
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Algebra
import IntermittentField.Block.Decoupling.Bounds
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The mean of `⨍_Q ‖𝔹_{V_I,Q}‖` is bounded (`06-genealogy.tex:176`, Lemma 9.1(1))

Stationarity of the children (`crvar2_child_cellAvg`) and the moment bound `gndesc_moment` (`p = 2`) bound
`E ⨍_Q ‖𝔹_{V_I,Q}‖_op` for every child `I`, using `√x ≤ (1 + x) / 2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Frobenius

namespace IntermittentField

variable {d : ℕ}

theorem crvar2_child_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (T : ℝ) :
    ∃ Hstar : ℝ, 1 ≤ Hstar ∧ ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    Hstar * (1 + R) ≤ blockLength κ γ → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n k : ℤ, n ≤ k → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    height M.nu γ cstar (k + 2) n ≤ T → ∀ I : Fin d → ℤ,
      haveI := neZero_of_model M
      Integrable (fun ω ↦ cellAvg (cellIndex d n k) fun r ↦
        matrixOperatorNorm (crvar2Cell M n k I ω r)) M.P.toMeasure ∧
      ∫ ω, cellAvg (cellIndex d n k) (fun r ↦ matrixOperatorNorm (crvar2Cell M n k I ω r))
        ∂M.P.toMeasure ≤ C := by
  obtain ⟨Hs, hHs, C₀, γs, hγs, H⟩ := gndesc_moment d hd cstar hcstar κ hκ T 2 le_rfl
  refine ⟨Hs, hHs, (1 + max C₀ 0) / 2, γs, hγs, fun R hR γ hγ hγle hh M hM hRot n k hnk hϱ hT I ↦ ?_⟩
  have := neZero_of_model M
  have h1 := H R hR γ hγ hγle hh M hM hRot n (k + 2) (by omega) hϱ hT
  rw [show k + 2 - 2 = k by omega] at h1
  have h2 := crvar2_child_cellAvg d hd cstar γ hcstar M hM hRot hnk I
  simp only [show ((2 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h1
  let X (ω : ℤ → ShellField d) := cellAvg (cellIndex d n k) fun r ↦
    matInner (crvar2Cell M n k I ω r) (crvar2Cell M n k I ω r)
  have h3 : ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤ ENNReal.ofReal C₀ := h2.trans_le h1
  have hfin := finite_cellIndex d n k
  have hcell (r : cellIndex d n k) : AEMeasurable (fun ω ↦ crvar2Cell M n k I ω r) M.P.toMeasure :=
    (aemeasurable_pi_iff.1 (crvar2_aemeasurable_cell M hnk I)) r
  have hnn {F : cellIndex d n k → ℝ} (hF : ∀ r, 0 ≤ F r) : 0 ≤ cellAvg (cellIndex d n k) F := by
    have := hfin.to_subtype
    have := Fintype.ofFinite (cellIndex d n k)
    rw [crvar2_cellAvg_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hF r)
  have hXm : AEMeasurable X M.P.toMeasure := gndesc_aemeasurable_cellAvg hfin fun r ↦
    gndesc_continuous_matInner_self.measurable.comp_aemeasurable (hcell r)
  have hXn (ω) : 0 ≤ X ω := hnn fun r ↦ gndesc_matInner_self_nonneg _
  have hXi : Integrable X M.P.toMeasure :=
    ⟨hXm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hXn)).2
      (h3.trans_lt ENNReal.ofReal_lt_top)⟩
  have hXint : ∫ ω, X ω ∂M.P.toMeasure ≤ max C₀ 0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hXn) hXm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
      (h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  let N (ω : ℤ → ShellField d) := cellAvg (cellIndex d n k) fun r ↦
    matrixOperatorNorm (crvar2Cell M n k I ω r)
  have hNm : AEStronglyMeasurable N M.P.toMeasure := (gndesc_aemeasurable_cellAvg hfin fun r ↦
    gndesc_measurable_matrixOperatorNorm.comp_aemeasurable (hcell r)).aestronglyMeasurable
  have hNle (ω) : N ω ≤ (1 + X ω) / 2 := by
    have : N ω ≤ cellAvg (cellIndex d n k) fun r ↦
        (1 + matInner (crvar2Cell M n k I ω r) (crvar2Cell M n k I ω r)) / 2 :=
      gndesc_cellAvg_mono hfin fun r ↦ by
        have h := (dc_opNorm_le (crvar2Cell M n k I ω r))
        have h' := dc_matInner_self (crvar2Cell M n k I ω r)
        nlinarith [norm_nonneg (crvar2Cell M n k I ω r), sq_nonneg (‖crvar2Cell M n k I ω r‖ - 1)]
    refine this.trans_eq ?_
    have := hfin.to_subtype
    have := Fintype.ofFinite (cellIndex d n k)
    simp only [X, crvar2_cellAvg_eq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hpos : 0 < Fintype.card (cellIndex d n k) :=
      Fintype.card_pos_iff.2 ⟨⟨0, crvar2_zero_mem n k⟩⟩
    have : (Fintype.card (cellIndex d n k) : ℝ) ≠ 0 := by positivity
    field_simp
  have hNn (ω) : 0 ≤ N ω := hnn fun r ↦ matrixOperatorNorm_nonneg _
  have hbi : Integrable (fun ω ↦ (1 + X ω) / 2) M.P.toMeasure := ((integrable_const (1 : ℝ)).add hXi).div_const 2
  have hNi : Integrable N M.P.toMeasure := hbi.mono' hNm (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hNn ω)]; exact hNle ω)
  refine ⟨hNi, (integral_mono hNi hbi hNle).trans ?_⟩
  rw [integral_div, integral_add (integrable_const 1) hXi]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

end IntermittentField
