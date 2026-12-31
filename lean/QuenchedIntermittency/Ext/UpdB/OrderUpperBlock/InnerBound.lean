module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Splitting
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.LocalStability.Reg.CampanatoReadout
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-! # The response to the shells inside a block

The bound `m_j ≤ C(P) Π^{1/2}` of Step 5d(iv) of Section 11 (`sections/12-order.tex:211`),
from the energy estimate and the pointwise size of the shells.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The forcing `σ⁻¹ (∑_{k ∈ I} J_k) e_i` is at most `β` if the fields `J_k` add up to at most
`σ β`. -/
theorem normalizedL2On_forcing_le (x : Vec d) (l : ℤ) (I : Finset ℤ) (J : ℤ → Vec d → Mat d)
    {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 ≤ β)
    (hsize : ∀ y ∈ cube x l, ∑ k ∈ I, matrixOperatorNorm (J k y) ≤ σ * β) (i : Fin d) :
    normalizedL2On (cube x l)
      (fun y ↦ vecNorm (σ⁻¹ • matVecMul (∑ k ∈ I, J k y) (basisVec i))) ≤ β := by
  have hpt (y : Vec d) (hy : y ∈ cube x l) :
      vecNorm (σ⁻¹ • matVecMul (∑ k ∈ I, J k y) (basisVec i)) ≤ β := by
    have hsum : vecNorm (matVecMul (∑ k ∈ I, J k y) (basisVec i)) ≤
        ∑ k ∈ I, matrixOperatorNorm (J k y) := by
      have e : matVecMul (∑ k ∈ I, J k y) (basisVec i) = ∑ k ∈ I, matVecMul (J k y) (basisVec i) :=
        Matrix.sum_mulVec _ _ _
      rw [e]
      refine (Finset.le_sum_of_subadditive vecNorm (by simp [vecNorm]) chain_vecNorm_add_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans ?_
      exact mul_le_of_le_one_right (matrixOperatorNorm_nonneg _) (vecNorm_basisVec_le_one i)
    rw [chain_vecNorm_smul, abs_of_pos (inv_pos.2 hσ), inv_mul_le_iff₀ hσ]
    exact hsum.trans (hsize y hy)
  have hU := compare_cube_domain x l
  have hvol : volume (cube x l) ≠ ⊤ := hU.2.2.1
  have hone : MemLp (fun _ : Vec d ↦ (1 : ℝ)) 2 (volume.restrict (cube x l)) := by
    have : IsFiniteMeasure (volume.restrict (cube x l)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hvol.lt_top⟩
    exact memLp_const 1
  refine (normalizedL2On_le_mul (g := fun _ ↦ 1) hU.1.isOpen.measurableSet hβ hone
    fun y hy ↦ ?_).trans ?_
  · rw [abs_one, mul_one, abs_of_nonneg (vecNorm_nonneg _)]
    exact hpt y hy
  · rw [normalizedL2On_const (hU.1.isOpen.measure_pos _ hU.2.1) hvol, abs_one, mul_one]

/-- The response to the shells of `I` oscillates at most by their size. -/
theorem exists_shellResponse_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ : ℝ) (x : Vec d) (l : ℤ) (I : Finset ℤ) (ω : ℤ → ShellField d) (β : ℝ),
      0 < σ → 0 ≤ β → (∀ y ∈ cube x l, ∑ k ∈ I, matrixOperatorNorm (ω k y) ≤ σ * β) →
      ∀ i, cubeOscillation (cube x l) l (shellResponse σ x l I ω i).toH1Function.toFun ≤ C * β := by
  obtain ⟨C, hC, h⟩ := exists_dirichlet_oscillation d
  refine ⟨C, hC, fun σ x l I ω β hσ hβ hsize i ↦ ?_⟩
  have h' := h x l 1 one_pos _ (memVectorL2_shells σ x l I ω i) _
    (by simpa only [one_smul] using isWeakSolution_shellResponse σ x l I ω i)
  rw [inv_one, one_mul] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left
    (normalizedL2On_forcing_le x l I (fun k ↦ ω k) hσ hβ hsize i) hC)

/-- `m ≤ C(d) β` if the shells inside the block have size at most `σ β`. -/
theorem exists_blockInner_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ABKModel d) (L : ℕ) (x : Vec d) (l : ℤ) (ω : ℤ → ShellField d) (β : ℝ),
      0 ≤ β → (∀ y ∈ cube x l, ∑ k ∈ Finset.Ioc (l - (L + 4)) l, matrixOperatorNorm (ω k y) ≤
        sigmaBar M (l - (L + 4)) * β) → blockInner M L x l ω ≤ C * β := by
  obtain ⟨C, hC, h⟩ := exists_shellResponse_oscillation_le d
  refine ⟨d * (2 * C), by positivity, fun M L x l ω β hβ hsize ↦ ?_⟩
  have hσ : 0 < sigmaBar M (l - (L + 4)) := (Annealed.sigmaBar M _).2
  have hsub (I : Finset ℤ) (hI : I ⊆ Finset.Ioc (l - (L + 4)) l) (y : Vec d) (hy : y ∈ cube x l) :
      ∑ k ∈ I, matrixOperatorNorm (ω k y) ≤ sigmaBar M (l - (L + 4)) * β :=
    (Finset.sum_le_sum_of_subset_of_nonneg hI fun _ _ _ ↦ matrixOperatorNorm_nonneg _).trans
      (hsize y hy)
  have hterm (i : Fin d) : cubeOscillation (cube x l) l (fun y ↦
      (activeResponse M L x l ω i).toH1Function.toFun y +
        (bufferResponse M L x l ω i).toH1Function.toFun y) ≤ 2 * C * β := by
    have ha := h _ x l _ ω β hσ hβ (hsub (Finset.Ioc (l - (L + 4)) (l - (L + 4) + (L : ℤ)))
      (Finset.Ioc_subset_Ioc_right (by omega))) i
    have hb := h _ x l _ ω β hσ hβ (hsub (Finset.Ioc (l - (L + 4) + (L : ℤ)) l)
      (Finset.Ioc_subset_Ioc_left (by omega))) i
    refine (oscillation_add_le (activeResponse M L x l ω i).toH1Function.memL2
      (bufferResponse M L x l ω i).toH1Function.memL2).trans ?_
    linarith only [ha, hb]
  rw [blockInner, innerOscillation]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end QuenchedIntermittency.OrderBlock
