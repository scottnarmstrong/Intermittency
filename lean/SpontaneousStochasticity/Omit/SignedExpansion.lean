module

public import SpontaneousStochasticity.Omit.ClassicalExpansion
public import SpontaneousStochasticity.Blocks.SignedAgreement
import Algsuperdiff.StochasticProcess.Common.Regularity.Freezing.BoundaryFreezingRadius
import SpontaneousStochasticity.Blocks.CutoffMoments
import Algsuperdiff.Section3.Provider.Stream.IncrementLinfty
import SpontaneousStochasticity.Resolvent.Killed.Variational
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewAlgebra

/-! # The expansion equations for the actual signed shell fields -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory Algsuperdiff.Section4.Support
open Blocks Interfaces.Blocksetup Algsuperdiff.StochasticProcess.Common.Regularity.Freezing
open scoped Matrix.Norms.Elementwise

private theorem omission_retained_cutoff_plus_upper {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (ω : OmegaReg d γ) (m h h₀ : ℤ) (h0 : 0 ≤ h₀) (hwidth : h₀ ≤ h) (x : Vec d) :
    retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω.1 x =
      retainedShellSum m ∅ ∅ ω.1 x + finiteShellIncrement ω.1 (m + h₀) (m + h) x := by
  have he := neutralBlockCoefficient_eq_retained hγ 0 m h h₀ h0 hwidth ω x
  rw [neutralBlockCoefficient, coefficientCutoff_apply, zero_smul, zero_add] at he
  rw [retainedShellSum_eq_abk_cutoff hγ ω]
  simpa only [zero_add] using he.symm

/-- On a regular sample, the cutoff and the physical finite band
assemble to the neutral coefficient, and the same identity holds for
the transpose. The load uses the exact large-cube centering. -/
theorem omission_signed_shell_expansion {d : ℕ} [NeZero d] {γ : ℝ} (hγ : 0 < γ)
    (ω : OmegaReg d γ) (ν : {v : ℝ // 0 < v}) (m h h₀ j : ℤ)
    (h0 : 0 ≤ h₀) (hwidth : h₀ ≤ h) (adjoint : Bool) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ j)
    let s : ℝ := if adjoint then -1 else 1
    let A : CoeffField d := fun x => ν.1 • (1 : Mat d) + s • retainedShellSum m ∅ ∅ ω.1 x
    let H : CoeffField d := fun x => s • finiteShellIncrement ω.1 (m + h₀) (m + h) x
    let An : CoeffField d := fun x => ν.1 • (1 : Mat d) +
      s • retainedShellSum (m + h) (Finset.Ioc m (m + h₀)) ∅ ω.1 x
    ∀ (u : H1Function Q) (p : Vec d) (ui : Fin d → H1Function Q),
      IsDivFormWeakSolutionOn An Q u 0 →
      (∀ i, IsDivFormWeakSolutionOn A Q (ui i) 0) →
      ContinuousOn u.toFun (closure Q) →
      let F := fun x => (u.toFun x - volumeAverage Q u.toFun) • blockColumnDivergence H x
      let uAff := ∑ i, p i • ui i
      ContinuousOn F (closure Q) ∧ MemVectorL2 Q F ∧ IsDivFormWeakSolutionOn A Q uAff 0 ∧
        IsDivFormWeakSolutionOn A Q u F ∧
        ∃ (w : H10Function Q) (η : H1Function Q),
          IsZeroTraceDirichletRhsWeakSolution A Q w (-F) ∧ IsDivFormWeakSolutionOn A Q η 0 ∧
          IsDivFormWeakSolutionOn A Q (η + w.toH1Function) F ∧
          u = uAff + w.toH1Function + η := by
  intro Q s A H An u p ui hu hui huC F uAff
  have hdom := Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ j)
  let k := retainedShellSum m ∅ ∅ ω.1
  have hk : Continuous (s • (k : Vec d → Mat d)) := k.continuous.const_smul s
  have hskew (x : Vec d) : (s • k x).transpose = -(s • k x) := by
    rw [Matrix.transpose_smul, retainedShellSum_skew m ∅ ∅ ω.1 x, smul_neg]
  have hsym (x : Vec d) : symmPart (A x) = ν.1 • (1 : Mat d) :=
    DivergenceFormProcess.Decay.symmPart_scalar_add_skew rfl (hskew x)
  obtain ⟨B, hEll⟩ := exists_isEllipticFieldOn_of_symmPart_eq_of_isCompact
    (W := Q) (K := closure Q) hdom.isOpen.measurableSet
    hdom.isBoundedDomain.isBounded.isCompact_closure subset_closure ν.2 hsym
    (by
      have he (x : Vec d) : A x - ν.1 • (1 : Mat d) = s • k x := add_sub_cancel_left _ _
      simp_rw [he]
      exact hk.continuousOn)
  let S := ShellField.sum (Finset.Ioc (m + h₀) (m + h)) ω.1
  have hS (x : Vec d) : S x = finiteShellIncrement ω.1 (m + h₀) (m + h) x := by
    rw [Algsuperdiff.Section3.Provider.Stream.finiteShellIncrement_eq_sum]
    rfl
  have hH : H = fun x => s • S x := funext fun x => congrArg (s • ·) (hS x).symm
  have hHC : ContDiff ℝ 2 H := hH.symm ▸ S.contDiff_two.const_smul s
  have hHskew (x : Vec d) : (H x).transpose = -H x := by
    change (s • finiteShellIncrement ω.1 (m + h₀) (m + h) x).transpose = _
    rw [Matrix.transpose_smul, finiteShellIncrement_skew, smul_neg]
  have hcoef : An = fun x => A x + H x := by
    funext x
    dsimp only [An, A, H]
    rw [omission_retained_cutoff_plus_upper hγ ω m h h₀ h0 hwidth x, smul_add, add_assoc]
  have hAn := hcoef ▸ hu
  have hAc : Continuous A := continuous_const.add hk
  have hn : Q.Nonempty := ⟨0, fun _ _ => by
    have hr : (0 : ℝ) < 3 ^ j := by positivity
    exact ⟨by linarith, by linarith⟩⟩
  have hdiv : Continuous (blockColumnDivergence H) := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro k _
    have hC1 : ContDiff ℝ 1 H := hHC.of_le (by norm_num)
    exact ((contDiff_pi.mp (contDiff_pi.mp hC1 k) i).continuous_fderiv (by norm_num)).clm_apply
      continuous_const
  have hFC : ContinuousOn F (closure Q) := (huC.sub continuousOn_const).smul hdiv.continuousOn
  exact ⟨hFC, omission_classical_two_scale_expansion hdom hn hEll hAc H hHC hHskew u p ui hAn hui⟩

end SpontaneousStochasticity.Omit
