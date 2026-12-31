module

public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.Common.SubGaussian.Cond.Hoeffding
public import AnomalousScaling.Frozen.Defs.IsShellModel
import AnomalousScaling.TwoLevel.B12.ConfigDipoles
import AnomalousScaling.TwoLevel.B12.MatrixDecomposition
import AnomalousScaling.TwoLevel.B12.MatrixTermIntegrability

/-!
# Centered shell decomposition of the linear slope

The decomposition in AZ Theorem 9.2(b) (09:68) with jointly integrable
centered terms. The cross terms are extended by zero on the diagonal,
which lies outside the two shell bands of the sum.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

/-- The linear slope has the centered single-shell and cross-shell decomposition
of Theorem 9.2(b). -/
theorem exists_twoLinearSlope_centered_shells {d : ℕ} [NeZero d] (M : ABKModel d)
    {γ cstar : ℝ} (hM : IsShellModel M γ cstar) {n L' L m c : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (hc : c ≤ L) (i : pairIndex d n L' L m) :
    ∃ (Θ : ℤ → ShellField d → Mat d) (Bm : ℤ → ℤ → ShellField d → ShellField d → Mat d),
      (∀ k, Integrable (fun ω : ℤ → ShellField d ↦ Θ k (ω k)) M.P.toMeasure ∧
        ∫ ω, Θ k (ω k) ∂M.P.toMeasure = 0) ∧
      (∀ k k', Integrable (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k')) M.P.toMeasure ∧
        AnomalousScaling.SubGaussian.CondCentred (mΩ := MeasurableSpace.pi)
          (fun ω : ℤ → ShellField d ↦ Bm k k' (ω k) (ω k'))
          (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k') inferInstance)
          M.P.toMeasure) ∧
      ∀ᵐ ω ∂M.P.toMeasure, twoLinearSlope M hs c i ω =
        (∑ k ∈ Finset.Ioc c m, Θ k (ω k)) +
          ∑ k ∈ Finset.Ioc c L, ∑ k' ∈ Finset.Ioc L m, Bm k k' (ω k) (ω k') := by
  let x := latticePt n (0 : Fin d → ℤ)
  let y := latticePt n i.1.1
  let z := latticePt n i.1.2
  let U := cube x m
  let W := cube y L
  let V := cube z L'
  let I := cube y (L - 2)
  have hVW : V ⊆ W := (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hWU : W ⊆ U :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hI := subcube_subset_cube (x := 0) (k := L) (k' := L - 2)
    (by omega) hs.2.2 (by simpa using i.2.1)
  have hIU : I ⊆ U := hI.2.1
  choose φ hφ using fun r : Fin d ↦ exists_twoLevel_dipole (hVW.trans hWU) (basisVec r)
  choose φ₁ hφ₁ using fun r : Fin d ↦ exists_twoLevel_dipole hVW (basisVec r)
  let g (r : Fin d) := (φ r).toH1Function.grad
  let g₁ (r : Fin d) := (φ₁ r).toH1Function.grad
  let Θ (k : ℤ) := if k ≤ L then lowerShellTheta (sigmaBar M c) U W g g₁
    else upperShellTheta (sigmaBar M L) (cube_isDomain x m) I g
  let B := crossShellSlope (sigmaBar M c) (sigmaBar M L) (cube_isDomain x m) W I g g₁
  let Bm (k k' : ℤ) : ShellField d → ShellField d → Mat d := if k = k' then 0 else B
  have hg (r : Fin d) : MemVectorL2 U (g r) := (φ r).toH1Function.grad_memVectorL2
  have hg₁ (r : Fin d) : MemVectorL2 W (g₁ r) := (φ₁ r).toH1Function.grad_memVectorL2
  refine ⟨Θ, Bm, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k ≤ L
    · simpa only [Θ, ite_eq_left hk] using
        ⟨integrable_lowerShellTheta M k (sigmaBar M c) hg hg₁,
          lowerShellTheta_integral_eq_zero M k (sigmaBar M c)
            (fun r ↦ (hg r).aestronglyMeasurable) (fun r ↦ (hg₁ r).aestronglyMeasurable)⟩
    · simpa only [Θ, ite_eq_right hk] using
        ⟨integrable_upperShellTheta M hM k (sigmaBar M L) hI.1 hIU hI.2.2 hg,
          upperShellTheta_integral_eq_zero M k (cube_isDomain x m) I (sigmaBar M L)
            (fun r ↦ (hg r).aestronglyMeasurable)⟩
  · intro k k'
    by_cases hk : k = k'
    · simp only [Bm, ite_eq_left hk, Pi.zero_apply]
      exact ⟨integrable_const 0, fun _ _ _ ↦ integral_zero _ _⟩
    · simp only [Bm, ite_eq_right hk]
      obtain ⟨hi, _⟩ := integrable_condExp_crossShellSlope_eq_zero M hM hk
        (sigmaBar M c) (sigmaBar M L) hI.1 hIU hI.2.2 hg hg₁
      exact ⟨hi, condCentred_crossShellSlope M hk (sigmaBar M c) (sigmaBar M L)
        (cube_isDomain x m) W I (fun r ↦ (hg r).aestronglyMeasurable)
        (fun r ↦ (hg₁ r).aestronglyMeasurable)⟩
  · filter_upwards [twoLinearSlope_ae_eq_shell_matrices M hs c hc i φ φ₁ hφ hφ₁] with ω hω
    rw [hω]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hne := ne_of_lt ((Finset.mem_Ioc.1 hk).2.trans_lt (Finset.mem_Ioc.1 hk').1)
    rw [show Bm k k' = B from ite_eq_right hne]

end AnomalousScaling.TwoLevel
