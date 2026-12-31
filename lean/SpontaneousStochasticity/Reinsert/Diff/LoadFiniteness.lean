module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.Diff.CutoffJet
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.ShellPerturbation

/-! # The finite and vanishing cases of the localized load -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open Interfaces.Blocksetup Blocks Pairing
open scoped ENNReal Matrix.Norms.Elementwise

/-- Finiteness of the product factor gives a finite potential seminorm
whenever the lower stream is nonzero on the testing cube. -/
theorem reinsertion_load_finite_or_zero_skew {d : ℕ} {U V : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (m : ℤ) (σ β : ℝ) (hσ : 0 < σ)
    (K : CoeffField d) (hK : Continuous K) (w : Vec d → ℝ) (g : Vec d → Vec d)
    (hfin : (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm U K) + forcingHolderGauge m σ U K) *
      holderPairNorm m β σ V w g < ∞) :
    pairingHolderSeminormOn V (1 - β) w < ∞ ∨ Set.EqOn K 0 U := by
  by_cases h : 0 < skewSupNorm U K
  · left
    by_contra! htop
    have H : (0 : ℝ≥0∞) <
        ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (skewSupNorm U K) + forcingHolderGauge m σ U K :=
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hσ)).ne'
        (ENNReal.ofReal_pos.mpr h).ne').trans_le le_self_add
    unfold holderPairNorm at hfin
    rw [top_unique htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', top_add,
      ENNReal.mul_top H.ne'] at hfin
    exact (lt_irrefl ∞) hfin
  · right
    obtain ⟨C, hC⟩ := hU.isBoundedDomain.isBounded.isCompact_closure.exists_bound_of_continuousOn
      (ShellField.continuous_matrixOperatorNorm.comp hK).continuousOn
    have hb : BddAbove (Set.range fun x : U => matrixOperatorNorm (K x.1)) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact (Real.le_norm_self _).trans (hC y (subset_closure y.2))
    intro x hx
    apply norm_le_zero_iff.mp
    exact (norm_le_matrixOperatorNorm _).trans
      ((le_ciSup hb (⟨x, hx⟩ : U)).trans (le_of_not_gt h))

/-- If the lower stream vanishes on the open cube, its localized
divergence and derivative-of-cutoff term vanish there too. -/
theorem reinsertion_cutoff_load_eqOn_zero {d : ℕ} {U : Set (Vec d)} (hU : IsOpen U)
    (χ : Vec d → ℝ) (K : CoeffField d) (hχ : Differentiable ℝ χ) (hK : Differentiable ℝ K)
    (hz : Set.EqOn K 0 U) :
    Set.EqOn (fun x => χ x • blockColumnDivergence K x +
      matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i))) 0 U := by
  intro x hx
  have he : (fun y => χ y • K y) =ᶠ[nhds x] (fun _ => (0 : Mat d)) :=
    Filter.Eventually.mono (hU.mem_nhds hx) fun y hy => by
      change χ y • K y = 0
      rw [hz hy]
      exact smul_zero _
  have hd : HasFDerivAt (fun y => χ y • K y) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : Mat d) x).congr_of_eventuallyEq he
  change χ x • blockColumnDivergence K x +
    matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)) = (0 : Vec d)
  rw [← reinsertion_cutoff_divergence_apply χ K hχ hK]
  change matFieldDiv _ x = _
  rw [matFieldDiv_eq_sum_apply hd]
  simp only [zero_apply, Matrix.zero_apply, Finset.sum_const_zero, Pi.zero_def]

end SpontaneousStochasticity.Reinsert
