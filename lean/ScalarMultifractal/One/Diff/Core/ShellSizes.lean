module

public import AnomalousScaling.Prelim.CountGeo.Variables
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Root.Defs.Windows
public import IntermittentField.Exponents.Projections.Tail
import AnomalousScaling.Weighted.TransferB.Measurability
import AnomalousScaling.Weighted.TransferB.Shells
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of the sizes of the shells

Source: `sections/14b-one.tex:465`, `:470`. The suprema `ζ_{k,m}` of a shell on a cube are measurable for the
shells on the cube, and the sums `H̃_j` of the sizes of the derivatives are measurable for the coarse
shells. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- `ζ_{k,m}` is measurable for the shells of scale at most `l` on a set which contains the cube. -/
theorem measurable_countZeta_sigmaLE (M : ABKModel d) (γ : ℝ) (T : Finset ℤ) (w : Vec d) {k m l : ℤ}
    (hm : m ≤ l) {U : Set (Vec d)} (hU : cube (pathCentre T k w) k ⊆ U) :
    Measurable[sigmaLE M l U] fun ω ↦ countZeta γ T ω w k m := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l U
  have h1 (ω : ℤ → ShellField d) :
      countZeta γ T ω w k m = shellSize γ m (cube (pathCentre T k w) k) (ω m) := by
    simp only [countZeta, countShellSup, shellSize, ENNReal.mul_iSup]
    refine iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    rfl
  simp only [h1]
  exact Weighted.measurable_shellSize_of_eval γ m (cube_isDomain _ k).1 subset_rfl
    (j := fun ω : ℤ → ShellField d ↦ ω m)
    fun x hx a b ↦ Weighted.measurable_shell_sigmaLE M hm (hU hx) a b

/-- The size of the derivatives of a shell is at most twice the supremum `ζ`. -/
theorem exprojShellSize_le_of_countShellSup_le {γ v : ℝ} (hv : 0 ≤ v) {U : Set (Vec d)} {k : ℤ}
    {ω : ℤ → ShellField d} (h : countShellSup γ k U (ω k) ≤ ENNReal.ofReal v) :
    exprojShellSize γ U k ω ≤ 2 * v := by
  have h1 : sSup ((fun y ↦ ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y)) '' U) ≤
      (3 : ℝ) ^ (γ * k - k) * v := Real.sSup_le (fun _ ⟨x, hx, he⟩ ↦
    he ▸ (countShellSup_bounds hv h hx).2.1) (by positivity)
  have h2 : sSup ((fun y ↦ ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y)) '' U) ≤
      (3 : ℝ) ^ (γ * k - 2 * k) * v := Real.sSup_le (fun _ ⟨x, hx, he⟩ ↦
    he ▸ (countShellSup_bounds hv h hx).2.2) (by positivity)
  have e1 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * (3 : ℝ) ^ (γ * k - k)) = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    ring_nf; exact Real.rpow_zero 3
  have e2 : (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ (2 * k) * (3 : ℝ) ^ (γ * k - 2 * k)) = 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    push_cast; ring_nf; exact Real.rpow_zero 3
  dsimp only [exprojShellSize]
  calc _ ≤ (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * ((3 : ℝ) ^ (γ * k - k) * v) +
        (3 : ℝ) ^ (2 * k) * ((3 : ℝ) ^ (γ * k - 2 * k) * v)) := by gcongr
    _ = (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ k * (3 : ℝ) ^ (γ * k - k)) * v +
        (3 : ℝ) ^ (-(γ * k)) * ((3 : ℝ) ^ (2 * k) * (3 : ℝ) ^ (γ * k - 2 * k)) * v := by ring
    _ = 2 * v := by rw [e1, e2]; ring

/-- The supremum over a bounded set of a function continuous in the point and in the shell. -/
private theorem measurable_sSup_image {U : Set (Vec d)} (hU : Bornology.IsBounded U)
    {f : ShellField d → Vec d → ℝ} (hf : ∀ j, Continuous (f j)) (h0 : ∀ j x, 0 ≤ f j x)
    (hs : ∀ x, Continuous fun j ↦ f j x) : Measurable fun j ↦ sSup (f j '' U) := by
  have h1 (j : ShellField d) : sSup (f j '' U) = (⨆ x ∈ U, ENNReal.ofReal (f j x)).toReal := by
    have hb : BddAbove (f j '' U) :=
      (hU.isCompact_closure.bddAbove_image (hf j).continuousOn).mono (Set.image_mono subset_closure)
    have hS : 0 ≤ sSup (f j '' U) := Real.sSup_nonneg fun _ ⟨x, _, he⟩ ↦ he ▸ h0 j x
    have hle : ⨆ x ∈ U, ENNReal.ofReal (f j x) ≤ ENNReal.ofReal (sSup (f j '' U)) :=
      iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (le_csSup hb ⟨x, hx, rfl⟩)
    refine le_antisymm (Real.sSup_le (fun _ ⟨x, hx, he⟩ ↦ he ▸ ?_) ENNReal.toReal_nonneg)
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hS))
    exact (ENNReal.ofReal_le_iff_le_toReal (hle.trans_lt ENNReal.ofReal_lt_top).ne).1
      (le_iSup₂ (f := fun x (_ : x ∈ U) ↦ ENNReal.ofReal (f j x)) x hx)
  simp only [h1]
  exact (LowerSemicontinuous.measurable (lowerSemicontinuous_biSup fun x _ ↦
    (ENNReal.continuous_ofReal.comp (hs x)).lowerSemicontinuous)).ennreal_toReal

/-- `H̃ = ∑_{l<k≤0} 3^{-(1-γ)(k-l)} ζ_k(U)` is measurable for the shells of scale larger than `l`. -/
theorem measurable_exprojShellPsi (M : ABKModel d) (γ : ℝ) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (l m : ℤ) :
    Measurable[sigmaGT M l] fun ω ↦ exprojShellPsi γ U l m ω := by
  refine Finset.measurable_fun_sum (m := sigmaGT M l) _ fun k hk ↦ Measurable.const_mul ?_ _
  have h1 : Measurable fun j : ShellField d ↦ (3 : ℝ) ^ (-(γ * k)) *
      ((3 : ℝ) ^ k * sSup ((fun y ↦ ShellField.matrixDerivativeNorm (ShellField.deriv j y)) '' U) +
        (3 : ℝ) ^ (2 * k) *
          sSup ((fun y ↦ ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j y)) '' U)) := by
    refine (Measurable.add (Measurable.const_mul ?_ _) (Measurable.const_mul ?_ _)).const_mul _
    · exact measurable_sSup_image hU
        (f := fun j y ↦ ShellField.matrixDerivativeNorm (ShellField.deriv j y))
        (fun j ↦ ShellField.matrixDerivativeNorm_continuous.comp (ShellField.deriv j).continuous)
        (fun _ _ ↦ ShellField.matrixDerivativeNorm_nonneg _)
        fun x ↦ ShellField.matrixDerivativeNorm_continuous.comp (ShellField.continuous_eval_deriv x)
    · exact measurable_sSup_image hU
        (f := fun j y ↦ ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j y))
        (fun j ↦ ShellField.matrixSecondDerivativeNorm_continuous.comp (ShellField.secondDeriv j).continuous)
        (fun _ _ ↦ ShellField.matrixSecondDerivativeNorm_nonneg _)
        fun x ↦ ShellField.matrixSecondDerivativeNorm_continuous.comp
          (ShellField.continuous_eval_secondDeriv x)
  refine h1.comp (measurable_iff_comap_le.2 ?_)
  unfold sigmaGT completion
  exact (le_iSup₂ (f := fun k (_ : l < k) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
      k (Finset.mem_Ioc.1 hk).1).trans le_sup_left

end ScalarMultifractal.One.Diff.Core
