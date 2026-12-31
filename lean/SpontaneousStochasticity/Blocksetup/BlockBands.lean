module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Blocks.LipschitzGauge
import SpontaneousStochasticity.Blocksetup.PerturbationGauge
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Composite.BlockReflection
import SpontaneousStochasticity.Grad.AdjointField
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The perturbation band for each of the signed block equations -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3.Provider.Stream Algsuperdiff.Section3.Cutoff
open Homogenization MeasureTheory Interfaces
open scoped ENNReal

/-- Write a block field as a cutoff and one smooth band. The law of the
sample used to evaluate the band is unchanged by the lower-block reflection. -/
theorem exists_blocksetup_band {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (hγ : 0 < γ) (m h h₀ : ℤ)
    (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) {κ : ShellSequence d → Vec d → Mat d}
    (hκ : κ ∈ Energy.blockSkewChoices d m h h₀) :
    ∃ (a : ℤ) (T : ShellSequence d → ShellSequence d),
      0 ≤ a ∧ a ≤ h₀ ∧ MeasurePreserving T P.toMeasure P.toMeasure ∧
      (∀ᵐ ω ∂P.toMeasure, ∀ x,
        κ ω x = Blocks.retainedShellSum m ∅ ∅ ω x + shellIncrement (T ω) (m + a) (m + h) x) := by
  have H (a : ℤ) (ha : 0 ≤ a) (hah : a ≤ h) (ω : OmegaReg d γ) (x : Vec d) :
      Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + a)) ∅ ω.1 x =
        Blocks.retainedShellSum m ∅ ∅ ω.1 x + shellIncrement ω.1 (m + a) (m + h) x := by
    have he := Blocks.neutralBlockCoefficient_eq_retained hγ 0 m h a ha hah ω x
    rw [Blocks.neutralBlockCoefficient, coefficientCutoff_apply, zero_smul, zero_add, zero_add,
      ← Blocks.retainedShellSum_eq_abk_cutoff hγ ω m x, ← shellIncrement_apply] at he
    exact he.symm
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  rcases hκ with rfl | rfl | rfl
  · refine ⟨h₀, id, hh₀, le_rfl, MeasurePreserving.id _, ?_⟩
    exact hreg.mono fun ω hw => H h₀ hh₀ h₀h ⟨ω, hw⟩
  · refine ⟨0, id, le_rfl, hh₀, MeasurePreserving.id _, ?_⟩
    filter_upwards [hreg] with ω hw
    simpa only [id_eq, add_zero, Finset.Ioc_eq_empty_of_le le_rfl] using
      H 0 le_rfl (hh₀.trans h₀h) ⟨ω, hw⟩
  · let I := Finset.Ioc m (m + h₀)
    let T := Composite.blockReflect (d := d) I
    have hT := Composite.blockReflect_measurePreserving hP I
    have he (ω : ShellSequence d) :
        Blocks.retainedShellSum m ∅ ∅ (T ω) = Blocks.retainedShellSum m ∅ ∅ ω := by
      have hp (N : ℕ) : Blocks.retainedShellPartial m ∅ ∅ N (T ω) =
          Blocks.retainedShellPartial m ∅ ∅ N ω := by
        apply ContinuousMap.ext
        intro x
        rw [Blocks.retainedShellPartial_apply, Blocks.retainedShellPartial_apply]
        apply Finset.sum_congr rfl
        intro n _
        have hn : m - (n : ℤ) ∉ I := by
          intro h
          have := (Finset.mem_Ioc.mp h).1
          omega
        exact congrArg (fun f : ShellField d => Blocks.retainedShellWeight ∅ ∅ (m - n) • f x)
          (Composite.blockReflect_apply_retained I ω hn)
      unfold Blocks.retainedShellSum
      rw [funext hp]
    refine ⟨0, T, le_rfl, hh₀, hT, ?_⟩
    filter_upwards [hT.quasiMeasurePreserving.ae hreg] with ω hw
    intro x
    rw [← Composite.blockReflect_retainedShellSum, ← he ω]
    simpa only [add_zero, Finset.Ioc_eq_empty_of_le le_rfl] using
      H 0 le_rfl (hh₀.trans h₀h) ⟨T ω, hw⟩ x

/-- The oriented cutoff and band sum gives the required coefficient,
with the cutoff sign negative in the transposed equation. -/
theorem blocksetup_comparisonOrient_add {d : ℕ} (adjoint : Bool) (ν : ℝ)
    (k f : Mat d) (hk : k.transpose = -k) (hf : f.transpose = -f) :
    Compare.comparisonOrient adjoint (ν • (1 : Mat d) + (k + f)) =
      ν • (1 : Mat d) + (if !adjoint then (1 : ℝ) else -1) • k +
        (if adjoint then -f else f) := by
  cases adjoint
  · simp [Compare.comparisonOrient, add_assoc]
  · simp [Compare.comparisonOrient, Matrix.transpose_add, Matrix.transpose_smul, hk, hf,
      add_assoc]

/-- The two signs of a smooth band have the same normalized Lipschitz gauge. -/
theorem blocksetup_band_lipschitz_negate {d : ℕ} (j : ℤ) (z : Vec d) (s : ℝ) (f : ShellField d) :
    Blocks.blockDerivativeLipschitzSize j z (ShellField.scale s (ShellField.negate f)) =
      Blocks.blockDerivativeLipschitzSize j z (ShellField.scale s f) := by
  have hf (x : Vec d) :
      fderiv ℝ (ShellField.scale s (ShellField.negate f) : Vec d → Mat d) x =
        -fderiv ℝ (ShellField.scale s f : Vec d → Mat d) x := by
    calc
      _ = s • (ShellField.negate f).deriv x :=
        ((ShellField.scale s (ShellField.negate f)).hasFDerivAt x).fderiv.trans
          (ShellField.scale_deriv s _ x)
      _ = -(s • f.deriv x) := by rw [ShellField.negate_deriv, smul_neg]
      _ = _ := congrArg Neg.neg (((ShellField.scale s f).hasFDerivAt x).fderiv.trans
        (ShellField.scale_deriv s f x)).symm
  unfold Blocks.blockDerivativeLipschitzSize
  have hs (x y : Vec d) :
      -fderiv ℝ (ShellField.scale s f : Vec d → Mat d) x -
          -fderiv ℝ (ShellField.scale s f : Vec d → Mat d) y =
        -(fderiv ℝ (ShellField.scale s f : Vec d → Mat d) x -
          fderiv ℝ (ShellField.scale s f : Vec d → Mat d) y) := (neg_sub_neg _ _).trans (neg_sub _ _).symm
  simp only [hf, hs, ShellField.matrixDerivativeNorm_neg]

end SpontaneousStochasticity.Blocksetup
