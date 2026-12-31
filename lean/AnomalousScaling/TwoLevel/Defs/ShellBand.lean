module

public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.coeffField
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import Algsuperdiff.Section3.Cutoff.Limit

/-!
# The shells of a range of scales

The field `k_l - k_{l'}` and `f_{l,l'} = ∇·(k_l - k_{l'})` of AZ Definition 9.1(b)
(`sections/09-two-levels.tex:44`): the field is `C²` and antisymmetric, it is
`a_l - a_{l'}`, and it maps `L²` fields on bounded sets to `L²` fields.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `k_l - k_{l'}`, the first argument being the lower scale `l'`. -/
@[expose] noncomputable def shellBand (ω : ℤ → ShellField d) (l' l : ℤ) : Vec d → Mat d :=
  fun x ↦ cutoffSum l ω x - cutoffSum l' ω x

/-- `f_{l,l'} = ∇·(k_l - k_{l'})`, with the first argument the upper scale `l`, as in AZ. -/
@[expose] noncomputable def bandForcing (ω : ℤ → ShellField d) (l l' : ℤ) : Vec d → Vec d :=
  skewFieldDiv (shellBand ω l' l)

theorem coeffField_eq_add_shellBand (ν : ℝ) (ω : ℤ → ShellField d) (l' l : ℤ) (x : Vec d) :
    coeffField ν l ω x = coeffField ν l' ω x + shellBand ω l' l x := by
  classical
  by_cases h : Cutoff.LowerTailGood ω
  · simp only [shellBand, coeffField, cutoffSum, dite_eq_left h, Cutoff.coefficientCutoff_apply]
    abel
  · simp [shellBand, coeffField, cutoffSum, dite_eq_right h]

private theorem shellBand_swap (ω : ℤ → ShellField d) (l' l : ℤ) :
    shellBand ω l' l = fun x ↦ -shellBand ω l l' x := by
  funext x
  simp [shellBand]

/-- Off the exceptional set `k_l - k_{l'} = ∑_{l' < k ≤ l} j_k`, and it vanishes on it. -/
theorem shellBand_eq_sum (ω : ℤ → ShellField d) {l' l : ℤ} (hl : l' ≤ l) :
    (Cutoff.LowerTailGood ω ∧ ∀ x, shellBand ω l' l x = ∑ k ∈ Finset.Ioc l' l, ω k x) ∨
      ∀ x, shellBand ω l' l x = 0 := by
  classical
  by_cases h : Cutoff.LowerTailGood ω
  · refine Or.inl ⟨h, fun x ↦ ?_⟩
    simp only [shellBand, cutoffSum, dite_eq_left h]
    rw [Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, h⟩ hl,
      Cutoff.finiteShellIncrement_apply]
    rfl
  · exact Or.inr fun x ↦ by simp [shellBand, cutoffSum, dite_eq_right h]

theorem contDiff_shellBand (ω : ℤ → ShellField d) (l' l : ℤ) (i j : Fin d) :
    ContDiff ℝ 2 fun x ↦ shellBand ω l' l x i j := by
  wlog hl : l' ≤ l generalizing l l'
  · rw [shellBand_swap]
    exact (this l l' (le_of_not_ge hl)).neg
  rcases shellBand_eq_sum ω hl with ⟨-, h⟩ | h
  · simp only [h, Matrix.sum_apply]
    refine ContDiff.sum fun k _ ↦ ?_
    exact (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp (ω k).contDiff_two
  · simp only [h]
    exact contDiff_const

theorem matTranspose_shellBand (ω : ℤ → ShellField d) (l' l : ℤ) (x : Vec d) :
    matTranspose (shellBand ω l' l x) = -shellBand ω l' l x := by
  wlog hl : l' ≤ l generalizing l l'
  · have h := this l l' (le_of_not_ge hl)
    funext i j
    have hij := congrFun (congrFun h i) j
    simp only [shellBand_swap ω l' l]
    exact congrArg Neg.neg hij
  funext i j
  change shellBand ω l' l x j i = -shellBand ω l' l x i j
  rcases shellBand_eq_sum ω hl with ⟨-, h⟩ | h
  · rw [h, Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (ω k).skew_entry x j i
  · simp [h]

theorem continuous_bandForcing (ω : ℤ → ShellField d) (l l' : ℤ) :
    Continuous (bandForcing ω l l') :=
  continuous_pi fun j ↦ continuous_skewFieldDiv_apply
    (fun p q ↦ (contDiff_shellBand ω l' l p q).of_le one_le_two) j

/-- `(k_l - k_{l'}) F ∈ L²` on a bounded set, for `F ∈ L²`. -/
theorem memLp_shellBand_mulVec (ω : ℤ → ShellField d) (l' l : ℤ) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (hUm : MeasurableSet U) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict U)) :
    MemLp (fun x ↦ matVecMul (shellBand ω l' l x) (F x)) 2 (volume.restrict U) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  have hbdd (i j : Fin d) : MemLp (fun x ↦ shellBand ω l' l x i j) ⊤ (volume.restrict U) := by
    have hc := (contDiff_shellBand ω l' l i j).continuous
    obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hUm fun x hx ↦ hC x (subset_closure hx))
  refine memLp_pi_iff.2 fun i ↦ ?_
  exact memLp_finsetSum _ fun j _ ↦
    (hbdd i j).fun_mul (r := 2) (memLp_pi_iff.1 hF j)

end AnomalousScaling.TwoLevel
