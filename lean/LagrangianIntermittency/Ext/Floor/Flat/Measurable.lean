module

public import LagrangianIntermittency.Frozen.Defs.continuousSolution
import LagrangianIntermittency.Paths.Measurable.Solution
import LagrangianIntermittency.Peclet.Faces.Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Measurability of the flat-cell excess

The supremum of the pointwise differences in Proposition 9.1 is Borel.
The countable reduction uses continuity on the product of the slope sphere
and the two spatial sets. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

private theorem floorFlat_joint_continuous {d : ℕ} [NeZero d] (M : ABKModel d) (m : ℤ)
    (ω : ℤ → ShellField d) :
    Continuous fun p : Vec d × Vec d ↦ continuousSolution M m p.1 ω p.2 := by
  have h : (fun p : Vec d × Vec d ↦ continuousSolution M m p.1 ω p.2) =
      fun p ↦ ∑ i, p.1 i * continuousSolution M m (Pi.single i 1) ω p.2 :=
    funext fun p ↦ congrFun (lifaces_cs_sum M m ω p.1) p.2
  rw [h]
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i |>.comp continuous_fst).mul
    ((Paths.isContinuousRep_continuousSolution M m (Pi.single i 1) ω).1.comp continuous_snd)

private theorem floorFlat_measurable_eval {d : ℕ} [NeZero d] (M : ABKModel d) (m : ℤ)
    (ξ x : Vec d) : Measurable fun ω : ℤ → ShellField d ↦ continuousSolution M m ξ ω x :=
  Measurable.comp
    (g := fun p : (ℤ → ShellField d) × Vec d × Vec d ↦ continuousSolution M m p.2.1 p.1 p.2.2)
    (f := fun ω : ℤ → ShellField d ↦ (ω, ξ, x))
    (Paths.measurable_continuousSolution M m) (measurable_id.prodMk measurable_const)

private theorem floorFlat_measurable_product {d : ℕ} [NeZero d] (M : ABKModel d) (m : ℤ)
    (S Q : Set (Vec d)) :
    Measurable (⨆ z : S × Q × Q, fun ω : ℤ → ShellField d ↦
      ENNReal.ofReal (continuousSolution M m z.1.val ω z.2.1.val -
        continuousSolution M m z.1.val ω z.2.2.val)) := by
  apply measurable_iSup_of_lowerSemicontinuous
  · intro z
    exact ((floorFlat_measurable_eval M m z.1.val z.2.1.val).sub
      (floorFlat_measurable_eval M m z.1.val z.2.2.val)).ennreal_ofReal
  · intro ω
    have hs : Continuous fun z : S × Q × Q ↦ (z.1.val : Vec d) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous fun z : S × Q × Q ↦ (z.2.1.val : Vec d) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hy : Continuous fun z : S × Q × Q ↦ (z.2.2.val : Vec d) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hc := floorFlat_joint_continuous M m ω
    exact (ENNReal.continuous_ofReal.comp
      ((hc.comp (hs.prodMk hx)).sub (hc.comp (hs.prodMk hy)))).lowerSemicontinuous

/-- The supremum over unit slopes and pairs of points in a set is Borel in the shell sample. -/
theorem floorFlat_measurable_sup {d : ℕ} [NeZero d] (M : ABKModel d) (m : ℤ)
    (Q : Set (Vec d)) :
    Measurable fun ω : ℤ → ShellField d ↦
      ⨆ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (x ∈ Q) (x' ∈ Q),
        ENNReal.ofReal (continuousSolution M m ξ ω x - continuousSolution M m ξ ω x') := by
  let S : Set (Vec d) := {ξ | Book.Ch02.vecNorm ξ = 1}
  have h := floorFlat_measurable_product M m S Q
  have he (ω : ℤ → ShellField d) :
      (⨆ z : S × Q × Q, fun ω : ℤ → ShellField d ↦
        ENNReal.ofReal (continuousSolution M m z.1.val ω z.2.1.val -
          continuousSolution M m z.1.val ω z.2.2.val)) ω =
        ⨆ (ξ : Vec d) (_ : Book.Ch02.vecNorm ξ = 1) (x ∈ Q) (x' ∈ Q),
          ENNReal.ofReal (continuousSolution M m ξ ω x - continuousSolution M m ξ ω x') := by
    simp only [iSup_apply, iSup_prod, iSup_subtype, S, Set.mem_ofPred_eq]
  rw [← funext he]
  exact h

end LagrangianIntermittency
