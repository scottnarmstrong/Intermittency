module

public import AnomalousScaling.FirstOrder.OneShell3.Probability
public import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Fresh.Shell.Average
import AnomalousScaling.Block.Block.Resample

/-!
# Conditioning with two shell copies

The shell coordinates above the base scale, together with the two independent
copies, are independent of the original coordinates up to the base scale.
The finite sum for the fresh datum is measurable in the upper coordinates.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.FirstOrder

/-- On the product carrying the shell copies, the upper coordinates and
the copies are jointly independent of the lower coordinates. -/
theorem oneShell_band_indep_prod {d : ℕ} (M : ABKModel d) (L' : ℤ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] :
    IndepFun (fun p : (ℤ → ShellField d) × Ω ↦
        ((fun l : Set.Ioi L' ↦ p.1 l), p.2))
      (fun (p : (ℤ → ShellField d) × Ω) (l : Set.Iic L') ↦ p.1 l) (M.P.toMeasure.prod μ) := by
  let U := fun (ω : ℤ → ShellField d) (l : Set.Ioi L') ↦ ω l
  let B := fun (ω : ℤ → ShellField d) (l : Set.Iic L') ↦ ω l
  have hm : ∀ l, Measurable fun ω : ℤ → ShellField d ↦ ω l := measurable_pi_apply
  have hdis : Disjoint (Set.Ioi L') (Set.Iic L') :=
    Set.disjoint_left.2 fun _ hu hb ↦ (not_le_of_gt (Set.mem_Ioi.1 hu)) (Set.mem_Iic.1 hb)
  let F (l : ℤ) := MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance
  have hind := indep_iSup_of_disjoint (m := F) (fun l ↦ (hm l).comap_le)
    M.shellPrefix.independent.iIndep hdis
  have hU : Measurable[⨆ l ∈ Set.Ioi L', F l] U := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
    exact (comap_measurable (fun ω : ℤ → ShellField d ↦ ω l.1)).mono
      (le_iSup₂_of_le l.1 l.2 le_rfl) le_rfl
  have hB : Measurable[⨆ l ∈ Set.Iic L', F l] B := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun l ↦ ?_
    exact (comap_measurable (fun ω : ℤ → ShellField d ↦ ω l.1)).mono
      (le_iSup₂_of_le l.1 l.2 le_rfl) le_rfl
  have hind' : IndepFun U B M.P.toMeasure := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le hind hU.comap_le hB.comap_le)
  exact os3_indepFun_prod (ρ := μ) (f := U) (g := B)
    (Measurable.of_eval fun l ↦ hm l.1) (Measurable.of_eval fun l ↦ hm l.1) hind'

/-- The finite fresh sum is measurable with respect to any σ-algebra
that sees the shells in the band ((L,m]). -/
theorem oneShell_band_measurable_osaT {d : ℕ} [NeZero d] {Ω : Type*} {G : MeasurableSpace Ω}
    (M : ABKModel d) {n L' L m : ℤ} (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : Ω → ℤ → ShellField d)
    (hω : ∀ l ∈ Finset.Ioc L m, Measurable[G] fun p ↦ ω p l) :
    Measurable[G] fun p ↦ osaT M i m (ω p) := by
  have h := osa_inner hs i
  refine Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ ?_
  simp only [osaT, Matrix.sum_apply]
  refine Finset.measurable_fun_sum _ fun l hl ↦ ?_
  simp only [AnomalousScaling.Block.blkShellTerm, Matrix.smul_apply, smul_eq_mul]
  exact ((AnomalousScaling.Fresh.measurable_average_oneShellMatrix (cube_isDomain _ m) h.1 h.2.1 h.2.2
    a b).comp (hω l hl)).const_mul _

end AnomalousScaling.FirstOrder
