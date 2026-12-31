module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Weighted.Basic.Homogeneity
import AnomalousScaling.Weighted.Defs.Continuity

/-!
# The maximal observable controls cell moments

`sections/08-exponents.tex:140–142` and `:154`, fact (M1).
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace IntermittentField

/-- Fact (M1): the cell moment of a homogeneous solution on a window is bounded by the
(p)-th power of its normalized oscillation times the maximal observable up to the top cutoff.
The same bound holds for rotated windows, with the observation vector rotated as in AZ. -/
theorem exmax_M1 {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ)
    {n l' top : ℤ} {w : Window d} (hn : n + 2 ≤ w.scale)
    (hl' : w.scale ≤ l') (htop : l' ≤ top)
    {e' : Vec d} (he' : e' ≠ 0) {p : ℝ} (hp : 0 < p) (ω : ℤ → ShellField d)
    (u : H1Function w.carrier)
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu l' ω) w.carrier u (fun _ ↦ 0)) :
    ENNReal.ofReal (windowCellMoment n e' p w u.grad) ≤
      ENNReal.ofReal (cubeOscillation w.carrier w.scale u.toFun) ^ p *
        flatObservable (sigmaBar M) Cδ M.nu n e' p top w ω := by
  have ha := coeffField_isUniformlyElliptic M.nu_pos l' ω (isDomain_window w).2.1
  have hadm : IsAdmissiblePair w (coeffField M.nu l' ω) u (fun _ ↦ 0) := ⟨MemLp.zero, hu⟩
  have hsize : normalizedSize (sigmaBar M) Cδ w.scale w.carrier u.toFun (fun _ ↦ 0) =
      ENNReal.ofReal (cubeOscillation w.carrier w.scale u.toFun) := by
    have hseminorm : holderHalfSeminorm w.carrier (fun _ : Vec d ↦ (0 : Vec d)) = 0 := by
      refine le_antisymm (iInf₂_le_of_le _ Filter.EventuallyEq.rfl
        (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ le_of_eq ?_)) zero_le
      simp [vecNorm]
    rw [normalizedSize, sizeDelta, hseminorm, mul_zero, mul_zero, add_zero]
  have hbound := ofReal_windowCellMoment_le_maximalObservable (sigmaBar M) Cδ he' hp hn ha hadm
  rw [hsize] at hbound
  exact hbound.trans (mul_le_mul_right (Finset.le_sup (f := fun l ↦
    maximalObservable (sigmaBar M) Cδ n e' p w (coeffField M.nu l ω))
    (Finset.mem_Icc.mpr ⟨hl', htop⟩)) _)

end IntermittentField
