module

public import SpontaneousStochasticity.LocalBlock.CellMatrix
public import SpontaneousStochasticity.LocalBlock.ChildGood
public import SpontaneousStochasticity.LocalBlock.MatrixAverage
import SpontaneousStochasticity.LocalBlock.TriadicColors
import SpontaneousStochasticity.LocalBlock.ChildCovariance
import SpontaneousStochasticity.LocalBlock.BadAverage
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # Independent and identically distributed matrices in a child color -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Interfaces.Dirmean

/-- Raw translates of any matrix observed in the reference child
Dirichlet window are independent and identically distributed on each
prescribed child color. In particular this applies to the truncated
matrix since its event uses the very same window. -/
theorem localBlock_childMatrices_iid {d : ℕ} (hd : 2 ≤ d) {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m k : ℤ) (hk : dirichletCellMinScale d ≤ k)
    (S : Finset (Fin d → ℤ)) (r : Fin d → ℤ)
    (hr : ∀ a ∈ S, ∀ i, a i % (3 ^ 4 : ℤ) = r i)
    (M : ShellSequence d → Mat d)
    (hM : @Measurable _ _ (Shell.lowerSigma m (openCube 0 ((3 : ℝ) ^ (m + k + 2)))) _ M) :
    let center (a : S) : Vec d := fun i => (3 : ℝ) ^ (m + k - 1) * (a.1 i : ℝ)
    let X (a : S) := M ∘ ShellField.translateSequence (center a)
    iIndepFun X P.toMeasure ∧ ∀ a, IdentDistrib (X a) M P.toMeasure P.toMeasure := by
  intro center X
  let R := (3 : ℝ) ^ (m + k + 2)
  let W := openCube (0 : Vec d) R
  let V (a : S) := openCube (center a) R
  have hr' : 0 < R := by dsimp only [R]; positivity
  have hTm (a : S) : @Measurable _ _ (Shell.lowerSigma m (V a)) (Shell.lowerSigma m W)
      (ShellField.translateSequence (center a)) := by
    have hh := localBlock_translate_lowerSigma m W (center a)
    rwa [CoarseObservables.localCutoff_translate_openCube, zero_add] at hh
  have hSa : iIndep (fun a => Shell.lowerSigma m (V a)) P.toMeasure := by
    apply Shell.iIndep_lowerSigma_of_separated hP m V
    · intro a
      change MeasurableSet (openCube (center a) R)
      rw [Classical.openCube_eq_supBall _ hr']
      exact measurableSet_ball
    · intro a b hab x y hx hy
      exact localBlock_childColors_separated hd m k hk
        (fun h => hab (Subtype.ext h)) (fun i => (hr a a.2 i).trans (hr b b.2 i).symm) x hx y hy
  have hMa : Measurable M := hM.mono (Shell.restrictionSigma_le_ambient _ _) le_rfl
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff_iIndep (fun _ => inferInstance)]
    apply iIndep_of_iIndep_of_le hSa
    intro a
    exact (hM.comp (hTm a)).comap_le
  · intro a
    have hT := Shell.measurePreserving_translate hP (center a)
    refine ⟨(hMa.comp hT.measurable).aemeasurable, hMa.aemeasurable, ?_⟩
    change Measure.map (M ∘ ShellField.translateSequence (center a)) P.toMeasure = _
    rw [← Measure.map_map hMa hT.measurable, hT.map_eq]

/-- The good-child indicator and the matrix both use the same raw
lower-shell window. The truncated matrix is therefore measurable there
before any completion. -/
theorem localBlock_truncatedCellMatrix_measurable {d : ℕ} [NeZero d] {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt γ < 1) (m k : ℤ) (hk : 2 ≤ k)
    (Cψ : ℝ) (ψ : Vec d → ℝ) (hψ : isDirichletCellBump (m + k) Cψ ψ) :
    let Q := openCube (0 : Vec d) ((3 : ℝ) ^ (m + k + 2))
    let σ := effectiveDiffusivity P hP m ν
    @Measurable _ _ (Shell.lowerSigma m Q) _
      ((localBlock_childGood hP ν Creg δ T m k hk 0).indicator
        (localBlock_cellMatrix m k ν σ Cψ ψ hψ)) := by
  intro Q σ
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m Q
  exact (localBlock_cellMatrix_measurable m k ν σ Cψ ψ hψ).indicator
    (localBlock_childGood_measurable hP ν Creg δ T hC hβ m k hk 0)

end SpontaneousStochasticity.LocalBlock
