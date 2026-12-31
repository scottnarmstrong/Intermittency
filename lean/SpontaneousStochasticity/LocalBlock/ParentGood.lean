module

public import SpontaneousStochasticity.LocalBlock.ChildGood
import SpontaneousStochasticity.Classical.CubeGeometry

/-! # The common lower-shell event for the parent -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization

/-- The extra defect cube lies inside the parent test window. -/
theorem localBlock_parent_inner_window {d : ℕ} (z : Vec d) (n : ℤ) :
    openCube z ((3 : ℝ) ^ (n + 1)) ⊆ openCube z ((3 : ℝ) ^ (n + 3)) := by
  rw [Classical.openCube_eq_supBall _ (by positivity),
    Classical.openCube_eq_supBall _ (by positivity)]
  exact Metric.ball_subset_ball
    (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by norm_num))

/-- The good-parent event in sections/05-contraction.tex:478. The child
tests retain their individual raw versions. The extra defect and
ellipticity tests read the parent's raw cutoff. -/
@[expose] noncomputable def localBlock_parentGood {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ)
    (m k : ℤ) (hk : 2 ≤ k) (n2 : ℤ) (z : Vec d) (Z : Finset (Vec d)) :
    Set (ShellSequence d) := by
  let W := openCube z ((3 : ℝ) ^ (n2 + 3))
  letI : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n2 + 3) z)
  let σ := effectiveDiffusivity P hP m ν
  exact (localBlock_goodDefectSet W (n2 + 1) z (localBlock_parent_inner_window z n2) m ν σ δ ∩
    localBlock_goodEllipticitySet W (n2 + 3) z le_rfl m ν σ T) ∩
      ⋂ y ∈ Z, localBlock_childGood hP ν Creg δ T m k hk y

/-- All of a parent's good conditions are measurable on that window
provided the child windows are contained in it. -/
theorem localBlock_parentGood_measurable {d : ℕ} [NeZero d] {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (Creg δ T : ℝ) (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1)
    (m k : ℤ) (hk : 2 ≤ k) (n2 : ℤ) (z : Vec d) (Z : Finset (Vec d))
    (hZ : ∀ y ∈ Z, openCube y ((3 : ℝ) ^ (m + k + 2)) ⊆ openCube z ((3 : ℝ) ^ (n2 + 3))) :
    @MeasurableSet _ (Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (n2 + 3))))
      (localBlock_parentGood hP ν Creg δ T m k hk n2 z Z) := by
  let W := openCube z ((3 : ℝ) ^ (n2 + 3))
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m W
  let : CompactSpace (closure W) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (n2 + 3) z)
  have hW : W.Nonempty := by
    refine ⟨z, ?_⟩
    rw [show W = openCube z ((3 : ℝ) ^ (n2 + 3)) from rfl,
      Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  have hD := (localBlock_goodCoarseSets_measurable W hW (n2 + 1) z
    (localBlock_parent_inner_window z n2) m ν (effectiveDiffusivity P hP m ν) δ T).1
  have hE := (localBlock_goodCoarseSets_measurable W hW (n2 + 3) z le_rfl
    m ν (effectiveDiffusivity P hP m ν) δ T).2
  refine (hD.inter hE).inter (Z.measurableSet_biInter fun y hy => ?_)
  exact Shell.restrictionSigma_mono le_rfl (hZ y hy) _
    (localBlock_childGood_measurable hP ν Creg δ T hC hβ m k hk y)

end SpontaneousStochasticity.LocalBlock
