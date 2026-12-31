module

public import SpontaneousStochasticity.Omit.AffineGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Spatial square-integrability of the affine gradients -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Interfaces.Energy
open scoped ENNReal

private theorem omission_affine_slice_sum_memLp {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {η : Measure (Vec d)} (p : ShellSequence d → Vec d) (F : Fin d → ShellGradientL2 P)
    (ω : ShellSequence d)
    (hω : ∀ i, MemLp (fun x => HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)) 2 η) :
    MemLp (fun x => HilbertVec.ofVec (omissionAffineGradient p F ω x)) 2 η := by
  let f (i : Fin d) : Vec d → HilbertVec d :=
    fun x => HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)
  have he (x : Vec d) : HilbertVec.ofVec (omissionAffineGradient p F ω x) = ∑ i, p ω i • f i x := by
    change HilbertVec.ofVecL d (∑ i, p ω i • blockGradientRealization (basisVec i) (F i) ω x) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  have hh (i : Fin d) : MemLp (p ω i • f i) 2 η := (hω i).const_smul (p ω i)
  have hs : MemLp (fun x => ∑ i, (p ω i • f i) x) 2 η :=
    memLp_finsetSum Finset.univ (fun i _ => hh i)
  exact hs.ae_eq (ae_of_all η fun x => (he x).symm)

/-- The basis expansion is spatially square-integrable on each fixed
finite window on one event for all its coordinates. -/
theorem omission_affine_slice_l2 {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (η : Measure (Vec d)) [IsFiniteMeasure η]
    (p : ShellSequence d → Vec d) (F : Fin d → ShellGradientL2 P) :
    ∀ᵐ ω ∂P.toMeasure, MemLp (fun x => HilbertVec.ofVec (omissionAffineGradient p F ω x)) 2 η := by
  have H (i : Fin d) : ∀ᵐ ω ∂P.toMeasure,
      MemLp (fun x => HilbertVec.ofVec (blockGradientRealization (basisVec i) (F i) ω x)) 2 η := by
    filter_upwards [ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable (F i)).measurable (Lp.memLp (F i)) η]
      with ω hω
    change MemLp ((fun _ : Vec d => HilbertVec.ofVec (basisVec i)) + shellRealization (⇑(F i)) ω) 2 η
    exact (memLp_const (HilbertVec.ofVec (basisVec i))).add hω
  exact (ae_all_iff.2 H).mono (omission_affine_slice_sum_memLp p F)

end SpontaneousStochasticity.Omit
