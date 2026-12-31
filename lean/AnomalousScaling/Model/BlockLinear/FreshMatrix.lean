module

public import AnomalousScaling.Model.BlockLinear.Linearity
public import Homogenization.CoarseGraining.Definitions
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition

/-!
# The fresh matrix

The gradient correction in AZ Definition 3.5(b) (03-renormalization.tex:91–94)
has a linear average because the fresh forcing is linear in the boundary slope.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Model

variable {d : ℕ} {U : Set (Vec d)}

private theorem existsUnique_averageCorrectionMatrix [NeZero d]
    (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) {D : Set (Vec d)} (hDU : D ⊆ U)
    (g : Vec d → VectorL2 U) (hg : ∀ (c : ℝ) ξ η, g (c • ξ + η) = c • g ξ + g η) :
    ∃! T : Mat d, ∀ ξ, matVecMul T ξ =
      volumeAverageVec D (fun y => solutionGrad U hU a ha ξ (g ξ) y - ξ) := by
  let G := (hilbertVectorL2ToVectorL2 (U := U)).comp ZeroTraceSobolev.gradient
  let A (ξ : Vec d) := G (solutionZeroTrace U hU a ha ξ (g ξ))
  have havg (ξ : Vec d) :
      volumeAverageVec D (fun y => solutionGrad U hU a ha ξ (g ξ) y - ξ) =
        volumeAverageVec D (A ξ) := by
    simp only [solutionGrad, add_sub_cancel_left]
    rfl
  simp only [havg]
  apply existsUnique_mulVec_of_smul_add
  intro c ξ η
  have hlin : A (c • ξ + η) = c • A ξ + A η := by
    dsimp only [A]
    rw [hg, solutionZeroTrace_smul_add hU ha, map_add, map_smul]
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.1.measure_lt_top.ne
  have hint (ζ : Vec d) (i : Fin d) : IntegrableOn (fun x => A ζ x i) D :=
    IntegrableOn.mono_set
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_memLp'
        (Lp.memLp (A ζ))).integrable one_le_two) hDU
  have hae : A (c • ξ + η) =ᵐ[volume.restrict U] fun x => c • A ξ x + A η x := by
    rw [hlin]
    filter_upwards [Lp.coeFn_add (c • A ξ) (A η), Lp.coeFn_smul c (A ξ)] with x hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply]
  funext i
  simp only [volumeAverageVec, volumeAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hi : (fun x => A (c • ξ + η) x i) =ᵐ[volume.restrict D]
      fun x => c * A ξ x i + A η x i := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDU hae] with x hx
    exact congrFun hx i
  rw [integral_congr_ae hi, integral_add ((hint ξ i).const_mul c) (hint η i), integral_const_mul]
  ring

open scoped Classical in
/-- Well-definedness of the fresh matrix, with the ellipticity and forcing typing supplied. -/
theorem existsUnique_freshMatrix (M : ABKModel d) (x : Vec d) (l : ℤ) (g : ℕ)
    (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D)
    (ω : ℤ → ShellField d)
    (ha : IsUniformlyElliptic (cube x l) (fun _ => (Annealed.sigmaBar M (l - g)).1 • (1 : Mat d))) :
    let k (m : ℤ) : Vec d → Mat d :=
      if h : Cutoff.LowerTailGood ω then ⇑(Cutoff.cutoff m ⟨ω, h⟩) else 0
    ∀ hmem : ∀ ξ : Vec d, MemLp (fun y => matVecMul (k l y - k (l - g) y) ξ) 2
      (volume.restrict (cube x l)),
    have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
    ∃! T : Mat d, ∀ ξ, matVecMul T ξ = volumeAverageVec D (fun y =>
      solutionGrad (cube x l) (cube_isDomain x l)
        (fun _ => (Annealed.sigmaBar M (l - g)).1 • (1 : Mat d)) ha ξ ((hmem ξ).toLp _) y - ξ) := by
  dsimp only
  intro hmem
  have : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  apply existsUnique_averageCorrectionMatrix (cube_isDomain x l) ha hD.2.1
  intro c ξ η
  apply Lp.ext
  filter_upwards [(hmem (c • ξ + η)).coeFn_toLp, (hmem ξ).coeFn_toLp, (hmem η).coeFn_toLp,
    Lp.coeFn_add (c • (hmem ξ).toLp _) ((hmem η).toLp _),
    Lp.coeFn_smul c ((hmem ξ).toLp _)] with y hsum hξ hη hadd hsmul
  rw [hsum, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hξ, hη]
  exact (Matrix.mulVec_add ..).trans (congrArg (· + _) (Matrix.mulVec_smul ..))

end AnomalousScaling.Model
