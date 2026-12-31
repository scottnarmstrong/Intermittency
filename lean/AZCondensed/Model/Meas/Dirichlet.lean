module

public import AZCondensed.Model.Meas.Pullback
public import AZCondensed.Model.Series.Dirichlet
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Frozen.neZero_of_model
public import AZCondensed.Model.Basic.Domains
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The Dirichlet solution as a Borel map of the local shell coefficient. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

theorem symmPart_localCoefficient (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (ω : ℤ → ShellField d) (x : Vec d) :
    symmPart (localCoefficient M.nu z j L b ω x) = M.nu • (1 : Mat d) := by
  let A := if b then coarseShellAverage z j L ω else 0
  have hA : A.transpose = -A := by
    cases b
    · simp [A]
    · ext i k
      change volumeAverage (cube z j) (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y k i) =
        -(volumeAverage (cube z j) (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y i k))
      have he : (fun y ↦ Cutoff.finiteShellIncrement ω (min j L) L y k i) =
          fun y ↦ -Cutoff.finiteShellIncrement ω (min j L) L y i k :=
        funext fun y ↦ congrFun (congrFun (Cutoff.finiteShellIncrement_skew ω (min j L) L y) i) k
      rw [he, volumeAverage, volumeAverage, integral_neg, mul_neg]
  change symmPart (coeffField M.nu L ω x - A) = _
  calc
    _ = symmPart (coeffField M.nu L ω x) := by
      rw [symmPart_eq_smul_add_transpose, symmPart_eq_smul_add_transpose]
      let C := coeffField M.nu L ω x
      change (1 / 2 : ℝ) • (C - A + (C - A).transpose) =
        (1 / 2 : ℝ) • (C + C.transpose)
      rw [Matrix.transpose_sub, hA]
      congr 1
      abel
    _ = _ := ((shell_series_ae M).2 ω L).2 x

/-- Uniform ellipticity of a continuous coefficient with scalar symmetric part
on a bounded open set. -/
theorem uniformlyElliptic_of_continuous_scalar_symm {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) {ν : ℝ} (hν : 0 < ν)
    {b : CoeffField d} (hc : Continuous b) (hs : ∀ x, symmPart (b x) = ν • (1 : Mat d)) :
    IsUniformlyElliptic U b := by
  refine ⟨fun i j ↦ ?_, ν, hν, ae_of_all _ fun x ζ ↦ ?_⟩
  · have hcont := hc.matrix_elem i j
    obtain ⟨C, hC⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    exact memLp_top_of_bound hcont.aestronglyMeasurable C
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hC))
  · rw [← vecDot_matVecMul_symmPart, hs, smul_matVecMul, vecDot_smul_right]
    change ν * vecNormSq ζ ≤ ν * vecDot ζ ((1 : Mat d).mulVec ζ)
    rw [Matrix.one_mulVec]
    rfl

theorem uniformlyElliptic_of_ae_eq {U : Set (Vec d)} {a b : CoeffField d}
    (hab : a =ᵐ[volume.restrict U] b) (ha : IsUniformlyElliptic U a) :
    IsUniformlyElliptic U b := by
  refine ⟨fun i j ↦ (ha.1 i j).ae_eq (hab.mono fun x hx ↦ congrFun (congrFun hx i) j), ?_⟩
  obtain ⟨lam, hlam, h⟩ := ha.2
  refine ⟨lam, hlam, ?_⟩
  filter_upwards [h, hab] with x hx h'
  intro ζ
  rw [← h']
  exact hx ζ

private theorem solutionZeroTrace_ae_coeff [NeZero d] {U : Set (Vec d)}
    (hU : IsOpen U ∧ Bornology.IsBounded U) {a b : CoeffField d}
    (hab : a =ᵐ[volume.restrict U] b) (ha : IsUniformlyElliptic U a)
    (hb : IsUniformlyElliptic U b) (ξ : Vec d) (g : VectorL2 U) :
    solutionZeroTrace U hU a ha ξ g = solutionZeroTrace U hU b hb ξ g := by
  apply (eq_solution_iff U hU b hb ξ g _).2
  intro v
  rw [← (eq_solution_iff U hU a ha ξ g _).1 rfl v]
  exact integral_congr_ae (hab.mono fun x hx ↦ by simp only [hx])

/-- Borel measurability of the H¹ graph of the Dirichlet solution for an
L²-measurable coefficient family. -/
theorem measurable_solutionGraph_of_coeff [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {U : Set (Vec d)} (hU : IsOpen U ∧ Bornology.IsBounded U)
    (a : Ω → Lp (Mat d) 2 (volume.restrict U)) (ha : ∀ ω, IsUniformlyElliptic U (a ω))
    (hm : @Measurable Ω _ _ (borel _) a) (ξ : Vec d) :
    @Measurable Ω (h1GraphClosedSubmodule (U := U)) _ (borel _)
      (fun ω ↦ solutionH1Graph hU (ξ, 0, ⟨a ω, ha ω⟩)) := by
  let : MeasurableSpace (Lp (Mat d) 2 (volume.restrict U)) := borel _
  let : BorelSpace (Lp (Mat d) 2 (volume.restrict U)) := ⟨rfl⟩
  let : MeasurableSpace (VectorL2 U) := borel _
  let : BorelSpace (VectorL2 U) := ⟨rfl⟩
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let : SecondCountableTopology (Mat d) := inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hi : Measurable (fun ω ↦ (ξ, (0 : VectorL2 U), ⟨a ω, ha ω⟩) : Ω → DirichletData U) :=
    measurable_const.prodMk (measurable_const.prodMk hm.subtype_mk)
  exact (dirichlet_map_borel hU).2.comp (by rwa [← BorelSpace.measurable_eq])

/-- The coefficient representative constructed from the L² data gives the
same weak Dirichlet solution as the original continuous coefficient. -/
theorem solutionGraph_localCoefficient [NeZero d] (M : ABKModel d) (z : Vec d) (j L : ℤ)
    (b : Bool) (ω : ℤ → ShellField d) (ξ : Vec d) :
    let Q := cube z j
    let hQ : IsOpen Q ∧ Bornology.IsBounded Q := ⟨(cube_isDomain z j).1, (cube_isDomain z j).2.1⟩
    let a := localCoefficient M.nu z j L b ω
    let e := uniformlyElliptic_of_continuous_scalar_symm hQ.2 M.nu_pos
      (localCoefficient_continuous M z j L b ω) (symmPart_localCoefficient M z j L b ω)
    let h := continuous_memLp_cube (localCoefficient_continuous M z j L b ω) z j
    let T := solutionH1Graph hQ (ξ, 0, ⟨h.toLp a, uniformlyElliptic_of_ae_eq h.coeFn_toLp.symm e⟩)
    let W := solutionZeroTrace Q hQ a e ξ 0
    T.val = ((dirichletAffine hQ ξ).toScalarL2, (dirichletAffine hQ ξ).gradToHilbertVectorL2) +
      (ZeroTraceSobolev.toL2 W, ZeroTraceSobolev.gradient W) := by
  intro Q hQ a e h T W
  have he := solutionZeroTrace_ae_coeff hQ h.coeFn_toLp.symm e
    (uniformlyElliptic_of_ae_eq h.coeFn_toLp.symm e) ξ 0
  exact congrArg (fun w : ZeroTraceSobolev Q ↦
    ((dirichletAffine hQ ξ).toScalarL2, (dirichletAffine hQ ξ).gradToHilbertVectorL2) +
      (ZeroTraceSobolev.toL2 w, ZeroTraceSobolev.gradient w)) he.symm

end
end AZCondensed.Model
