module

public import AnomalousScaling.Root.Defs.Measurability
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Pullback.Ellipticity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Inverse ellipticities on far cubes

The outside measurability used for the degree-zero term in AZ §7, line 323.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

/-- On a far cube, the coarse lower ellipticity of the cutoff field is outside-measurable. -/
theorem measurable_lowerEllipticity_outsideSigma {d : ℕ} [NeZero d] (M : ABKModel d)
    {ν : ℝ} (hν : 0 < ν) (V : Window d) (L : ℤ)
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (l : ℤ)
    (hfar : Disjoint (rotCube R x l) (V.nbhd (rho2 d))) (s : ℝ)
    (q : Book.Ch02.MultiscaleExponent) :
    Measurable[outsideSigma M V] fun ω ↦ lowerEllipticity s q R x l (coeffField ν L ω) := by
  let : MeasurableSpace (ℤ → ShellField d) := outsideSigma M V
  have hU := rotCube_isDomain hR x l
  have hcont (ω : ℤ → ShellField d) (i j : Fin d) :
      Continuous fun y ↦ coeffField ν L ω y i j :=
    (continuous_coeffField ν L ω).matrix_elem i j
  have hmeas (y : Vec d) (hy : y ∈ closure (rotCube R x l)) (i j : Fin d) :
      Measurable fun ω ↦ coeffField ν L ω y i j := by
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hy
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦ coeffField ν L ω (u n) i j)
      (fun n ↦ measurable_coeffField_outsideSigma M ν V L
        (notMem_closure_nbhd_of_disjoint V hU.1 hfar (hu n)) i j)
      (tendsto_pi_nhds.2 fun ω ↦ ((hcont ω i j).tendsto y).comp hlim)
  exact (measurable_ellipticity_of (A := fun ω ↦ (coeffField ν L ω).toFun)
    hν hR hcont (fun ω y i j ↦ coeffField_add_swap ν L ω y i j) hmeas
    (fun ω ↦ coeffField_isUniformlyElliptic hν L ω hU.2.1) s q).1

end AnomalousScaling.Root
