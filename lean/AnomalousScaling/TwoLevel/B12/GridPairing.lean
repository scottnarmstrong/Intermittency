module

public import AnomalousScaling.TwoLevel.B12.ShellCellSum
public import Homogenization.Geometry.TriadicPartition
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# Summing dipole pairings over the parent grid

The shell-scale cells partition the open parent cube up to a null set.
Their weighted masses use the centred grid of the dipole estimate.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.SubGaussian
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- The shell-scale grid partitions the open parent cube up to a null set. -/
theorem twoLevel_parentGrid_partition {m k : ℤ} (hk : k ≤ m) :
    let s := (descendantsAtScale (originCube d m) k).image TriadicCube.index
    let cell (z : Fin d → ℤ) := openCubeSet (⟨k, z⟩ : TriadicCube d)
    (s : Set (Fin d → ℤ)).PairwiseDisjoint cell ∧
      (∀ z ∈ s, cell z ⊆ openCubeSet (originCube d m)) ∧
      openCubeSet (originCube d m) =ᵐ[volume] ⋃ z ∈ s, cell z := by
  intro s cell
  have hs (z : Fin d → ℤ) : z ∈ s ↔ z ∈ cellIndex d k m := by
    refine Finset.mem_image.trans ⟨?_, fun hz ↦
      ⟨⟨k, z⟩, mem_descendantsAtScale_of_cellIndex hk hz, rfl⟩⟩
    rintro ⟨R, hR, rfl⟩
    exact ((Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff hk R).1
      hR).2
  obtain ⟨hdisj, hsub, hae⟩ := cube_cellPartition hk (0 : Vec d)
  have hc (z : Fin d → ℤ) : cube ((0 : Vec d) + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k = cell z := by
    rw [zero_add]
    exact (openCubeSet_eq_cube ⟨k, z⟩).symm
  have h0 : cube (0 : Vec d) m = openCubeSet (originCube d m) := zero_vadd _ _
  simp only [hc, h0] at hdisj hsub hae
  have hu : (⋃ z ∈ cellIndex d k m, cell z) = ⋃ z ∈ s, cell z := by simp only [hs]
  exact ⟨fun y hy z hz h ↦ hdisj ((hs y).1 hy) ((hs z).1 hz) h,
    fun z hz ↦ hsub z ((hs z).1 hz), hu ▸ hae⟩

/-- Integrating on the parent is summing the integrals on its shell-scale grid. -/
theorem integral_twoLevel_parentGrid {m k : ℤ} (hk : k ≤ m) {f : Vec d → ℝ}
    (hf : IntegrableOn f (openCubeSet (originCube d m))) :
    ∫ x in openCubeSet (originCube d m), f x =
      ∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
        ∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), f x := by
  obtain ⟨hdisj, hsub, hae⟩ := twoLevel_parentGrid_partition (d := d) hk
  rw [setIntegral_congr_set hae, integral_biUnion_finset _
    (fun z _ ↦ (isOpen_openCubeSet _).measurableSet) hdisj fun z hz ↦ hf.mono_set (hsub z hz)]

/-- Conditional concentration for a full parent-cube pairing, with its grid of localization
masses. The constant depends only on dimension. -/
theorem exists_condPsi2Le_twoLevel_parentPairing (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (m k : ℤ), k ≤ m →
      ∀ (G : MeasurableSpace (ℤ → ShellField d)), G ≤ MeasurableSpace.pi →
      Indep (_mΩ := MeasurableSpace.pi) G
        (MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)
        (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) →
      let U := openCubeSet (originCube d m)
      ∀ (g : Vec d → Vec d), Measurable g →
      ∀ (F : (ℤ → ShellField d) × Vec d → Vec d), Measurable[G.prod inferInstance] F →
        (∀ ω, IntegrableOn (fun x ↦ vecNorm (g x) * vecNorm (F (ω, x))) U) →
        (∀ ω, IntegrableOn (fun x ↦ vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) U) →
        CondPsi2Le (mΩ := MeasurableSpace.pi)
          (fun ω ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x))))
          (fun ω ↦ C * (3 : ℝ) ^ (γ * k) * √(∑ z ∈ (descendantsAtScale (originCube d m) k).image TriadicCube.index,
            (∫ x in openCubeSet (⟨k, z⟩ : TriadicCube d), vecNorm (g x) * vecNorm (F (ω, x))) ^ 2))
          G (@ProbabilityMeasure.toMeasure _ MeasurableSpace.pi M.P) := by
  obtain ⟨C, hC, h⟩ := exists_condPsi2Le_twoLevel_shellCellSum d
  refine ⟨C, hC, ?_⟩
  intro M γ cstar hM m k hk G hG hind U g hg F hF hi hp
  let s := (descendantsAtScale (originCube d m) k).image TriadicCube.index
  let A (z : Fin d → ℤ) := openCubeSet (⟨k, z⟩ : TriadicCube d)
  have hsubset (z : Fin d → ℤ) (hz : z ∈ s) : A z ⊆ U :=
    (twoLevel_parentGrid_partition hk).2.1 z hz
  have hc := h M γ cstar hM k G hG hind s A
    (fun z _ ↦ (isOpen_openCubeSet ⟨k, z⟩).measurableSet)
    (fun z _ ↦ (openCubeSet_eq_cube ⟨k, z⟩).subset)
    g hg F hF (fun ω z hz ↦ (hi ω).mono_set (hsubset z hz))
  have he (ω : ℤ → ShellField d) :
      ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x))) =
        ∑ z ∈ s, ∫ x in A z, vecDot (g x) (matVecMul (ω k x) (F (ω, x))) :=
    integral_twoLevel_parentGrid hk (hp ω)
  rw [show (fun ω : ℤ → ShellField d ↦ ∫ x in U, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) =
    (fun ω ↦ ∑ z ∈ s, ∫ x in A z, vecDot (g x) (matVecMul (ω k x) (F (ω, x)))) from funext he]
  exact hc

end AnomalousScaling.TwoLevel
