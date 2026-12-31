module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import Homogenization.Sobolev.L2Ambient
import Algsuperdiff.Section4.Provider.ExcessDecay.SandwichNondegeneracy

/-!
# Measurability of restricted gradient energies

Restriction in the Hilbert L² carrier is continuous. Its norm gives the
normalized gradient norm after division by the square root of the volume.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Block

/-- The energy on a subdomain of a measurable Hilbert-L² family. -/
theorem blk_measurable_foEnergy {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {V W : Set (Vec d)} (hWV : W ⊆ V) (σ ν : ℝ)
    {G : Ω → Vec d → Vec d} {g : Ω → HilbertVectorL2 V} (hg : StronglyMeasurable g)
    (hG : ∀ ω, g ω =ᵐ[volume.restrict V] hilbertifyVecField (G ω)) :
    Measurable (fun ω ↦ FirstOrder.foEnergy σ ν W (G ω)) := by
  let μ : Measure (Vec d) := volume.restrict V
  have hμ : μ.restrict W = volume.restrict W := Measure.restrict_restrict_of_subset hWV
  let T := LpToLpRestrictCLM (Vec d) (HilbertVec d) ℝ μ 2 W
  have he (ω : Ω) : normalizedL2On W (fun z ↦ vecNorm (G ω z)) =
      ‖T (g ω)‖ / Real.sqrt ((volume W).toReal) := by
    have hh := LpToLpRestrictCLM_coeFn ℝ W (g ω)
    have hF : MemLp (g ω) 2 (volume.restrict W) :=
      (Lp.memLp (g ω)).mono_measure (Measure.restrict_mono hWV le_rfl)
    have hGa : (fun z ↦ ‖g ω z‖) =ᵐ[volume.restrict W] fun z ↦ vecNorm (G ω z) := by
      have h := ae_restrict_of_ae_restrict_of_subset hWV (hG ω)
      filter_upwards [h] with z hz
      exact congrArg norm hz
    have hF' : MemLp (fun z ↦ vecNorm (G ω z)) 2 (volume.restrict W) :=
      hF.norm.ae_eq hGa
    rw [normalizedL2On_eq_toReal_eLpNorm_div hF', Lp.norm_def, eLpNorm_congr_ae hh, hμ,
      ← eLpNorm_norm (hf := hF.aestronglyMeasurable), eLpNorm_congr_ae hGa]
  simp_rw [FirstOrder.foEnergy, he]
  exact ((T.continuous.comp_stronglyMeasurable hg).norm.measurable.div_const _).const_mul _ |>.const_mul _

end AnomalousScaling.Block
