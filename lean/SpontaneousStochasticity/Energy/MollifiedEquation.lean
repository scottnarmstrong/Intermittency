module

public import SpontaneousStochasticity.Energy.StationaryAverage
public import SpontaneousStochasticity.Energy.FluxSquare
public import SpontaneousStochasticity.Compare.Equation
import SpontaneousStochasticity.Grad.StationarySmoothing

/-! # The mollified comparison equation on stationary L² -/

public section

namespace SpontaneousStochasticity.Energy

open MeasureTheory Homogenization Algsuperdiff.Section4.Support
open Grad Compare Interfaces.Energy
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Once the true flux is in L², the stationary weak equation places it in
the orthogonal complement of the full stationary potential space. -/
theorem block_true_flux_projection_zero
    (ν : ℝ) (κ : ShellSequence d → Vec d → Mat d) (e : Vec d) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hΦ : MemLp (shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)) 2 P.toMeasure) :
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    comparisonProjection P (hΦ.toLp Φ) = 0 := by
  intro Φ
  let J := hΦ.toLp Φ
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let L : ShellGradientL2 P →L[ℝ] ℝ := innerSL ℝ J
  have hker : V ≤ L.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ L.isClosed_ker
    apply Submodule.span_le.2
    rintro W ⟨g, ψ, B, hg, hB, hψ, hψc, he⟩
    change ⟪J, W⟫_ℝ = 0
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hF.2 g hg ⟨B, hB⟩ ψ hψ hψc)
    filter_upwards [hΦ.coeFn_toLp, he] with ω hJ hW
    rw [hJ, hW, HilbertVec.inner_def, shellSkewFlux_toVec]
    rw [show (HilbertVec.ofVec e + F ω).toVec = e + (F ω).toVec from rfl]
  have horth : J ∈ Vᗮ := (V.mem_orthogonal' J).mpr fun W hW => hker hW
  change J ∈ V.starProjection.toLinearMap.ker
  rwa [Submodule.ker_starProjection]

/-- At fixed viscosity, subtract the comparison equation from the averaged
true flux equation. The load is the averaged normalized flux minus
`(I ± Btr)` applied to the mollified affine gradient. This is the stationary
identity of sections/06-rate.tex:195–207 on its L² carrier. -/
theorem block_mollified_comparison_equation (hP : ShellLaw d γ cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν σ : ℝ) (hν : 0 < ν) (hσ : 0 < σ) (e : Vec d) (F Ft : ShellGradientL2 P) (n : ℤ)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hD : MemLp (fun ω => blockNormalizedEnergy ν σ (openCube (0 : Vec d) ((3 : ℝ) ^ n))
      (blockGradientRealization e F ω)) 64 P.toMeasure)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : Integrable ψ)
    (K : Lp (HilbertVec d →L[ℝ] HilbertVec d) ∞ P.toMeasure) (sgn : ℝ) :
    let E := Lp.const (p := 2) P.toMeasure (HilbertVec.ofVec e)
    IsComparisonSolution K sgn (sgn • shellBoundedCoefficientOperator K E) Ft →
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let hΦ := block_true_flux_memLp_two hP hκ ν σ hν hσ e F n hD
    let J := blockStationaryAverage hP ψ (hΦ.toLp Φ)
    let G := E + blockStationaryAverage hP ψ F
    let H := σ⁻¹ • J - (G + sgn • shellBoundedCoefficientOperator K G)
    IsComparisonSolution K sgn H (blockStationaryAverage hP ψ F - Ft) := by
  intro E ht Φ hΦ J G H
  let V := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  let A := shellBoundedCoefficientOperator K
  let Fm := blockStationaryAverage hP ψ F
  have hFm : Fm ∈ V := by
    rw [← Submodule.starProjection_eq_self_iff]
    change comparisonProjection P Fm = Fm
    rw [block_stationaryAverage_projection hP hψ,
      V.starProjection_eq_self_iff.mpr hF.1]
  have hJ : J ∈ Vᗮ := by
    rw [← Submodule.ker_starProjection]
    change comparisonProjection P J = 0
    dsimp only [J]
    rw [block_stationaryAverage_projection hP hψ]
    rw [block_true_flux_projection_zero ν κ e F hF hΦ]
    simp only [blockStationaryAverage, map_zero, smul_zero, integral_zero]
  have htEq : Ft + sgn • A Ft + sgn • A E ∈ Vᗮ := ht.2
  refine ⟨V.sub_mem hFm ht.1, ?_⟩
  change Fm - Ft + sgn • A (Fm - Ft) + H ∈ Vᗮ
  have heq : Fm - Ft + sgn • A (Fm - Ft) + H =
      σ⁻¹ • J - (Ft + sgn • A Ft + sgn • A E) - E := by
    change Fm - Ft + sgn • A (Fm - Ft) +
      (σ⁻¹ • J - ((E + Fm) + sgn • A (E + Fm))) = _
    rw [map_sub, map_add, smul_sub, smul_add]
    abel
  have hE : E ∈ Vᗮ := by
    refine (V.mem_orthogonal' E).mpr fun W hW => ?_
    rw [L2.inner_def]
    have he : (⇑E : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] fun _ => HilbertVec.ofVec e :=
      Lp.coeFn_const _ _ _
    rw [integral_congr_ae (he.mono fun ω hω => congrArg (fun x => inner ℝ x (W ω)) hω)]
    rw [integral_inner ((Lp.memLp W).integrable (by norm_num)),
      integral_eq_zero_of_mem_shellPotentialSpace hP hW, inner_zero_right]
  rw [heq]
  exact Vᗮ.sub_mem (Vᗮ.sub_mem (Vᗮ.smul_mem σ⁻¹ hJ) htEq) hE

end SpontaneousStochasticity.Energy
