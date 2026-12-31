module

public import SpontaneousStochasticity.Interfaces.Fixed
import SpontaneousStochasticity.Fixed.FieldShellMeasurable
import SpontaneousStochasticity.Grad.StationaryMeanFlux
import SpontaneousStochasticity.Grad.SkewFieldFlux

/-! # The stationary gradients and mean identities for the admitted fields -/

public section

namespace SpontaneousStochasticity.Fixed

open Algsuperdiff.Frozen.Assumptions (ShellField)
open Homogenization MeasureTheory Grad Filter
open scoped ENNReal InnerProductSpace Topology

/-- The two stationary gradient corrections exist uniquely in their
entering-shell σ-algebra, with the same deterministic slope. -/
theorem fixed_field_stationary_pair {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) {m r : ℤ}
    {κ : ShellSequence d → Vec d → Mat d} {G : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi}}
    (hfield : Interfaces.Fixed.isFixedCutoffField γ m r κ G)
    (hκ : Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ r)) (e : Vec d) :
    let a (ω : ShellSequence d) := ν.1 • (1 : Mat d) + κ ω 0
    ∃ F Ft : ShellGradientL2 P,
      IsShellStationaryGradient P a e F ∧ IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft ∧
      (∀ W : ShellGradientL2 P, IsShellStationaryGradient P a e W → W = F) ∧
      (∀ W : ShellGradientL2 P, IsShellStationaryGradient P (fun ω => (a ω).transpose) e W → W = Ft) ∧
      F ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure ∧
      Ft ∈ lpMeas (HilbertVec d) ℝ G.1 2 P.toMeasure := by
  obtain ⟨hshift, hm⟩ := fixed_field_entering_shells hfield
  obtain ⟨F, hF, hFu, hFm, _, _⟩ :=
    existsUnique_shell_stationary_gradient hP G hshift hκ (hm 0) ν.1 ν.2 e
  obtain ⟨Ft, hFt, hFtu, hFtm, _, _⟩ :=
    existsUnique_shell_adjoint_stationary_gradient hP G hshift hκ (hm 0) ν.1 ν.2 e
  exact ⟨F, Ft, hF, hFt, hFu, hFtu, mem_lpMeas_iff_aestronglyMeasurable.mpr hFm,
    mem_lpMeas_iff_aestronglyMeasurable.mpr hFtm⟩

/-- For a unit slope, the mean-flux identification implies the scalar
stationary energy identity. The flux integral is a genuine Bochner integral. -/
theorem fixed_unit_stationary_flux_energy {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) {ρ : ℝ}
    {κ : ShellSequence d → Vec d → Mat d} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) (he : vecNormSq e = 1) (F : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F)
    (hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν hκ)) atTop (𝓝 0)) :
    let g (ω : ShellSequence d) := HilbertVec.ofVec e + F ω
    let j (ω : ShellSequence d) := HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + κ ω 0) (g ω).toVec)
    let s := shellEffectiveConductivity (shellSkewCoeffLaw P ν hκ)
    Integrable j P.toMeasure ∧ (∫ ω, j ω ∂P.toMeasure) = s • HilbertVec.ofVec e ∧
      ν.1 * (∫ ω, ‖g ω‖ ^ 2 ∂P.toMeasure) = s := by
  intro g j s
  have hG : MemLp g 2 P.toMeasure := (memLp_const (HilbertVec.ofVec e)).add (Lp.memLp F)
  have heq : j = shellSkewFlux ν κ g := by
    funext ω
    change HilbertVec.ofVec (matVecMul (ν.1 • (1 : Mat d) + κ ω 0) (g ω).toVec) = _
    rw [← shellSkewFlux_toVec ν κ g ω, HilbertVec.ofVec_toVec]
  have hflux := shell_stationary_meanFlux_eq hP hκ ν.1 ν.2 e F hF hlim
  have hen := shell_stationary_gradient_energy hP hκ ν.1 e F hF
  change _ = ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν κ e F⟫_ℝ at hen
  have he₁ : ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ = 1 := by
    rw [HilbertVec.inner_def, HilbertVec.toVec_ofVec]
    exact he
  rw [hflux, real_inner_smul_right, he₁, mul_one] at hen
  rw [heq]
  have hi : Integrable (shellSkewFlux ν κ g) P.toMeasure := by
    simpa only [ENNReal.ofReal_one, memLp_one_iff_integrable] using
      memLp_shellSkewFlux hκ ν hG (q := 1) le_rfl one_lt_two
  exact ⟨hi, hflux, hen⟩

end SpontaneousStochasticity.Fixed
