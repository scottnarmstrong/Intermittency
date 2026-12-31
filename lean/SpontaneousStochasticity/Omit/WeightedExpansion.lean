module

public import SpontaneousStochasticity.Interfaces.Omit
public import SpontaneousStochasticity.Omit.AffineGradient
public import SpontaneousStochasticity.Omit.PairingAverages
import SpontaneousStochasticity.Omit.WeightedPairing
import SpontaneousStochasticity.Omit.AffineSlice
import SpontaneousStochasticity.Omit.Expansion
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Exact stationary readout of the expanded pairing -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Diffstat Interfaces.Omit Interfaces.Energy
open Algsuperdiff.Section4.Support
open scoped ENNReal InnerProductSpace

private theorem omission_weighted_vecDot_integrable {d : ℕ} {η : Measure (Vec d)}
    {ηf ηg : Vec d → Vec d} (hf : MemLp (fun x => HilbertVec.ofVec (ηf x)) 2 η)
    (hg : MemLp (fun x => HilbertVec.ofVec (ηg x)) 2 η)
    {χ : Vec d → ℝ} (hχ : Measurable χ) {C : ℝ} (hc : ∀ x, ‖χ x‖ ≤ C) :
    Integrable (fun x => χ x * vecDot (ηf x) (ηg x)) η := by
  have hi : Integrable (fun x => ⟪HilbertVec.ofVec (ηf x), HilbertVec.ofVec (ηg x)⟫_ℝ) η :=
    memLp_one_iff_integrable.mp ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 hf hg)
  simpa only [HilbertVec.inner_def, HilbertVec.toVec_ofVec] using
    hi.bdd_mul hχ.aestronglyMeasurable (ae_of_all _ hc)

/-- The weighted spatial expansion adds a single affine pairing and
two signed remainders to recover the stationary viscous pairing. -/
theorem omission_weighted_expansion {d : ℕ} {γ cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d γ cstar P) (ν : {v : ℝ // 0 < v}) (n : ℤ)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hk : Blocks.IsStationarySkewField P κ ρ)
    (e : Vec d) (χ : Vec d → ℝ) (hχ : Measurable χ) {C : ℝ} (hb : ∀ x, ‖χ x‖ ≤ C)
    (hhalf : volumeAverage (openCube (0 : Vec d) ((3 : ℝ) ^ n)) χ = 1 / 2)
    (p q : ShellSequence d → Vec d) (F H : Fin d → ShellGradientL2 P) :
    let U := openCube (0 : Vec d) ((3 : ℝ) ^ n)
    let g := blockGradientRealization e (stationaryCorrection hP (omission_signed_stationary_skew hk false) ν e)
    let gt := blockGradientRealization e (stationaryCorrection hP (omission_signed_stationary_skew hk true) ν e)
    let ga := omissionAffineGradient p F
    let gat := omissionAffineGradient q H
    let fa := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (ga ω x) (gat ω x))
    let f₁ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (g ω x - ga ω x) (gat ω x))
    let f₂ := fun ω => ν.1 * volumeAverage U (fun x => χ x * vecDot (gt ω x - gat ω x) (g ω x))
    Integrable fa P.toMeasure → Integrable f₁ P.toMeasure → Integrable f₂ P.toMeasure →
      omittedStationaryPairing hP hk ν e =
        2 * (∫ ω, fa ω ∂P.toMeasure) + 2 * (∫ ω, f₁ ω ∂P.toMeasure) + 2 * (∫ ω, f₂ ω ∂P.toMeasure) := by
  intro U g gt ga gat fa f₁ f₂ hfa hf₁ hf₂
  let η := normalizedVolumeMeasureOn U
  let : IsProbabilityMeasure η := omission_normalized_cube_prob d n
  let A := stationaryCorrection hP (omission_signed_stationary_skew hk false) ν e
  let B := stationaryCorrection hP (omission_signed_stationary_skew hk true) ν e
  let Af := stationaryFullGradient P e A
  let Bf := stationaryFullGradient P e B
  have he : ν.1 * ⟪Af, Bf⟫_ℝ = omittedStationaryPairing hP hk ν e := by
    dsimp only [Af, Bf, A, B, omittedStationaryPairing]
    rw [omission_signed_correction_eq hP hk ν e false, omission_signed_correction_eq hP hk ν e true]
    rfl
  have hmean : (∫ x, χ x ∂η) = 1 / 2 := (omission_integral_window_eq n χ).trans hhalf
  have Hpair := omission_weighted_stationary_pairing hP η χ hχ hb hmean Af Bf ν
  let f := fun ω x => χ x * (ν.1 * vecDot (shellRealization Af ω x).toVec (shellRealization Bf ω x).toVec)
  have hAf := Measure.ae_ae_eq_of_ae_eq_uncurry (ae_shellRealization_congr hP η (ae_stationaryFullGradient_apply e A))
  have hBf := Measure.ae_ae_eq_of_ae_eq_uncurry (ae_shellRealization_congr hP η (ae_stationaryFullGradient_apply e B))
  have hspatial : ∀ᵐ ω ∂P.toMeasure, (∫ x, f ω x ∂η) = fa ω + f₁ ω + f₂ ω := by
    filter_upwards [hAf, hBf, omission_affine_slice_l2 hP η p F, omission_affine_slice_l2 hP η q H,
      ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable A).measurable (Lp.memLp A) η,
      ae_memLp_two_shellRealization hP (Lp.stronglyMeasurable B).measurable (Lp.memLp B) η] with ω ha hb' hp' hq' hA hB
    have hg : MemLp (fun x => HilbertVec.ofVec (g ω x)) 2 η := (memLp_const (HilbertVec.ofVec e)).add hA
    have hgt : MemLp (fun x => HilbertVec.ofVec (gt ω x)) 2 η := (memLp_const (HilbertVec.ofVec e)).add hB
    let y := fun x => χ x * vecDot (ga ω x) (gat ω x)
    let y₁ := fun x => χ x * vecDot (g ω x - ga ω x) (gat ω x)
    let y₂ := fun x => χ x * vecDot (gt ω x - gat ω x) (g ω x)
    have hy : Integrable y η := omission_weighted_vecDot_integrable hp' hq' hχ hb
    have hy₁ : Integrable y₁ η := omission_weighted_vecDot_integrable (hg.sub hp') hq' hχ hb
    have hy₂ : Integrable y₂ η := omission_weighted_vecDot_integrable (hgt.sub hq') hg hχ hb
    have hsum : f ω =ᵐ[η] fun x => ν.1 * (y x + y₁ x + y₂ x) := by
      filter_upwards [ha, hb'] with x hx hx'
      have hD := omission_pairing_expansion (g ω x) (ga ω x) (g ω x - ga ω x)
        (gt ω x) (gat ω x) (gt ω x - gat ω x) (by abel) (by abel)
      rw [vecDot_comm (g ω x) (gt ω x - gat ω x)] at hD
      change χ x * (ν.1 * vecDot (shellRealization Af ω x).toVec (shellRealization Bf ω x).toVec) = _
      rw [hx, hx']
      change χ x * (ν.1 * vecDot (g ω x) (gt ω x)) = _
      rw [hD]
      dsimp only [y, y₁, y₂]
      ring
    rw [integral_congr_ae hsum, integral_const_mul]
    change ν.1 * (∫ x, ((y + y₁) + y₂) x ∂η) = _
    rw [integral_add' (hy.add hy₁) hy₂, integral_add' hy hy₁,
      omission_integral_window_eq, omission_integral_window_eq, omission_integral_window_eq]
    change ν.1 * (_ + _ + _) = ν.1 * _ + ν.1 * _ + ν.1 * _
    ring
  rw [← he, Hpair.2, integral_congr_ae hspatial]
  change 2 * (∫ ω, ((fa + f₁) + f₂) ω ∂P.toMeasure) = _
  rw [integral_add' (hfa.add hf₁) hf₂, integral_add' hfa hf₁]
  ring

end SpontaneousStochasticity.Omit
