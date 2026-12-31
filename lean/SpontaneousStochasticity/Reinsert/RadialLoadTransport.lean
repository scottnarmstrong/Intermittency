module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Radial.Translation
import SpontaneousStochasticity.Classical.CubeGeometry
import Mathlib.MeasureTheory.Measure.Prod

/-! # The fractional load in the physical radial comparison -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup Radial FractionalNecas
open scoped ENNReal

private theorem reinsertion_measurable_norm_two {Ω X F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] (η : Measure X) [SFinite η]
    {K : Ω → X → F} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun ω => eLpNorm (K ω) 2 η) := by
  have he (ω : Ω) : eLpNorm (K ω) 2 η =
      (∫⁻ x, ‖K ω x‖ₑ ^ (2 : ℝ) ∂η) ^ (1 / 2 : ℝ) := by
    have hm : Measurable (K ω) := hK.comp measurable_prodMk_left
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)
      hm.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [he]
  exact ((hK.enorm.pow_const (2 : ℝ)).lintegral_prod_right' (ν := η)).pow_const (1 / 2 : ℝ)

private theorem reinsertion_measurable_fractional_kernel {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {g : Ω → Vec d → Vec d} (hg : Measurable (Function.uncurry g))
    (s : FractionalOrder) :
    Measurable (Function.uncurry (fun ω => cubeEuclideanWspKernel s FiniteLpExponent.two (g ω))) := by
  let X := Ω × (Vec d × Vec d)
  let a : X → Vec d := fun x => x.2.1
  let b : X → Vec d := fun x => x.2.2
  have ha : Continuous (Prod.fst : Vec d × Vec d → Vec d) := continuous_fst
  have hb : Continuous (Prod.snd : Vec d × Vec d → Vec d) := continuous_snd
  have hD : Continuous (fun x : Vec d × Vec d => euclideanDist x.1 x.2) := by
    simp only [euclideanDist_eq_norm_sub_ofVec]
    exact (((HilbertVec.ofVecL d).continuous.comp ha).sub
      ((HilbertVec.ofVecL d).continuous.comp hb)).norm
  have h₁ : Measurable (fun x : X => g x.1 (a x)) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun x : X => g x.1 (b x)) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  change Measurable (fun x : X => (euclideanDist (a x) (b x) ^
      (-(s.1 + (d : ℝ) / FiniteLpExponent.two.exponent.toReal))) •
        HilbertVec.ofVec (g x.1 (a x) - g x.1 (b x)))
  exact (hD.measurable.comp measurable_snd |>.pow_const _).smul
    ((HilbertVec.ofVecL d).continuous.measurable.comp (h₁.sub h₂))

private theorem reinsertion_fractional_eq_physical {d : ℕ} (z : Vec d) (j : ℤ)
    (g : Vec d → Vec d) :
    let η := (necasCubeMeasure z ((3 : ℝ) ^ j)).prod (volume.restrict (openCube z ((3 : ℝ) ^ j)))
    let K := cubeEuclideanWspKernel ⟨3 / 8, by norm_num, by norm_num⟩ FiniteLpExponent.two g
    AEStronglyMeasurable K η → blockFractionalSeminorm z j g = eLpNorm K 2 η := by
  intro η K hK
  unfold blockFractionalSeminorm cubeEuclideanWspESeminorm
  rw [FiniteLpExponent.two_exponent, ← radial_translate_gagliardo_kernel]
  exact eLpNorm_comp_measurePreserving hK (radial_translate_gagliardo_measure z j)

/-- Translated radial comparison uses the fractional part of the same
two-seminorm load estimate as sections/05-contraction.tex:321,331,346.
The physical norm has the same probability exponent, including 40/3
for the first correction and 24/5 for the even correction. -/
theorem reinsertion_radial_load_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} (m j : ℤ) (z : Vec d) (σ β : ℝ) (hσ : 0 < σ)
    (g : Ω → Vec d → Vec d) :
    let r := (3 : ℝ) ^ j
    let U := openCube z r
    let s : FractionalOrder := ⟨3 / 8, by norm_num, by norm_num⟩
    let K := fun ω => cubeEuclideanWspKernel s FiniteLpExponent.two (g ω)
    let η := (necasCubeMeasure z r).prod (volume.restrict U)
    let L := fun ω => (ENNReal.ofReal σ)⁻¹ *
      ENNReal.ofReal (Real.rpow 3 (3 / 8 * (j : ℝ))) * eLpNorm (K ω) 2 η
    let N := fun ω => ENNReal.ofReal σ⁻¹ *
      (ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g ω) +
      ENNReal.ofReal ((3 : ℝ) ^ ((3 / 8 : ℝ) * (j : ℝ))) * blockFractionalSeminorm z j (g ω))
    Measurable (Function.uncurry g) → MemLp N p μ →
      MemLp L p μ ∧ eLpNorm L p μ ≤ eLpNorm N p μ := by
  intro r U s K η L N hg hN
  have hK : Measurable (Function.uncurry K) := reinsertion_measurable_fractional_kernel hg s
  let : IsProbabilityMeasure (necasCubeMeasure z r) := ⟨by
    have hr : 0 < r := by dsimp only [r]; positivity
    rw [necas_cube_measure_eq_restrict _ hr, Measure.smul_apply, Measure.restrict_apply_univ,
      Classical.volume_openCube_side _ hr, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (pow_pos hr _).ne', ENNReal.ofReal_one]⟩
  let : SFinite η := Measure.prod.instSFinite
  have hKω (ω : Ω) : Measurable (K ω) := by
    change Measurable ((Function.uncurry K) ∘ fun xy : Vec d × Vec d => (ω, xy))
    exact hK.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun ω => eLpNorm (K ω) 2 η) :=
    reinsertion_measurable_norm_two (X := Vec d × Vec d) (F := HilbertVec d) (K := K) η hK
  have hmeas : AEStronglyMeasurable L μ :=
    (measurable_const.mul hv).aestronglyMeasurable
  have hle (ω : Ω) : L ω ≤ N ω := by
    have he : blockFractionalSeminorm z j (g ω) = eLpNorm (K ω) 2 η :=
      reinsertion_fractional_eq_physical z j (g ω) (hKω ω).aestronglyMeasurable
    let a : ℝ≥0∞ := ENNReal.ofReal σ⁻¹
    let b : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (3 / 8 * (j : ℝ)))
    let f := blockFractionalSeminorm z j (g ω)
    let t := ENNReal.ofReal ((3 : ℝ) ^ ((1 - β) * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (HilbertVec.ofVec ∘ g ω)
    change (ENNReal.ofReal σ)⁻¹ * b * eLpNorm (K ω) 2 η ≤ a * (t + b * f)
    have hσ' : (ENNReal.ofReal σ)⁻¹ = a := (ENNReal.ofReal_inv_of_pos hσ).symm
    rw [hσ', ← he, mul_assoc]
    have hf : b * f ≤ t + b * f := le_add_self
    exact mul_le_mul_right hf _
  have hn : eLpNorm L p μ ≤ eLpNorm N p μ :=
    eLpNorm_mono_enorm (g := N) (p := p) hmeas (fun ω => hle ω)
  have hlp : MemLp L p μ := memLp_iff.mpr (hn.trans_lt hN.eLpNorm_lt_top)
  exact ⟨hlp, hn⟩

end SpontaneousStochasticity.Reinsert
