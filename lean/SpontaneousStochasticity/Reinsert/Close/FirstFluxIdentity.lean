module

public import SpontaneousStochasticity.Reinsert.Close.JointFields
public import SpontaneousStochasticity.Reinsert.MollifiedFlux
public import SpontaneousStochasticity.Reinsert.StationaryCorrection
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
import SpontaneousStochasticity.Blocks.SignedAgreement
import SpontaneousStochasticity.Blocks.CutoffMoments
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Blocks.ClassMembership
import SpontaneousStochasticity.Energy.MollifiedEquation
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The correction flux in the stationary inverse -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Grad Blocks Gauge Algsuperdiff.Section3.Cutoff
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

/-- Each of the three coefficients belongs to the stationary skew-field
class, with the same range bound at the top scale. -/
theorem reinsertion_block_skew_class {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h) (s : Option Bool) :
    IsStationarySkewField P (reinsertionBlockSkew m h h₀ s)
      (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
  rcases s with _ | (_ | _)
  · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) false
  · exact retainedShellSum_cutoff_isStationarySkewField hP (m + h)
  · exact Composite.composite_band_isStationarySkewField hP m (m + h₀) (m + h)
      (by omega) (by omega) true

/-- On the regular event, the neutral coefficient is the cutoff plus
the upper increment, and either restored field adds just the signed
lower increment. -/
theorem reinsertion_coeff_splits {d : ℕ} {γ : ℝ} (hg : 0 < γ) (ν : ℝ)
    (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h) (ω : OmegaReg d γ) (x : Vec d) (s : Bool) :
    let A := ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω.1 x
    let B := finiteShellIncrement ω.1 (m + h₀) (m + h) x
    let K := finiteShellIncrement ω.1 m (m + h₀) x
    (ν • (1 : Mat d) + reinsertionBlockSkew m h h₀ none ω.1 x = A + B) ∧
    (ν • (1 : Mat d) + reinsertionBlockSkew m h h₀ (some s) ω.1 x =
      A + B + (if s then -(1 : ℝ) else 1) • K) := by
  intro A B K
  have H (t : Option Bool) := congrFun
    (reinsertion_physical_block_coefficients hg ν m h h₀ h₀n h₀h ω t) x
  have hN : neutralBlockCoefficient hg ν m h h₀ ω x = A + B := by
    change coefficientCutoff ν m (cutoffSampleOfOmegaReg hg ω) x + B = _
    rw [coefficientCutoff_apply, ← retainedShellSum_eq_abk_cutoff hg]
  refine ⟨(H none).symm.trans hN, ?_⟩
  cases s
  · rw [← H (some false)]
    change neutralBlockCoefficient hg ν m h h₀ ω x + K = _
    rw [hN]
    simp
  · rw [← H (some true)]
    change neutralBlockCoefficient hg ν m h h₀ ω x - K = _
    rw [hN]
    simp [sub_eq_add_neg]

/-- The averaged difference of two restored-block fluxes, divided by
the effective diffusivity, is a solenoidal carrier for the inverse.
The matching stationary gradient is the difference of the correctors. -/
theorem reinsertion_first_correction_carriers {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    (ν σ : ℝ) (e : Vec d) (κ κ₀ : ShellSequence d → Vec d → Mat d)
    (F F₀ : ShellGradientL2 P)
    (hF : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ ω 0) e F)
    (hF₀ : IsShellStationaryGradient P (fun ω => ν • (1 : Mat d) + κ₀ ω 0) e F₀) :
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let Φ₀ := shellSkewFlux ν κ₀ (fun ω => HilbertVec.ofVec e + F₀ ω)
    ∀ (hΦ : MemLp Φ 2 P.toMeasure) (hΦ₀ : MemLp Φ₀ 2 P.toMeasure),
    let V := F - F₀
    let J := σ⁻¹ • (hΦ.toLp Φ - hΦ₀.toLp Φ₀)
    V ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ ∧
      J ∈ (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩)ᗮ := by
  intro Φ Φ₀ hΦ hΦ₀ V J
  let X := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  refine ⟨X.sub_mem hF.1 hF₀.1, Xᗮ.smul_mem _ (Xᗮ.sub_mem ?_ ?_)⟩
  · rw [← Submodule.ker_starProjection]
    exact Energy.block_true_flux_projection_zero ν κ e F hF hΦ
  · rw [← Submodule.ker_starProjection]
    exact Energy.block_true_flux_projection_zero ν κ₀ e F₀ hF₀ hΦ₀

/-- The origin flux, transported by the spatial realization, acts by
the unnormalized coefficient at that spatial point. -/
theorem reinsertion_flux_realization_eq {d : ℕ} {P : ProbabilityMeasure (ShellSequence d)}
    {κ : ShellSequence d → CoeffField d} {ρ : ℝ} (hκ : IsStationarySkewField P κ ρ)
    (ν : ℝ) (e : Vec d) (F : ShellGradientL2 P) (ω : ShellSequence d) (x : Vec d) :
    shellRealization (shellSkewFlux ν κ (fun v => HilbertVec.ofVec e + F v)) ω x =
      matToHilbertOperator d (ν • (1 : Mat d) + κ ω x)
        (HilbertVec.ofVec e + shellRealization F ω x) := by
  rw [← HilbertVec.ofVec_toVec (shellRealization (shellSkewFlux ν κ _) ω x)]
  unfold shellRealization
  rw [shellSkewFlux_toVec, hκ.2.2.2.1, zero_add]
  rfl

/-- In the mollified difference of stationary fluxes, the two affine
gradients contribute only through their difference and the signed
coefficient increment. This equality is on the physical kernel. -/
theorem reinsertion_correction_average_eq {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (hg : 0 < γ) (m h h₀ : ℤ) (h₀n : 0 ≤ h₀) (h₀h : h₀ ≤ h)
    (ν σ : ℝ) (e : Vec d) (s : Bool) (η : Measure (Vec d)) [IsFiniteMeasure η]
    (F F₀ : ShellGradientL2 P) :
    let κ := reinsertionBlockSkew (d := d) m h h₀ (some s)
    let κ₀ := reinsertionBlockSkew (d := d) m h h₀ none
    let Φ := shellSkewFlux ν κ (fun ω => HilbertVec.ofVec e + F ω)
    let Φ₀ := shellSkewFlux ν κ₀ (fun ω => HilbertVec.ofVec e + F₀ ω)
    ∀ (hΦ : MemLp Φ 2 P.toMeasure) (hΦ₀ : MemLp Φ₀ 2 P.toMeasure),
    let V := F - F₀
    let J := σ⁻¹ • (hΦ.toLp Φ - hΦ₀.toLp Φ₀)
    let u (ω : ShellSequence d) x := HilbertVec.ofVec e + shellRealization F ω x
    let w (ω : ShellSequence d) x := shellRealization F ω x - shellRealization F₀ ω x
    let A (ω : ShellSequence d) x := σ⁻¹ • (ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x)
    let B (ω : ShellSequence d) x := σ⁻¹ • finiteShellIncrement ω (m + h₀) (m + h) x
    let K (ω : ShellSequence d) x := (if s then -(1 : ℝ) else 1) •
      (σ⁻¹ • finiteShellIncrement ω m (m + h₀) x)
    (∀ᵐ ω ∂P.toMeasure, (∫ y, shellRealization V ω y ∂η) = ∫ y, w ω y ∂η) ∧
    (∀ᵐ ω ∂P.toMeasure, (∫ y, shellRealization J ω y ∂η) = ∫ y,
      matToHilbertOperator d (A ω y + B ω y) (w ω y) +
      matToHilbertOperator d (K ω y) (u ω y) ∂η) := by
  intro κ κ₀ Φ Φ₀ hΦ hΦ₀ V J u w A B K
  have hκ : IsStationarySkewField P κ _ := reinsertion_block_skew_class hP m h h₀ h₀n h₀h (some s)
  have hκ₀ : IsStationarySkewField P κ₀ _ := reinsertion_block_skew_class hP m h h₀ h₀n h₀h none
  let f : ShellSequence d → HilbertVec d := fun v => F v - F₀ v
  let j : ShellSequence d → HilbertVec d := fun v => σ⁻¹ • (Φ v - Φ₀ v)
  have hV : (⇑V : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] f := Lp.coeFn_sub F F₀
  have hJ : (⇑J : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure] j := by
    filter_upwards [Lp.coeFn_smul σ⁻¹ (hΦ.toLp Φ - hΦ₀.toLp Φ₀),
      Lp.coeFn_sub (hΦ.toLp Φ) (hΦ₀.toLp Φ₀), hΦ.coeFn_toLp, hΦ₀.coeFn_toLp] with v h₁ h₂ h₃ h₄
    change (σ⁻¹ • (hΦ.toLp Φ - hΦ₀.toLp Φ₀) : ShellGradientL2 P) v = _
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄]
  have hreg : ∀ᵐ ω ∂P.toMeasure, ω ∈ OmegaReg d γ :=
    (mem_ae_iff_prob_eq_one (Model.omegaReg_measurableSet γ)).mpr
      (Model.omegaReg_measure_eq_one P hP)
  refine ⟨reinsertion_kernel_average_congr hP η hV, ?_⟩
  filter_upwards [reinsertion_kernel_average_congr hP η hJ, hreg] with ω hw hω
  rw [hw]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hsplit := reinsertion_coeff_splits hg ν m h h₀ h₀n h₀h ⟨ω, hω⟩ x s
  change σ⁻¹ • (shellRealization Φ ω x - shellRealization Φ₀ ω x) = _
  rw [reinsertion_flux_realization_eq hκ, reinsertion_flux_realization_eq hκ₀, hsplit.1, hsplit.2]
  let L := matToHilbertOperator d
  let a := ν • (1 : Mat d) + retainedShellSum m ∅ ∅ ω x
  let b := finiteShellIncrement ω (m + h₀) (m + h) x
  let k := (if s then -(1 : ℝ) else 1) • finiteShellIncrement ω m (m + h₀) x
  let u₀ := HilbertVec.ofVec e + shellRealization F₀ ω x
  change σ⁻¹ • (L (a + b + k) (u ω x) - L (a + b) u₀) =
    L (σ⁻¹ • a + σ⁻¹ • b) (w ω x) + L (K ω x) (u ω x)
  have hK : K ω x = σ⁻¹ • k := by dsimp only [K, k]; rw [smul_comm]
  have hW : w ω x = u ω x - u₀ := by dsimp only [w, u, u₀]; abel
  rw [hK, hW, ← smul_add]
  simp only [map_add, map_sub, map_smul, add_apply, smul_apply,
    smul_sub, smul_add]
  abel

end SpontaneousStochasticity.Reinsert
