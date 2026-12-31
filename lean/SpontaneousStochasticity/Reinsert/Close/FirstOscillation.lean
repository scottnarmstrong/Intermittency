module

public import SpontaneousStochasticity.Reinsert.Close.FirstRadialInputs
public import SpontaneousStochasticity.Reinsert.Close.FirstMollified
import SpontaneousStochasticity.Reinsert.Close.FirstOscillationMoment
import SpontaneousStochasticity.Reinsert.Close.TranslatedWindow
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Energy.Kernels

/-! # The order-ten oscillations of the first corrections -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Radial FractionalNecas Algsuperdiff.Section3.Cutoff CoarseObservables
open Algsuperdiff.Section4.Support
open scoped ENNReal Convolution

/-- On the regular sample law, the oscillation of either signed
correction on the parent cube of scale m+2 has the order-ten bound
of sections/05-contraction.tex:339. The potentials are carried by the
common larger cube, and the same result holds in either orientation. -/
theorem exists_reinsertion_first_oscillations (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    ∃ u : Option Bool → OmegaReg d γ → H1Function Q,
      (∀ᵐ ω ∂μ, ∀ s, Energy.isBlockPotentialOn e (F s) (T ω).1 (u s ω)) ∧
      ∀ s : Bool,
      let w := fun ω => u (some s) ω - u none ω
      let O := fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
      MemLp O 10 μ ∧ eLpNorm O 10 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨ψ, hψ⟩ := Energy.exists_block_clipping_bump
  obtain ⟨Cw, g₁, hCw, hg₁, h32, HW⟩ :=
    exists_reinsertion_first_mollified_inverse d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass
      ψ hψ Creg hreg K1 cH henergy
  obtain ⟨Cb, g₂, hCb, hg₂, _, HB⟩ :=
    exists_reinsertion_first_radial_inputs d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨κ, hκ, HO⟩ := exists_reinsertion_cutoff_oscillation_estimate d hd ζ hζ hζc hζn hζr hζs hζmass
  let C := 1 + κ.toReal * (Cw + Cb)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min g₁ g₂, hC, lt_min hg₁ hg₂, (min_le_left _ _).trans h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h e z he F hF adjoint μ T Q U
  obtain ⟨u, hU, hUm, hB⟩ := HB γ hg (hγ.trans (min_le_right _ _)) hr P hP ν m c1 h₀ hb
    e z he (m + 3) (Or.inr rfl) F hF adjoint
  refine ⟨u, hU.mono fun _ hw => hw.1, ?_⟩
  intro s w O
  let rot := Subtype.val ∘ T
  have hrot := reinsertion_regular_orientation_preserving P hP adjoint
  have hw := hU.mono fun ω hw => reinsertion_local_correction_gradient e
    (F (some s)) (F none) (T ω).1 (u (some s) ω) (u none ω)
    (hw.1 (some s)) (hw.1 none)
  obtain ⟨hWp, hWn⟩ := HW γ (hγ.trans (min_le_left _ _)) hr P hP ν m c1 h₀ hb e he F hF s
  obtain ⟨hNp, hNn⟩ := reinsertion_translated_mollified_window_moment hP rot hrot ζ hζ hζc hζs m z
    (F (some s)) (F none) (p := 10) (by norm_num) (by norm_num) hWp w hw
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let K (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 m (m + h₀)
  let B (ω : OmegaReg d γ) := finiteShellIncrement (T ω).1 (m + h₀) (m + h)
  let a (ω : OmegaReg d γ) := coefficientCutoffCoeffOn (cutoffABKModel P hP ν) m
    (cutoffSampleOfOmegaReg hg (translateOmegaReg z (T ω))) (originCube d (m + 3))
  let g (ω : OmegaReg d γ) := reinsertionFirstLoad Q s (K ω) (B ω) (u (some s) ω).toFun (w ω).toFun
  let b (ω : OmegaReg d γ) := radialPhysicalBudget z (m + 3) (a ω) ν.1 σ (w ω) (g ω)
  let kk (ω : OmegaReg d γ) :=
    radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator (w ω).toFun
  let N (ω : OmegaReg d γ) :=
    eLpNorm (fun x => HilbertVec.ofVec (fun i => (fderiv ℝ (kk ω) x) (basisVec i))) 2
      (necasCubeMeasure z ((3 : ℝ) ^ (m + 2)))
  have hZ : 0 < γ ∧ γ ≤ 1 / 32 := ⟨hg, (hγ.trans (min_le_left _ _)).trans h32⟩
  have hT (ω : OmegaReg d γ) : (if adjoint then negateOmegaReg ω else ω) = T ω := by
    cases adjoint <;> rfl
  have hpoint : ∀ᵐ ω ∂μ, (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
      eLpNorm (fun x => (w ω).toFun x - volumeAverage U (w ω).toFun) 2
        (necasCubeMeasure z ((3 : ℝ) ^ (m + 2))) ≤ κ * (N ω + b ω) := by
    filter_upwards [hU] with ω hw'
    obtain ⟨hgL, hgN, hgW, hweak⟩ := hw'.2 s
    have H := HO P hP hZ ω ν adjoint m z
    simp only [hT] at H
    exact H (g ω) hgL hgN hgW (w ω) hweak
  let : MeasurableSpace (ScalarL2 Q) := borel (ScalarL2 Q)
  let : BorelSpace (ScalarL2 Q) := ⟨rfl⟩
  have hwm : AEMeasurable (fun ω => (w ω).toScalarL2) μ := by
    rw [show (fun ω => (w ω).toScalarL2) =
      (fun ω => (u (some s) ω).toScalarL2) - (fun ω => (u none ω).toScalarL2) from
        funext fun ω => Homogenization.toScalarL2_sub _ _]
    exact (hUm (some s)).sub (hUm none)
  obtain ⟨hOp, hOn⟩ := reinsertion_radial_oscillation_moment 10 (by norm_num) m z w hwm
    N b κ hκ hNp (hB s).1 hpoint
  refine ⟨hOp, hOn.trans ?_⟩
  have hroot : Real.sqrt γ ≤ Real.sqrt (γ * (h₀ : ℝ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hg.le (by exact_mod_cast hb.2.2.2.2.1))
  have hb' : eLpNorm b 10 μ ≤ ENNReal.ofReal (Cb * Real.sqrt (γ * (h₀ : ℝ))) :=
    (hB s).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hroot hCb.le))
  calc
    _ ≤ κ * (ENNReal.ofReal (Cw * Real.sqrt (γ * (h₀ : ℝ))) +
        ENNReal.ofReal (Cb * Real.sqrt (γ * (h₀ : ℝ)))) :=
      mul_le_mul_right (add_le_add (hNn.trans hWn) hb') _
    _ = ENNReal.ofReal (κ.toReal * (Cw + Cb) * Real.sqrt (γ * (h₀ : ℝ))) := by
      have hsum : Cw * Real.sqrt (γ * (h₀ : ℝ)) + Cb * Real.sqrt (γ * (h₀ : ℝ)) =
          (Cw + Cb) * Real.sqrt (γ * (h₀ : ℝ)) := by ring
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hsum]
      conv_lhs => rw [← ENNReal.ofReal_toReal hκ.ne]
      rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))

end SpontaneousStochasticity.Reinsert
