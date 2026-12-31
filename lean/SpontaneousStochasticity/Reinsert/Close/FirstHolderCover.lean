module

public import SpontaneousStochasticity.Reinsert.Close.FirstOrder
import SpontaneousStochasticity.Reinsert.Close.HolderCoverMoment
import SpontaneousStochasticity.Reinsert.Close.RegularFirstLoads
import SpontaneousStochasticity.Reinsert.Close.Negation
import SpontaneousStochasticity.Blocksetup.BlockHarmonic

/-! # Chaining the first-order Hölder bound to the comparison windows -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad
open Gauge Algsuperdiff.Section4.Support
open scoped ENNReal

/-- The order-six first-correction Hölder moment extends from the
scale-m+1 windows to every comparison cube through scale m+3.
The larger potential represents the same stationary gradient. -/
theorem exists_reinsertion_first_holder_cover (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (_hg : 0 < γ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    let β := Creg * Real.sqrt γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ (j : ℤ), m + 1 ≤ j → j ≤ m + 3 →
    ∀ F : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
    ∀ adjoint s : Bool,
    let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
    let T : OmegaReg d γ → OmegaReg d γ := if adjoint then negateOmegaReg else id
    let U := openCube z ((3 : ℝ) ^ j)
    ∃ w : OmegaReg d γ → H1Function U,
      (@AEMeasurable _ _ (borel _) _ (fun ω => (w ω).toScalarL2) μ) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (w ω).toFun U ∧
        (w ω).grad =ᵐ[volumeMeasureOn U] fun x =>
          (shellRealization (F (some s)) (T ω).1 x).toVec -
          (shellRealization (F none) (T ω).1 x).toVec) ∧
      let H ω := ENNReal.ofReal ((3 : ℝ) ^ (-β * (m : ℝ))) *
        Pairing.pairingHolderSeminormOn U (1 - β) (w ω).toFun
      MemLp H 6 μ ∧ eLpNorm H 6 μ ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨C, γ₀, hC, hγ₀, h32, H⟩ :=
    exists_reinsertion_first_order_bound d cstar hd hcstar Creg hreg K1 cH henergy
  obtain ⟨S, HS⟩ := exists_reinsertion_holder_cover_moment d 6 (by norm_num) (by norm_num)
  let C₀ := 1 + 36 * (S.card : ℝ) * C
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀, γ₀, hC₀, hγ₀, h32, ?_⟩
  intro γ hg hγ hr P hP ν m c1 h₀ hb h β e z he j hmj hj F hF adjoint s μ T U
  let g (ω : OmegaReg d γ) x := (shellRealization (F (some s)) (T ω).1 x).toVec -
    (shellRealization (F none) (T ω).1 x).toVec
  have hpres := reinsertion_regular_orientation_preserving P hP adjoint
  have hm : Measurable (Function.uncurry (fun ω x => HilbertVec.ofVec (g ω x))) :=
    (HilbertVec.ofVecL d).continuous.measurable.comp
      ((reinsertion_correction_gradient_joint (F (some s)) (F none)).comp
        (f := fun p : OmegaReg d γ × Vec d => ((T p.1).1, p.2))
        ((hpres.measurable.comp measurable_fst).prodMk measurable_snd))
  have hh₀ : 1 ≤ h₀ := hb.2.2.2.2.1
  have hh₀h : 4 * h₀ ≤ h := hb.2.2.2.2.2
  have Hharm (t : Option Bool) :=
    SpontaneousStochasticity.Blocksetup.blocksetup_ae_harmonic_potential hP
      (reinsertion_block_skew_class hP m h h₀ (by omega) (by omega) t) ν e (F t) (hF t)
  have hevery : ∀ᵐ ω ∂μ, ∀ ℓ : ℤ, ∃ u : H1Function (openCube z ((3 : ℝ) ^ ℓ)),
      u.grad =ᵐ[volumeMeasureOn (openCube z ((3 : ℝ) ^ ℓ))] g ω := by
    filter_upwards [hpres.quasiMeasurePreserving.ae (Hharm (some s)),
      hpres.quasiMeasurePreserving.ae (Hharm none)] with ω h₁ h₂
    intro ℓ
    obtain ⟨u, hu⟩ := (h₁ z ℓ).1
    obtain ⟨v, hv⟩ := (h₂ z ℓ).1
    exact ⟨u - v, reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1 u v hu hv⟩
  have hR : (3 : ℝ) ^ j ≤ 9 * (3 : ℝ) ^ (m + 1) := by
    calc
      _ ≤ (3 : ℝ) ^ (m + 3) := zpow_le_zpow_right₀ (by norm_num) hj
      _ = _ := by
        rw [show m + 3 = 2 + (m + 1) by omega, zpow_add₀ (by norm_num)]
        norm_num
  have hα : 0 < 1 - β := by dsimp only [β]; linarith only [hr.2.2.1, hr.1]
  let r := (3 : ℝ) ^ (m + 1)
  let c := (3 : ℝ) ^ (-β * (m : ℝ))
  let B := Real.sqrt (γ * (h₀ : ℝ))
  obtain ⟨w, hwL, hw, hWp, hWb⟩ := HS z r ((3 : ℝ) ^ j) (by positivity) (by positivity) hR
    (1 - β) c hα (by positivity) (ENNReal.ofReal (C * B)) g hm hevery (by
      intro i
      obtain ⟨u, G, hu, hN⟩ := H γ hg hγ hr P hP ν m c1 h₀ hb e (z + r • i.1) he F hF adjoint
      let M (ω : OmegaReg d γ) := Pairing.holderPairNorm m β
        (effectiveDiffusivity P hP m ν) (openCube (z + r • i.1) r)
        (u (some s) ω - u none ω).toFun (G s ω)
      refine ⟨fun ω => u (some s) ω - u none ω, M, (hN s).2.1,
        (le_add_of_nonneg_left zero_le).trans (hN s).2.2, ?_⟩
      filter_upwards [hu] with ω hw
      exact ⟨reinsertion_local_correction_gradient e (F (some s)) (F none) (T ω).1
        (u (some s) ω) (u none ω) (hw.1 _ ) (hw.1 _), le_add_of_nonneg_right zero_le⟩)
  refine ⟨w, hwL, hw.mono (fun _ hw' => hw'.symm), hWp, hWb.trans ?_⟩
  change (36 : ℝ≥0∞) * (S.card : ℝ≥0∞) * ENNReal.ofReal (C * B) ≤ ENNReal.ofReal (C₀ * B)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat (n := 36),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Nat.cast_nonneg S.card))]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C₀]
  nlinarith only [Real.sqrt_nonneg (γ * (h₀ : ℝ))]

end SpontaneousStochasticity.Reinsert
