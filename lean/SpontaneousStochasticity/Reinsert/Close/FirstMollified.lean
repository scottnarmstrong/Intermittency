module

public import SpontaneousStochasticity.Reinsert.Close.FirstMollifiedSymmetry
public import SpontaneousStochasticity.Reinsert.Close.FirstInverse
import SpontaneousStochasticity.Energy.Kernels
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The common mollified bound for the signed and odd corrections -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces Interfaces.Blocksetup Grad Radial
open scoped ENNReal

private theorem reinsertion_odd_of_mollified {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {U V : Ω → HilbertVec d} {C : ℝ} (hC : 0 ≤ C)
    (hU : MemLp U 10 μ) (hV : MemLp V 10 μ)
    (hUn : eLpNorm U 10 μ ≤ ENNReal.ofReal C)
    (hVn : eLpNorm V 10 μ ≤ ENNReal.ofReal C) :
    MemLp ((1 / 2 : ℝ) • (U - V)) 10 μ ∧
      eLpNorm ((1 / 2 : ℝ) • (U - V)) 10 μ ≤ ENNReal.ofReal C := by
  refine ⟨(hU.sub hV).const_smul _, ?_⟩
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ ENNReal.ofReal (1 / 2) * (eLpNorm U 10 μ + eLpNorm V 10 μ) :=
      mul_le_mul_right (eLpNorm_sub_le (by norm_num)) _
    _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal C + ENNReal.ofReal C) :=
      mul_le_mul_right (add_le_add hUn hVn) _
    _ = _ := by
      rw [← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- The order-ten bound at every observation center, for both signs
and both orientations. The constant also controls the half-difference
of the signed mollified corrections. -/
theorem exists_reinsertion_first_mollified_gradients (d : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hcstar : 0 < cstar) (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) (hζn : ∀ x, 0 ≤ ζ x)
    (hζr : ∀ {a b}, euclideanNorm a = euclideanNorm b → ζ a = ζ b)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) (hζmass : ∫ x, ζ x = 1) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
    ∀ (P : ProbabilityMeasure (ShellSequence d)) (_hP : ShellLaw d γ cstar P),
    ∀ (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h₀ : ℤ),
      Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h₀ →
    let h := Blocks.blockWidth c1 γ
    ∀ (e z : Vec d), ‖HilbertVec.ofVec e‖ = 1 →
    ∀ F Ft : Option Bool → ShellGradientL2 P,
      (∀ s, IsShellStationaryGradient P
        (fun ω => ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0) e (F s)) →
      (∀ s, IsShellStationaryGradient P
        (fun ω => (ν.1 • (1 : Mat d) + reinsertionBlockSkew m h h₀ s ω 0).transpose) e (Ft s)) →
    ∀ adjoint : Bool,
    let G := if adjoint then Ft else F
    let W (s : Bool) (ω : ShellSequence d) := ∫ y, radialMollifier ζ m (z - y) •
      (shellRealization (G (some s)) ω y - shellRealization (G none) ω y)
    let Wodd := (1 / 2 : ℝ) • (W false - W true)
    (∀ s : Bool, MemLp (W s) 10 P.toMeasure ∧
      eLpNorm (W s) 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ)))) ∧
    MemLp Wodd 10 P.toMeasure ∧
      eLpNorm Wodd 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨ψ, hψ⟩ := Energy.exists_block_clipping_bump
  obtain ⟨C, γ₀, hC, hγ₀, h32, H⟩ :=
    exists_reinsertion_first_mollified_inverse d cstar hd hcstar ζ hζ hζc hζn hζr hζs hζmass
      ψ hψ Creg hreg K1 cH henergy
  refine ⟨C, γ₀, hC, hγ₀, h32, ?_⟩
  intro γ hγ hr P hP ν m c1 h₀ hb h e z he F Ft hF hFt adjoint G W Wodd
  have hh₀ : 1 ≤ h₀ := hb.2.2.2.2.1
  have hh₀h : 4 * h₀ ≤ h := hb.2.2.2.2.2
  have Hs (s : Bool) : MemLp (W s) 10 P.toMeasure ∧
      eLpNorm (W s) 10 P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * (h₀ : ℝ))) := by
    obtain ⟨hm, hn⟩ := H γ hγ hr P hP ν m c1 h₀ hb e he F hF s
    obtain ⟨ht, htn⟩ := reinsertion_mollified_translate_moment hP ζ m (F (some s)) (F none) 10 z
      (by simpa only [zero_sub] using hm)
    have htn' := htn.trans_le (by simpa only [zero_sub] using hn)
    cases adjoint
    · exact ⟨ht, htn'⟩
    · have h₁ := reinsertion_adjoint_corrector_eq hP ν m h h₀ (by omega) (by omega)
        (some s) e (F (some s)) (Ft (some s)) (hF _) (hFt _)
      have h₂ := reinsertion_adjoint_corrector_eq hP ν m h h₀ (by omega) (by omega)
        none e (F none) (Ft none) (hF none) (hFt none)
      obtain ⟨hp, hpn⟩ := reinsertion_mollified_reflect_moment hP ζ m 10 z
        (F (some s)) (F none) (Ft (some s)) (Ft none) h₁ h₂ ht
      exact ⟨hp, hpn.trans_le htn'⟩
  exact ⟨Hs, reinsertion_odd_of_mollified (by positivity) (Hs false).1 (Hs true).1 (Hs false).2 (Hs true).2⟩

end SpontaneousStochasticity.Reinsert
