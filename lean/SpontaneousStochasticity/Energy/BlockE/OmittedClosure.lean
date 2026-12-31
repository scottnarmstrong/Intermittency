module

public import SpontaneousStochasticity.Interfaces.Energy
public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Credit.Discharge.BlockInterfaces1
import SpontaneousStochasticity.Energy.Absorption
import SpontaneousStochasticity.Energy.BlockE.NamedMoments
import SpontaneousStochasticity.Energy.GoodEventCost
import SpontaneousStochasticity.Energy.Kernels
import SpontaneousStochasticity.Energy.ScaleClosure

/-! # Absorption at the base scale and propagation for the omitted field -/

public section

namespace SpontaneousStochasticity.Energy

open Homogenization MeasureTheory Interfaces.Energy Interfaces.Energygood Interfaces.Compare
open scoped ENNReal

/-- Absorption at the origin cube of scale m for both orientations of the
omitted block, sections/06-rate.tex:260–273. -/
theorem block_omitted_base_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ cH R γ₀ : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 0 < R ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν cH m c1 h0 →
      let h := Blocks.blockWidth c1 γ
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let κ := fun ω x => Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω x
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ F : Bool → Grad.ShellGradientL2 P,
      (∀ adjoint, Grad.IsShellStationaryGradient P
        (fun ω => comparisonOrient adjoint (ν.1 • (1 : Mat d) + κ ω 0)) e (F adjoint)) →
      ∀ adjoint : Bool,
      let D := fun ω => blockNormalizedEnergy ν.1 σ (openCube (0 : Vec d) ((3 : ℝ) ^ m))
        (blockGradientRealization e (F adjoint) ω)
      MemLp D 64 P.toMeasure ∧ eLpNorm D 64 P.toMeasure ≤ ENNReal.ofReal R := by
  obtain ⟨ζ, hζ, hζc, hζn, hζr, hζs, hζmass⟩ := exists_block_radial_kernel d
  obtain ⟨η₀, C₁, C₂, hη₀, hη₀₁, hC₁, hC₂, HI⟩ :=
    block_named_moment_inequalities d hd ζ hζ hζc hζn hζr hζs hζmass
  let η := min η₀ (2 * C₂ * (1 + C₁))⁻¹
  obtain ⟨hη, HA⟩ := block_moment_absorption hη₀ hC₁ hC₂
  have hηt : η ≤ η₀ := min_le_left _ _
  obtain ⟨cH, hcH, hcH₁, HE⟩ := block_good_event_cost_cond Energygood.blockGoodTailStmt_holds
    d hd cstar hcstar η hη (hηt.trans hη₀₁)
  obtain ⟨γI, K₁, K₂, hγI, hγI₁, hK₁, hK₂, HI'⟩ := HI cstar hcstar
  let K := 2 * (C₂ * K₁ + K₂)
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨γE, hγE, _, HE'⟩ := HE K⁻¹ (inv_pos.mpr hK)
  let R := 2 * C₁ * C₂ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  refine ⟨cH, R, min γI γE, hcH, hcH₁, hR, lt_min hγI hγE,
    (min_le_left _ _).trans hγI₁, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h σ κ e he F hF adjoint D
  obtain ⟨ha, hc1, hc1H, hh, hh₀, hh₀₄⟩ := hact
  have hact₁ : IsActiveEnergyBlock γ cstar ν 1 m c1 h0 :=
    ⟨ha, hc1, hc1H.trans hcH₁, hh, hh₀, hh₀₄⟩
  have hm := HI' hγ (hsmall.trans (min_le_left _ _)) P hP ν m c1 h0
    hact₁ η hη hηt e he F hF adjoint
  have hcost := HE' hγ (hsmall.trans (min_le_right _ _)) P hP ν m c1 h0
    ⟨ha, hc1, hc1H, hh, hh₀, hh₀₄⟩
  obtain ⟨hmD, _, hupper, hlower⟩ := hm
  have habs := HA ENNReal.toReal_nonneg hupper hlower
  have hsmall' : K * ((3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * (h : ℝ)) *
      (P.toMeasure (blockGoodEvent P hP ν m h h0 (comparisonRadius hd) η)ᶜ).toReal ^
        (1 / 256 : ℝ)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hcost hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  refine ⟨hmD, ?_⟩
  rw [← ENNReal.ofReal_toReal hmD.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (habs.trans (add_le_add_right hsmall' _))

/-- The neutral block energy at every real scale in the block and every
center, with the sum of forward and adjoint moments. -/
theorem block_omitted_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ cH K γ₀ : ℝ, 0 < cH ∧ cH ≤ 1 ∧ 0 < K ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m : ℤ) (c1 : ℝ) (h0 : ℤ),
      IsActiveEnergyBlock γ cstar ν cH m c1 h0 →
      let h := Blocks.blockWidth c1 γ
      let σ : ℝ := effectiveDiffusivity P hP m ν
      let a := fun ω => ν.1 • (1 : Mat d) +
        Blocks.retainedShellSum (m + h) (Finset.Ioc m (m + h0)) ∅ ω 0
      ∀ e : Vec d, ‖HilbertVec.ofVec e‖ = 1 →
      ∀ (z : Vec d) (r : ℝ), (m : ℝ) ≤ r → r ≤ ((m + h : ℤ) : ℝ) →
      ∀ F Ft : Grad.ShellGradientL2 P,
        Grad.IsShellStationaryGradient P a e F →
        Grad.IsShellStationaryGradient P (fun ω => (a ω).transpose) e Ft →
        let Q := openCube z ((3 : ℝ) ^ r)
        let D (W : Grad.ShellGradientL2 P) ω := blockNormalizedEnergy ν.1 σ Q
          (blockGradientRealization e W ω)
        MemLp (D F) 64 P.toMeasure ∧ MemLp (D Ft) 64 P.toMeasure ∧
          eLpNorm (D F) 64 P.toMeasure + eLpNorm (D Ft) 64 P.toMeasure ≤ ENNReal.ofReal K := by
  obtain ⟨cH, R, γ₀, hcH, hcH₁, hR, hγ₀, hγ₀₁, H⟩ :=
    block_omitted_base_energy d hd cstar hcstar
  let Cd := (3 : ℝ) ^ ((d : ℝ) / 2)
  have hCd : 0 < Cd := by dsimp only [Cd]; positivity
  refine ⟨cH, 2 * (Cd * R), γ₀, hcH, hcH₁, by positivity, hγ₀, hγ₀₁, ?_⟩
  intro γ hγ hsmall P hP ν m c1 h0 hact h σ a e he z r hrm _ F Ft hF hFt Q D
  let Fs : Bool → Grad.ShellGradientL2 P := fun b => if b then Ft else F
  have hFs (adjoint : Bool) : Grad.IsShellStationaryGradient P
      (fun ω => comparisonOrient adjoint (a ω)) e (Fs adjoint) := by
    cases adjoint
    · exact hF
    · exact hFt
  have hνσ : 0 ≤ ν.1 / σ := div_nonneg ν.2.le (effectiveDiffusivity P hP m ν).2.le
  have hExt (adjoint : Bool) := block_energy_extend_base hP ν.1 σ hνσ e z (Fs adjoint) m hrm
    (K := R) (by
      change eLpNorm (fun ω => blockNormalizedEnergy ν.1 σ (openCube (0 : Vec d) ((3 : ℝ) ^ (m : ℝ)))
        (blockGradientRealization e (Fs adjoint) ω)) 64 P.toMeasure ≤ ENNReal.ofReal R
      rw [Real.rpow_intCast]
      exact (H hγ hsmall P hP ν m c1 h0 hact e he Fs hFs adjoint).2)
  obtain ⟨hD, hDn⟩ := hExt false
  obtain ⟨hDt, hDtn⟩ := hExt true
  refine ⟨hD, hDt, (add_le_add hDn hDtn).trans_eq ?_⟩
  rw [← ENNReal.ofReal_add (mul_nonneg hCd.le hR.le) (mul_nonneg hCd.le hR.le)]
  congr 1
  ring

end SpontaneousStochasticity.Energy
