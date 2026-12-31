module

public import SpontaneousStochasticity.Gauge.Cutoff
public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Reinsert.ShellInputs
import SpontaneousStochasticity.Cellprob.RegularLaw
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # Signed shell moments at every finite order on the regular carrier -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory Interfaces.Blocksetup Gauge Blocks
open Algsuperdiff.Section3.Cutoff
open scoped ENNReal

private theorem reinsertion_gauge_moment_to_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {H : Ω → ℝ≥0∞} {p C : ℝ} (hp : 0 < p) (hm : AEMeasurable H μ)
    (hb : (∫⁻ ω, (H ω) ^ p ∂μ) ^ p⁻¹ ≤ ENNReal.ofReal C) :
    MemLp H (ENNReal.ofReal p) μ ∧ eLpNorm H (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
  have hn : eLpNorm H (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hp.le, enorm_eq_self, one_div] using hb
  exact ⟨memLp_iff.mpr (hn.trans_lt ENNReal.ofReal_lt_top), hn⟩

/-- All three signed shell inputs of sections/05-contraction.tex:313–319
hold on the regular sample law at every admissible finite exponent. -/
theorem reinsertion_signed_shell_moments (d : ℕ) (cstar : ℝ) (hd : 2 ≤ d) (hcstar : 0 < cstar) :
    letI : NeZero d := ⟨by omega⟩
    ∀ Creg : ℝ, Interfaces.Common.isCutoffPairingRegularityConstant d cstar Creg →
    ∀ K1 cH : ℝ, Interfaces.Common.isOmissionBlockEnergyConstants d cstar cH K1 →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
      Creg * Real.sqrt γ₀ + γ₀ ≤ 1 / 4 ∧ 8 * γ₀ ≤ 1 / 128 ∧
      ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (γ c1 : ℝ), γ ≤ γ₀ → IsContractionRegime γ Creg →
      ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m h0 : ℤ),
      Interfaces.Energy.IsActiveEnergyBlock γ cstar ν (contractionBlockK K1 Creg cH)⁻¹ m c1 h0 →
      ∀ (z : Vec d) (j : ℤ) (negative : Bool), m ≤ j → j ≤ m + 3 →
        let h := Blocks.blockWidth c1 γ
        let U := openCube z ((3 : ℝ) ^ j)
        let σ : ℝ := effectiveDiffusivity P hP m ν
        let μ : Measure (OmegaReg d γ) := Measure.comap Subtype.val P.toMeasure
        let T : OmegaReg d γ → OmegaReg d γ := if negative then negateOmegaReg else id
        let lo : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 m (m + h0)
        let hi : OmegaReg d γ → CoeffField d := fun ω => finiteShellIncrement (T ω).1 (m + h0) (m + h)
        let Hlo := fun ω => forcingHolderGauge m σ U (lo ω)
        let Hhi := fun ω => forcingHolderGauge m σ U (hi ω)
        let Slo := fun ω => skewSupNorm U (lo ω)
        let q := ENNReal.ofReal p
        (MemLp Hlo q μ ∧ eLpNorm Hlo q μ ≤ ENNReal.ofReal (C * Real.sqrt γ)) ∧
        (MemLp Hhi q μ ∧ eLpNorm Hhi q μ ≤ ENNReal.ofReal (C * Real.sqrt γ * (3 : ℝ) ^ (-h0))) ∧
        (MemLp Slo q μ ∧ ENNReal.ofReal σ⁻¹ * eLpNorm Slo q μ ≤
          ENNReal.ofReal (C * Real.sqrt (γ * (h0 : ℝ)))) := by
  let : NeZero d := ⟨by omega⟩
  intro Creg hreg K1 cH henergy
  obtain ⟨γ₀, hg, hg32, hgReg, hg8, HS⟩ :=
    reinsertion_shell_inputs d cstar hd hcstar Creg hreg K1 cH henergy
  refine ⟨γ₀, hg, hg32, hgReg, hg8, fun p hp => ?_⟩
  obtain ⟨C, hC, HC⟩ := HS p hp
  refine ⟨C, hC, ?_⟩
  intro γ c1 hγ hr P hP ν m h0 hb z j negative hmj hjm h U σ μ T lo hi Hlo Hhi Slo q
  have hval : MeasurePreserving (Subtype.val : OmegaReg d γ → ShellSequence d) μ P.toMeasure := by
    refine ⟨measurable_subtype_coe, ?_⟩
    have hm := Model.omegaReg_measurableSet (d := d) γ
    rw [show μ = Measure.comap Subtype.val P.toMeasure from rfl, map_comap_subtype_coe hm]
    exact Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hm).2 (Model.omegaReg_measure_eq_one P hP))
  have hT : MeasurePreserving T μ μ := by
    cases negative
    · exact MeasurePreserving.id _
    · exact Cellprob.cellprob_measurePreserving_negateOmegaReg P hP
  have hmap := hval.comp hT
  obtain ⟨hLM, hLB, hHM, hHB, hSM, hSB⟩ := HC γ c1 hγ hr P hP ν m h0 hb z j hmj hjm
  have hp0 := zero_lt_one.trans_le hp
  obtain ⟨hL, hLn⟩ := reinsertion_gauge_moment_to_memLp hp0 hLM hLB
  obtain ⟨hH, hHn⟩ := reinsertion_gauge_moment_to_memLp hp0 hHM hHB
  have hSn : eLpNorm Slo q μ = eLpNorm
      (fun ω => skewSupNorm U (finiteShellIncrement ω m (m + h0))) q P.toMeasure :=
    eLpNorm_comp_measurePreserving hSM.aestronglyMeasurable hmap
  exact ⟨⟨hL.comp_measurePreserving hmap,
      (eLpNorm_comp_measurePreserving hL.aestronglyMeasurable hmap).le.trans hLn⟩,
    ⟨hH.comp_measurePreserving hmap,
      (eLpNorm_comp_measurePreserving hH.aestronglyMeasurable hmap).le.trans hHn⟩,
    ⟨hSM.comp_measurePreserving hmap,
      by rw [hSn]; exact hSB⟩⟩

end SpontaneousStochasticity.Reinsert
