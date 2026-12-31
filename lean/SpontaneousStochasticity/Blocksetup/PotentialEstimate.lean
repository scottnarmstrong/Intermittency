module

public import SpontaneousStochasticity.Blocksetup.PotentialRepresentatives
import SpontaneousStochasticity.Blocksetup.PotentialHolderMeasurability
import SpontaneousStochasticity.Blocksetup.HolderMomentBounds
import Algsuperdiff.Section4.Support.NormalizedL2

/-! # Choosing the Hölder representative and combining the moments -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Section4.Support Homogenization MeasureTheory
open scoped ENNReal

/-- Turn the local regularity estimate into a measurable order-24 bound,
retaining the original weak gradient on the parent. -/
theorem exists_blocksetup_holder_representative {d : ℕ} {U V : Set (Vec d)}
    [IsFiniteMeasure (volumeMeasureOn U)] (hUV : V ⊆ U) (hV : IsOpen V)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {α t r A B : ℝ} (hα : 0 < α) (ht : 0 < t) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (u : Ω → H1Function U) (P : Ω → ℝ) (hP0 : ∀ ω, 0 ≤ P ω)
    (hP : eLpNorm P 96 μ ≤ ENNReal.ofReal A)
    (hm : @Measurable _ _ _ (borel _) (fun ω => (u ω).toScalarL2))
    (hO : eLpNorm (fun ω => r * Classical.normalizedCubeOscillation U (u ω).toFun)
      32 μ ≤ ENNReal.ofReal B)
    (hv : ∀ᵐ ω ∂μ, ∃ v : Vec d → ℝ, v =ᵐ[volume.restrict V] (u ω).toFun ∧
      ENNReal.ofReal t * Pairing.pairingHolderSeminormOn V α v ≤
        ENNReal.ofReal (P ω) * ENNReal.ofReal (r * Classical.normalizedCubeOscillation U (u ω).toFun)) :
    ∃ w : Ω → H1Function U, (∀ᵐ ω ∂μ, (w ω).grad = (u ω).grad) ∧
      let N := fun ω => ENNReal.ofReal t * Pairing.pairingHolderSeminormOn V α (w ω).toFun +
        ENNReal.ofReal (r * Classical.normalizedCubeOscillation U (w ω).toFun)
      AEMeasurable N μ ∧ (∫⁻ ω, (N ω) ^ (24 : ℕ) ∂μ) ^ (1 / 24 : ℝ) ≤
        ENNReal.ofReal ((1 + A) * B) := by
  classical
  let O := fun ω => r * Classical.normalizedCubeOscillation U (u ω).toFun
  have hO0 (ω : Ω) : 0 ≤ O ω := mul_nonneg hr (normalizedL2On_nonneg U _)
  let Badj (ω : Ω) (w : H1Function U) : Prop :=
    w.grad = (u ω).grad ∧ w.toScalarL2 = (u ω).toScalarL2 ∧ ContinuousOn w.toFun V ∧
      ENNReal.ofReal t * Pairing.pairingHolderSeminormOn V α w.toFun ≤ ENNReal.ofReal (P ω) * ENNReal.ofReal (O ω)
  have he : ∀ᵐ ω ∂μ, ∃ w, Badj ω w := by
    filter_upwards [hv] with ω hw
    obtain ⟨v, hve, hvb⟩ := hw
    have hf : Pairing.pairingHolderSeminormOn V α v < ∞ := by
      by_contra! h
      rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hvb
      exact False.elim ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).not_ge hvb)
    obtain ⟨w, hwg, hwl, _, hwe⟩ := exists_blocksetup_representative hV.measurableSet (u ω) v hve
    have hes : Pairing.pairingHolderSeminormOn V α w.toFun =
        Pairing.pairingHolderSeminormOn V α v := by
      unfold Pairing.pairingHolderSeminormOn
      congr 1
      funext x
      congr 1
      funext hx
      congr 1
      funext y
      congr 1
      funext hy
      simp only [hwe hx, hwe hy]
    exact ⟨w, hwg, hwl, (blocksetup_continuousOn_of_holder hα hf).congr hwe, hes ▸ hvb⟩
  let w : Ω → H1Function U := fun ω => if hw : ∃ w, Badj ω w then hw.choose else u ω
  have hw : ∀ᵐ ω ∂μ, Badj ω (w ω) := he.mono fun ω h => by
    dsimp only [w]
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨w, hw.mono fun _ h => h.1, ?_⟩
  intro N
  let : MeasurableSpace (ScalarL2 U) := borel (ScalarL2 U)
  let : BorelSpace (ScalarL2 U) := ⟨rfl⟩
  have hwcl : AEMeasurable (fun ω => (w ω).toScalarL2) μ :=
    hm.aemeasurable.congr (hw.mono fun _ h => h.2.1.symm)
  have hS := blocksetup_holder_aemeasurable hUV hV hα.le hwcl (hw.mono fun _ h => h.2.2.1)
  have hOsc : AEMeasurable (fun ω => Classical.normalizedCubeOscillation U (w ω).toFun) μ := by
    simp_rw [blocksetup_oscillation_eq_norm]
    exact aemeasurable_const.mul (subAverageValueCLM.continuous.norm.measurable.comp_aemeasurable hwcl)
  refine ⟨(aemeasurable_const.mul hS).add ((ENNReal.measurable_ofReal.comp_aemeasurable
    (aemeasurable_const.mul hOsc))), ?_⟩
  let G := fun ω => (P ω + 1) * O ω
  have hG0 (ω : Ω) : 0 ≤ G ω := mul_nonneg (by linarith only [hP0 ω]) (hO0 ω)
  have hG := blocksetup_holder_total_moment hA hP hO
  have heN : ∀ᵐ ω ∂μ, N ω ≤ ENNReal.ofReal (G ω) := by
    filter_upwards [hw] with ω h
    have hs : Classical.normalizedCubeOscillation U (w ω).toFun =
        Classical.normalizedCubeOscillation U (u ω).toFun := by
      rw [blocksetup_oscillation_eq_norm, blocksetup_oscillation_eq_norm, h.2.1]
    change ENNReal.ofReal t * _ + ENNReal.ofReal (r * Classical.normalizedCubeOscillation U
      (w ω).toFun) ≤ _
    rw [hs]
    change _ + ENNReal.ofReal (O ω) ≤ ENNReal.ofReal (G ω)
    unfold G
    have hpos : 0 ≤ P ω + 1 := add_nonneg (hP0 ω) zero_le_one
    rw [ENNReal.ofReal_mul hpos, ENNReal.ofReal_add (hP0 ω) zero_le_one,
      ENNReal.ofReal_one, add_mul, one_mul]
    exact add_le_add h.2.2.2 le_rfl
  have hle : (∫⁻ ω, (N ω) ^ (24 : ℕ) ∂μ) ≤
      ∫⁻ ω, (ENNReal.ofReal (G ω)) ^ (24 : ℕ) ∂μ :=
    lintegral_mono_ae (heN.mono fun _ h => pow_le_pow_left' h _)
  refine (ENNReal.rpow_le_rpow hle (by norm_num)).trans ?_
  have hnorm := eLpNorm_eq_lintegral_rpow_enorm_toReal (f := G) (μ := μ)
    (p := 24) (by norm_num) (by norm_num)
    (memLp_iff.mpr (hG.trans_lt ENNReal.ofReal_lt_top)).aestronglyMeasurable
  rw [show (24 : ℝ≥0∞).toReal = 24 by norm_num] at hnorm
  simp only [Real.enorm_eq_ofReal (hG0 _), show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast] at hnorm
  exact hnorm ▸ hG

end SpontaneousStochasticity.Blocksetup
