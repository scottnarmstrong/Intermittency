module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import SpontaneousStochasticity.Blocksetup.ContractionGain
import SpontaneousStochasticity.Composite.BlockClass
import SpontaneousStochasticity.Grad.StationaryGradients
import SpontaneousStochasticity.Blocks.ClassMembership

/-! # The order-64 energy bound in each orientation -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Interfaces
open Interfaces.Blocksetup
open scoped ENNReal

private theorem contraction_blockSkewChoices_stationary {d : ℕ} {gamma cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d gamma cstar P)
    {m h h0 : ℤ} (hh0 : 0 ≤ h0) (hh : h0 ≤ h)
    {κ : ShellSequence d → Vec d → Mat d} (hκ : κ ∈ Energy.blockSkewChoices d m h h0) :
    Blocks.IsStationarySkewField P κ (Real.sqrt (d : ℝ) * (3 : ℝ) ^ (m + h)) := by
  simp only [Common.blockSkewChoices, Set.mem_insert_iff, Set.mem_singleton_iff] at hκ
  have ha : m ≤ m + h0 := by omega
  have hb : m + h0 ≤ m + h := by omega
  rcases hκ with rfl | rfl | rfl
  · exact Composite.composite_band_isStationarySkewField hP m (m + h0) (m + h) ha hb false
  · exact Blocks.retainedShellSum_cutoff_isStationarySkewField hP (m + h)
  · exact Composite.composite_band_isStationarySkewField hP m (m + h0) (m + h) ha hb true

/-- The order-64 estimate in sections/05-contraction.tex:46–50 follows
from the witness property of the supplied energy constants. -/
theorem contractionEnergyStmt_cond : contractionEnergyStmt := by
  intro d cstar hd _hc
  dsimp only
  intro K1 cH henergy Creg hregConst
  obtain ⟨_, _, _, _, _, hR, _⟩ := hregConst
  obtain ⟨hcH, _, hK1, g, hg, _, henergy⟩ := henergy
  obtain ⟨t, ht, htg, htcap, htreg, ht8⟩ := exists_contractionRegime_threshold hR hg
  refine ⟨t, ht, htcap, htreg, ht8, ?_⟩
  intro gamma hgamma hγ P hP ν m c1 h0 hblock
  let K := contractionBlockK K1 Creg cH
  have hK : 0 < K := hK1.trans_le (le_max_left _ _)
  have hcK : cH⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKinv : K⁻¹ ≤ cH := by
    simpa only [inv_inv] using (inv_le_inv₀ hK (inv_pos.mpr hcH)).2 hcK
  obtain ⟨hm, hc1, hc1K, hh, hh0, hhquarter⟩ := hblock
  have hb : Energy.IsActiveEnergyBlock gamma cstar ν cH m c1 h0 :=
    ⟨hm, hc1, hc1K.trans hKinv, hh, hh0, hhquarter⟩
  intro κ hκ adjoint e he z r hr hr' F hF
  have hκs := contraction_blockSkewChoices_stationary hP (by omega) (by omega) hκ
  let mfull : {m : MeasurableSpace (ShellSequence d) // m ≤ MeasurableSpace.pi} :=
    ⟨MeasurableSpace.pi, le_rfl⟩
  have hshift (y : Vec d) :
      @Measurable _ _ mfull.1 mfull.1 (ShellField.translateSequence y) :=
    ShellField.measurable_translateSequence y
  have hκm : @Measurable _ _ mfull.1 _ (fun ω => κ ω 0) :=
    (measurable_pi_apply (0 : Vec d)).comp hκs.1
  have hEnergy := henergy gamma hγ.1 (hgamma.trans htg) P hP ν m c1 h0
    hb κ hκ e he z r hr hr'
  have hbound : ENNReal.ofReal K1 ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  cases adjoint with
  | false =>
    obtain ⟨Fstar, hFstar, _⟩ := Grad.existsUnique_shell_adjoint_stationary_gradient
      hP mfull hshift hκs hκm ν.1 ν.2 e
    obtain ⟨hD, _, hSum⟩ := hEnergy F Fstar hF hFstar
    exact ⟨hD, le_trans (le_self_add) (hSum.trans hbound)⟩
  | true =>
    obtain ⟨F0, hF0, _⟩ := Grad.existsUnique_shell_stationary_gradient
      hP mfull hshift hκs hκm ν.1 ν.2 e
    obtain ⟨_, hD, hSum⟩ := hEnergy F0 F hF0 hF
    exact ⟨hD, le_trans (le_add_self) (hSum.trans hbound)⟩

end SpontaneousStochasticity.Blocksetup
